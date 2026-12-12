import QuadraticOrder.Defs.Setup
import QuadraticOrder.Extensions.LocalFactor
import QuadraticOrder.Extensions.EllFactor

/-!
# The right-hand side of Theorems A and F as a function (Question 3.0.1)

**Thesis.** Question 3.0.1 (§3.0) and §3.4 (research layer; not a statement of the
thesis).

**Human-readable companion.** `proofs/q-3-0-1.md`: the Notation paragraph, Definition 1,
Theorem A, Theorem F, and the section "Evidence".

Theorem F of the companion (which contains Theorem A) states that for discriminants
`d₁ ≠ d₂` of imaginary quadratic orders, with unit counts `W₁`, `W₂`, and every prime `ℓ`,

`v_ℓ(J(d₁,d₂)^(8/(W₁W₂))) = H + ∑_x̃ I_ℓ(δ₁, s₁; δ₂, s₂; v_ℓ(m̃)) · ∏_{p ∣ m̃, p ≠ ℓ} N_p(m)`.

The left-hand side cannot be defined on the Mathlib pin (no singular moduli, no class
polynomials). This file defines the right-hand side as a computable function of
`(d₁, d₂, ℓ)`; `Extensions/GlobalFormulaVectors.lean` pins it by `decide` to values of the
left-hand side computed independently, from resultants of class polynomials.

**This file defines:**

* `primeVal p n` — the `p`-adic valuation of a natural number, by repeated division;
  `primeVal_eq_padicValNat` identifies it with Mathlib's `padicValNat`
* `powMod`, `legendreEuler`, `kroneckerSym` — the Legendre symbol by Euler's criterion and
  the splitting symbol of a discriminant at a prime;
  `kroneckerSym_eq_kroneckerAtPrime` identifies the latter with `kroneckerAtPrime`
* `hilbertSym p a b` — the Hilbert symbol `(a, b)_p` of two nonzero integers
* `conductorExp d p`, `maximalDisc d p`, `localType d p` — the exponent `w(p) = v_p(f)`
  of the conductor, the discriminant `d̃ = d p^(-2w)` of the order maximal at `p`, and
  the type `t(p)` (vertex, edge, line: `p` inert, ramified, split)
* `admissibleX d₁ d₂`, `mInvariant d₁ d₂ x` — the integers `x` of the sum and
  `m_x = (d₁d₂ − x²)/4`
* `localFactorAt d₁ d₂ x p` — the factor `N_p(m_x)` of Definition 1
* `primeDivisors n` — the primes dividing `n`, by trial division
* `IsOnlyNonsplitPrime ℓ d m` — `ℓ` is the only prime `p` with `(d, −m)_p = −1`
* `intersectionSum d₁ d₂ ℓ` — the sum over `x̃` in Theorem F
* `unitCount d`, `classNumber d`, `HasDiagonalTerm`, `hTerm`, `hTermScaled` — the term `H`
* `valuationFormulaRat d₁ d₂ ℓ : ℚ` — the right-hand side `H + ∑` itself
* `valuationFormula d₁ d₂ ℓ : ℕ` — `W₁W₂` times the right-hand side, i.e. the predicted
  value of `8 · v_ℓ(J(d₁, d₂))`; `valuationFormula_cast` relates the two

**Proof strategy.** There is no mathematics to prove here: Theorem F needs the theory of
complex multiplication and the deformation theory of formal groups. The definitions are
a port of the function `predict_uniform` of `scripts/audit_singular_moduli.py`, with its
helpers `hilbert`, `kronecker`, `conductor`, `local_type`, `xs`, `N_p`, `unique_bad_prime`,
`H_uniform`; each docstring names the formula of the companion that it implements. The
three statements that are proved tie the computable arithmetic to the existing
definitions: `primeVal` is `padicValNat`, `kroneckerSym` is `kroneckerAtPrime` (Euler's
criterion, `legendreSym.eq_pow`), and `valuationFormula` is `W₁W₂ · valuationFormulaRat`.

**Divergence from thesis.** Not in the thesis. Two points of normalization:

* The value of Theorem F lies in `(1/3)ℤ`: `H = 4 h(d)/W` is `2/3` for `d = −3`, and the
  exponent `8/(W₁W₂)` is `2/3` or `1/3` when `−3` is one of the discriminants. The
  function used for the table, `valuationFormula`, clears the denominators the way the
  statement does, by the unit counts: it is `W₁W₂ · (H + ∑)`, a natural number, and the
  statement of Theorem F reads `8 · v_ℓ(J(d₁, d₂)) = valuationFormula d₁ d₂ ℓ`.
* Everything is defined so that the kernel can evaluate it: the recursions are structural
  (on a fuel argument that the wrapper sets large enough), and no definition goes through
  `ZMod`, `Nat.Prime` or `padicValNat`. On inputs that are not as in the theorem (`ℓ` not
  prime, `d_i` not a negative discriminant, `d₁ = d₂`) the functions return junk values.

**Status.** Research layer (WP-N, item N7b): definitions and the three bridges above.
Theorems A and F themselves are not formalized.
-/

namespace QuadraticOrder

/-! ### Valuations and symbols, computably -/

/-- Auxiliary function for `primeVal`: the number of times `p` divides `n`, at most
`fuel` times. -/
def primeValAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % p = 0 then primeValAux p fuel (n / p) + 1 else 0

/-- The `p`-adic valuation `v_p(n)` of a natural number, by repeated division. It is `0`
for `n = 0` and for `p < 2`, as `padicValNat` (see `primeVal_eq_padicValNat`). -/
def primeVal (p n : ℕ) : ℕ :=
  if p < 2 ∨ n = 0 then 0 else primeValAux p n n

/-- Auxiliary function for `powMod`: `a ^ e % n` by repeated squaring, correct as soon as
`e < 2 ^ fuel`. -/
def powModAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % n
  | fuel + 1, a, e =>
    if e = 0 then 1 % n
    else if e % 2 = 0 then powModAux n fuel (a * a % n) (e / 2)
    else a * powModAux n fuel (a * a % n) (e / 2) % n

/-- `a ^ e % n`, by repeated squaring (see `powMod_eq`). -/
def powMod (a e n : ℕ) : ℕ :=
  powModAux n e a e

/-- The Legendre symbol `(a/p)` of an integer at an odd prime, by Euler's criterion:
`0` if `p ∣ a`, and otherwise `1` or `−1` according as `a^((p−1)/2) ≡ 1 (mod p)` or not
(see `legendreEuler_eq_legendreSym`). -/
def legendreEuler (p : ℕ) (a : ℤ) : ℤ :=
  if (a % (p : ℤ)).toNat = 0 then 0
  else if powMod (a % (p : ℤ)).toNat (p / 2) p = 1 then 1 else -1

/-- The splitting symbol `χ_D(p)` of a discriminant `D` at a prime `p`
(`proofs/q-3-0-1.md`, Notation): a computable form of `kroneckerAtPrime`, equal to it by
`kroneckerSym_eq_kroneckerAtPrime`. For `p = 2` it is `1`, `−1`, `0` according as
`D ≡ 1 (mod 8)`, `D ≡ 5 (mod 8)`, or neither; for odd `p` it is the Legendre symbol. -/
def kroneckerSym (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then (if D % 8 = 1 then 1 else if D % 8 = 5 then -1 else 0)
  else legendreEuler p D

/-- The Hilbert symbol `(a, b)_p` of two nonzero integers at a prime `p`, by the standard
formulas. Write `a = p^α u`, `b = p^β v` with `u`, `v` prime to `p`. For odd `p`,
`(a, b)_p = (−1)^(αβ(p−1)/2) (u/p)^β (v/p)^α`; for `p = 2`,
`(a, b)_2 = (−1)^(ε(u)ε(v) + α ω(v) + β ω(u))` with `ε(u) = (u−1)/2` and `ω(u) = (u²−1)/8`.
This is the symbol `(·,·)_p` of `proofs/q-3-0-1.md`, Definition 1 and Theorems A and F. -/
def hilbertSym (p : ℕ) (a b : ℤ) : ℤ :=
  let α := primeVal p a.natAbs
  let β := primeVal p b.natAbs
  let u := a / ((p ^ α : ℕ) : ℤ)
  let v := b / ((p ^ β : ℕ) : ℤ)
  if p = 2 then
    if ((u - 1) / 2 * ((v - 1) / 2) + α * ((v * v - 1) / 8) + β * ((u * u - 1) / 8)) % 2 = 0
    then 1 else -1
  else
    (if α % 2 = 1 ∧ β % 2 = 1 ∧ p % 4 = 3 then -1 else 1)
      * (if α % 2 = 1 then legendreEuler p v else 1)
      * (if β % 2 = 1 then legendreEuler p u else 1)

/-! ### The local data of a discriminant at a prime -/

/-- Auxiliary function for `conductorExp`: the largest `k` with `1 ≤ k ≤ n` such that
`d / p^(2k)` is `0` or `1` modulo `4`, and `0` if there is none. -/
def conductorExpAux (d : ℤ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if d / ((p ^ (2 * (k + 1)) : ℕ) : ℤ) % 4 = 0 ∨ d / ((p ^ (2 * (k + 1)) : ℕ) : ℤ) % 4 = 1
    then k + 1 else conductorExpAux d p k

/-- The exponent `w(p) = v_p(f)` of the conductor `f` of the discriminant `d`
(`proofs/q-3-0-1.md`, Notation; `s_i = v_ℓ(f_i)` in Theorem F): the largest `k` such that
`p^(2k) ∣ d` and `d / p^(2k)` is again a discriminant, i.e. `≡ 0, 1 (mod 4)`. -/
def conductorExp (d : ℤ) (p : ℕ) : ℕ :=
  conductorExpAux d p (primeVal p d.natAbs / 2)

/-- The discriminant `d̃ = d p^(−2w(p))` of the smallest order containing `𝒪_d` that is
maximal at `p` (`proofs/q-3-0-1.md`, Theorems A and F). -/
def maximalDisc (d : ℤ) (p : ℕ) : ℤ :=
  d / ((p ^ (2 * conductorExp d p) : ℕ) : ℤ)

/-- The type `t(p)` of the discriminant `d` at `p` (`proofs/q-3-0-1.md`, Notation): a
line, a vertex or an edge according as `p` is split, inert or ramified in `ℚ(√d)`, that
is, as `χ_D(p) = 1, −1, 0` for `D = maximalDisc d p`. -/
def localType (d : ℤ) (p : ℕ) : LocusType :=
  if kroneckerSym (maximalDisc d p) p = 1 then .line
  else if kroneckerSym (maximalDisc d p) p = -1 then .vertex
  else .edge

/-! ### The local factor of a triple `(d₁, d₂, x)` -/

/-- The integers `x` with `x² < d₁d₂` and `x ≡ d₁d₂ (mod 2)`, of both signs: the index
set of the sum in Theorems A and F of `proofs/q-3-0-1.md`. (Since `x² < d₁d₂` forces
`|x| < max(|d₁|, |d₂|)`, it is enough to search that range.) -/
def admissibleX (d₁ d₂ : ℤ) : List ℤ :=
  ((List.range (2 * max d₁.natAbs d₂.natAbs + 1)).map fun i : ℕ =>
      (i : ℤ) - (max d₁.natAbs d₂.natAbs : ℕ)).filter fun x =>
    x * x < d₁ * d₂ ∧ x % 2 = d₁ * d₂ % 2

/-- `m_x = (d₁d₂ − x²)/4` (`proofs/q-3-0-1.md`, Notation), as a natural number; it is
positive for `x` in `admissibleX d₁ d₂`. -/
def mInvariant (d₁ d₂ x : ℤ) : ℕ :=
  ((d₁ * d₂ - x * x) / 4).toNat

/-- The local factor `N_p(m_x)` of the triple `(d₁, d₂, x)` at the prime `p`
(`proofs/q-3-0-1.md`, Definition 1): the count
`localFactor p t₁(p) w₁(p) t₂(p) w₂(p) v_p(m_x)` if the Hilbert symbol `(d₁, −m_x)_p`
is `1`, and `0` otherwise. -/
def localFactorAt (d₁ d₂ x : ℤ) (p : ℕ) : ℕ :=
  if hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1 then
    localFactor p (localType d₁ p) (conductorExp d₁ p) (localType d₂ p) (conductorExp d₂ p)
      (primeVal p (mInvariant d₁ d₂ x))
  else 0

/-! ### The sum over `x̃` -/

/-- Auxiliary function for `primeDivisors`: trial division of `n` by `p`, `p + 1`, …,
at most `fuel` steps. -/
def primeDivisorsAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, n, p =>
    if n < 2 then []
    else if n < p * p then [n]
    else if n % p = 0 then p :: primeDivisorsAux fuel (n / p ^ primeVal p n) (p + 1)
    else primeDivisorsAux fuel n (p + 1)

/-- The primes dividing `n`, in increasing order and without repetition, by trial
division (empty for `n = 0`). -/
def primeDivisors (n : ℕ) : List ℕ :=
  primeDivisorsAux n n 2

/-- `ℓ` is the only finite prime `p` with `(d, −m)_p = −1`: the condition on `x̃` in the
sum of Theorem F (`proofs/q-3-0-1.md`), for `d = d̃₁` and `m = m̃`. The Hilbert symbol is
`1` at every odd prime that divides neither `d` nor `m`, so only the primes dividing
`2dm` are inspected. -/
def IsOnlyNonsplitPrime (ℓ : ℕ) (d : ℤ) (m : ℕ) : Prop :=
  hilbertSym ℓ d (-(m : ℤ)) = -1 ∧
    ∀ p ∈ primeDivisors m ++ primeDivisors d.natAbs ++ [2],
      p ≠ ℓ → hilbertSym p d (-(m : ℤ)) ≠ -1

instance (ℓ : ℕ) (d : ℤ) (m : ℕ) : Decidable (IsOnlyNonsplitPrime ℓ d m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sum over `x̃` in Theorem F of `proofs/q-3-0-1.md`:
`∑_x̃ I_ℓ(δ₁, s₁; δ₂, s₂; v_ℓ(m̃)) · ∏_{p ∣ m̃, p ≠ ℓ} N_p(m)`, where `s_i = v_ℓ(f_i)`,
`x̃` runs over `admissibleX d̃₁ d̃₂` with `ℓ ∣ m̃ = m_x̃` and `ℓ` the only prime `p` with
`(d̃₁, −m̃)_p = −1`, `I_ℓ` is `ellFactor`, and `N_p(m)` is the local factor of the triple
`(d₁, d₂, ℓ^(s₁+s₂) x̃)`. The sum is empty when `ℓ` splits in one of the two fields. -/
def intersectionSum (d₁ d₂ : ℤ) (ℓ : ℕ) : ℕ :=
  if localType d₁ ℓ = .line ∨ localType d₂ ℓ = .line then 0
  else
    ((admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)).map fun x =>
      if mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x % ℓ = 0 ∧
          IsOnlyNonsplitPrime ℓ (maximalDisc d₁ ℓ)
            (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) then
        ellFactor ℓ (decide (localType d₁ ℓ = .edge)) (conductorExp d₁ ℓ)
            (decide (localType d₂ ℓ = .edge)) (conductorExp d₂ ℓ)
            (primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x))
          * (((primeDivisors (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)).filter
              fun p => p ≠ ℓ).map fun p =>
                localFactorAt d₁ d₂
                  (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) p).prod
      else 0).sum

/-! ### The term `H` -/

/-- The number `W = #𝒪_d^×` of units of the imaginary quadratic order of discriminant
`d` (`proofs/q-3-0-1.md`, Notation): `6` for `d = −3`, `4` for `d = −4`, `2` otherwise. -/
def unitCount (d : ℤ) : ℕ :=
  if d = -3 then 6 else if d = -4 then 4 else 2

/-- The class number `#Pic(𝒪_d)` of the negative discriminant `d`, as the number of
reduced primitive positive definite binary quadratic forms `(a, b, c)` of discriminant
`b² − 4ac = d`: those with `|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`. A triple
with `0 ≤ b` counts once if `b = 0`, `b = a` or `a = c`, and twice (for `±b`) otherwise.
This is the number `#Pic(𝒪_d)` in the term `H` of Theorems A and F. -/
def classNumber (d : ℤ) : ℕ :=
  ((List.range (d.natAbs + 1)).map fun a =>
    if a = 0 ∨ d.natAbs < 3 * a * a then 0
    else
      ((List.range (a + 1)).map fun b =>
        if (b * b + d.natAbs) % (4 * a) = 0 ∧ a ≤ (b * b + d.natAbs) / (4 * a) ∧
            Nat.gcd a (Nat.gcd b ((b * b + d.natAbs) / (4 * a))) = 1 then
          if b = 0 ∨ b = a ∨ a = (b * b + d.natAbs) / (4 * a) then 1 else 2
        else 0).sum).sum

/-- The condition under which the term `H` of Theorem F is not zero: `d₁/d₂ = ℓ^(2k)`
with `k ≠ 0`. With `a` the one of `d₁`, `d₂` of smaller absolute value and `b` the other,
it says `b = a ℓ^(2k)` for `k = (v_ℓ(b) − v_ℓ(a))/2 > 0`. -/
def HasDiagonalTerm (d₁ d₂ : ℤ) (ℓ : ℕ) : Prop :=
  if d₁.natAbs < d₂.natAbs then
    0 < (primeVal ℓ d₂.natAbs - primeVal ℓ d₁.natAbs) / 2 ∧
      d₂ = d₁ * ((ℓ ^ (2 * ((primeVal ℓ d₂.natAbs - primeVal ℓ d₁.natAbs) / 2)) : ℕ) : ℤ)
  else
    0 < (primeVal ℓ d₁.natAbs - primeVal ℓ d₂.natAbs) / 2 ∧
      d₁ = d₂ * ((ℓ ^ (2 * ((primeVal ℓ d₁.natAbs - primeVal ℓ d₂.natAbs) / 2)) : ℕ) : ℤ)

instance (d₁ d₂ : ℤ) (ℓ : ℕ) : Decidable (HasDiagonalTerm d₁ d₂ ℓ) := by
  unfold HasDiagonalTerm; infer_instance

/-- The term `H` of Theorem F (`proofs/q-3-0-1.md`):
`H = (4/W) · #Pic(𝒪_d)`, with `W = #𝒪_d^×`, for the one `d` of `d₁`, `d₂` of smaller
absolute value, if `d₁/d₂ = ℓ^(2k)` with `k ≠ 0`; and `H = 0` otherwise. -/
def hTerm (d₁ d₂ : ℤ) (ℓ : ℕ) : ℚ :=
  if HasDiagonalTerm d₁ d₂ ℓ then
    if d₁.natAbs < d₂.natAbs then 4 * classNumber d₁ / unitCount d₁
    else 4 * classNumber d₂ / unitCount d₂
  else 0

/-- `W₁W₂ · H`, a natural number: `4 W' · #Pic(𝒪_d)`, with `d` the one of `d₁`, `d₂` of
smaller absolute value and `W'` the unit count of the other, if `d₁/d₂ = ℓ^(2k)` with
`k ≠ 0`; and `0` otherwise. -/
def hTermScaled (d₁ d₂ : ℤ) (ℓ : ℕ) : ℕ :=
  if HasDiagonalTerm d₁ d₂ ℓ then
    if d₁.natAbs < d₂.natAbs then 4 * unitCount d₂ * classNumber d₁
    else 4 * unitCount d₁ * classNumber d₂
  else 0

/-! ### The formula -/

/-- **The right-hand side of Theorem F** of `proofs/q-3-0-1.md` (for `ℓ ∤ f₁` it is the
right-hand side of Theorem A): `H + ∑_x̃ I_ℓ · ∏_{p ≠ ℓ} N_p`, the value that the theorem
gives to `v_ℓ(J(d₁,d₂)^(8/(W₁W₂)))`. It is a rational number with denominator `1` or `3`.
This is the value returned by `predict_uniform` in `scripts/audit_singular_moduli.py`. -/
def valuationFormulaRat (d₁ d₂ : ℤ) (ℓ : ℕ) : ℚ :=
  hTerm d₁ d₂ ℓ + intersectionSum d₁ d₂ ℓ

/-- **The right-hand side of Theorem F with the denominators cleared**:
`W₁W₂ · (H + ∑_x̃ I_ℓ · ∏_{p ≠ ℓ} N_p)`, a natural number (`valuationFormula_cast`).
Theorem F of `proofs/q-3-0-1.md` says that `8 · v_ℓ(J(d₁, d₂)) = valuationFormula d₁ d₂ ℓ`
for all discriminants `d₁ ≠ d₂` of imaginary quadratic orders and every prime `ℓ`. -/
def valuationFormula (d₁ d₂ : ℤ) (ℓ : ℕ) : ℕ :=
  hTermScaled d₁ d₂ ℓ + unitCount d₁ * unitCount d₂ * intersectionSum d₁ d₂ ℓ

end QuadraticOrder
