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

**This file states/proves:**

* `primeVal p n` — the `p`-adic valuation of a natural number, by repeated division;
  `primeVal_eq_padicValNat` identifies it with Mathlib's `padicValNat`
* `powMod`, `legendreEuler`, `kroneckerSym` — the Legendre symbol by Euler's criterion and
  the splitting symbol of a discriminant at a prime; `powMod_eq`,
  `legendreEuler_eq_legendreSym` and `kroneckerSym_eq_kroneckerAtPrime` identify them
  with `a ^ e % n`, with Mathlib's `legendreSym` and with `kroneckerAtPrime`
* `hilbertSym p a b` — the Hilbert symbol `(a, b)_p` of two nonzero integers
* `conductorExp d p`, `maximalDisc d p`, `localType d p` — the exponent `w(p) = v_p(f)`
  of the conductor, the discriminant `d̃ = d p^(-2w)` of the order maximal at `p`, and
  the type `t(p)` (vertex, edge, line: `p` inert, ramified, split); `localType_eq`
  expresses the type through `kroneckerAtPrime`
* `admissibleX d₁ d₂`, `mInvariant d₁ d₂ x` — the integers `x` of the sum, characterized
  by `mem_admissibleX`, and `m_x = (d₁d₂ − x²)/4`
* `localFactorAt d₁ d₂ x p` — the factor `N_p(m_x)` of Definition 1
* `primeDivisors n` — the primes dividing `n`, by trial division (`mem_primeDivisors`)
* `HilbertNegOnlyAt ℓ d m` — `ℓ` is the only prime `p` with `(d, −m)_p = −1`
* `intersectionTerm d₁ d₂ ℓ x̃`, `intersectionSum d₁ d₂ ℓ` — the summand and the sum over
  `x̃` in Theorem F
* `unitCount d`, `formClassNumber d`, `HasHTerm`, `hTerm`, `hTermScaled` — the term `H`
* `valuationFormulaRat d₁ d₂ ℓ : ℚ` — the right-hand side `H + ∑` itself
* `valuationFormula d₁ d₂ ℓ : ℕ` — `W₁W₂` times the right-hand side, i.e. the predicted
  value of `8 · v_ℓ(J(d₁, d₂))`; `valuationFormula_cast` relates the two

**Proof strategy.** Theorem F is not proved here: it needs the theory of complex
multiplication and the deformation theory of formal groups. The definitions are a port
of the function `predict_uniform` of `scripts/audit_singular_moduli.py`, with its
helpers `hilbert`, `kronecker`, `conductor`, `local_type`, `xs`, `N_p`, `unique_bad_prime`,
`H_uniform`; each docstring names the formula of the companion that it implements. The
statements that are proved tie the computable arithmetic to the existing definitions:
`primeVal` is `padicValNat` (induction on the fuel); `kroneckerSym` is `kroneckerAtPrime`
(Euler's criterion, `legendreSym.eq_pow`, after `powMod_eq`, repeated squaring);
`admissibleX` lists exactly the `x` with `x² < d₁d₂` of the right parity (such an `x`
has `|x| < max(|d₁|, |d₂|)`); `primeDivisors` lists exactly the primes dividing `n`
(trial division: the invariant is that `n` has no prime factor below the current
divisor); and `valuationFormula` is `W₁W₂ · valuationFormulaRat`.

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

**Status.** Research layer (WP-N, item N7b): definitions, and the bridges above proved.
Theorems A and F themselves are not formalized; the function is pinned to resultants of
class polynomials in `Extensions/GlobalFormulaVectors.lean`.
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

/-- With enough fuel, `primeValAux` is the `p`-adic valuation. -/
theorem primeValAux_eq_padicValNat (p : ℕ) [Fact p.Prime] :
    ∀ fuel n : ℕ, 0 < n → n ≤ fuel → primeValAux p fuel n = padicValNat p n := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    rw [primeValAux]
    split_ifs with h
    · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h
      have hdiv : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hlt : n / p < n := Nat.div_lt_self hn (by omega)
      have h1 : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn.ne' hdvd
      rw [ih (n / p) hdiv (by omega), padicValNat.div hdvd]
      omega
    · exact (padicValNat.eq_zero_of_not_dvd fun hd => h (Nat.mod_eq_zero_of_dvd hd)).symm

/-- `primeVal` is Mathlib's `p`-adic valuation `padicValNat` at every prime `p`. -/
theorem primeVal_eq_padicValNat (p n : ℕ) [Fact p.Prime] : primeVal p n = padicValNat p n := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold primeVal
  split_ifs with h
  · rcases h with h | h
    · omega
    · rw [h, padicValNat.zero]
  · push_neg at h
    exact primeValAux_eq_padicValNat p n n (Nat.pos_of_ne_zero h.2) le_rfl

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

/-- Repeated squaring computes `a ^ e % n` when the fuel bounds the number of binary
digits of `e`. -/
theorem powModAux_eq (n : ℕ) :
    ∀ fuel a e : ℕ, e < 2 ^ fuel → powModAux n fuel a e = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e he
    have : e = 0 := by simpa using he
    simp [powModAux, this]
  | succ fuel ih =>
    intro a e he
    rw [powModAux]
    have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    have hsq : (a * a % n) ^ (e / 2) % n = (a * a) ^ (e / 2) % n := by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
    split_ifs with h0 h2
    · simp [h0]
    · rw [ih _ _ he2, hsq, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih _ _ he2, hsq, Nat.mul_mod_mod, ← pow_two, ← pow_mul, ← pow_succ']
      congr 2
      omega

/-- `powMod a e n` is `a ^ e % n`. -/
theorem powMod_eq (a e n : ℕ) : powMod a e n = a ^ e % n :=
  powModAux_eq n e a e Nat.lt_two_pow_self

/-- The Legendre symbol `(a/p)` of an integer at an odd prime, by Euler's criterion:
`0` if `p ∣ a`, and otherwise `1` or `−1` according as `a^((p−1)/2) ≡ 1 (mod p)` or not
(see `legendreEuler_eq_legendreSym`). -/
def legendreEuler (p : ℕ) (a : ℤ) : ℤ :=
  if (a % (p : ℤ)).toNat = 0 then 0
  else if powMod (a % (p : ℤ)).toNat (p / 2) p = 1 then 1 else -1

/-- Euler's criterion: at an odd prime, `legendreEuler` is Mathlib's Legendre symbol
`legendreSym`. -/
theorem legendreEuler_eq_legendreSym (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) :
    legendreEuler p a = legendreSym p a := by
  have hprime : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hppos : (0 : ℤ) < p := by exact_mod_cast hprime.pos
  haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hprime.two_le (Ne.symm hp)⟩
  set r : ℕ := (a % (p : ℤ)).toNat with hr
  have hrz : ((r : ℕ) : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hp0)
  have hrlt : r < p := by
    have := Int.emod_lt_of_pos a hppos
    omega
  -- the residue of `a` modulo `p` is the class of `r`
  have hcast : (a : ZMod p) = (r : ZMod p) := by
    rw [← ZMod.intCast_mod a p, ← hrz, Int.cast_natCast]
  unfold legendreEuler
  rw [← hr, powMod_eq]
  split_ifs with h0 h1
  · -- `p ∣ a`
    rw [eq_comm, legendreSym.eq_zero_iff, hcast, h0, Nat.cast_zero]
  · -- Euler's criterion gives `1`
    have ha : (a : ZMod p) ≠ 0 := by
      rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hrlt)
    rcases legendreSym.eq_one_or_neg_one p ha with h | h
    · exact h.symm
    · exfalso
      have e := legendreSym.eq_pow p a
      rw [h, hcast, ← Nat.cast_pow, ← ZMod.natCast_mod, h1] at e
      exact ZMod.neg_one_ne_one (by simpa using e)
  · -- Euler's criterion gives `-1`
    have ha : (a : ZMod p) ≠ 0 := by
      rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hrlt)
    rcases legendreSym.eq_one_or_neg_one p ha with h | h
    · exfalso
      have e := legendreSym.eq_pow p a
      rw [h, hcast, ← Nat.cast_pow, Int.cast_one] at e
      have e' : ((1 : ℕ) : ZMod p) = ((r ^ (p / 2) : ℕ) : ZMod p) := by simpa using e
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hprime.one_lt] at e'
      exact h1 e'.symm
    · exact h.symm

/-- The splitting symbol `χ_D(p)` of a discriminant `D` at a prime `p`
(`proofs/q-3-0-1.md`, Notation): a computable form of `kroneckerAtPrime`, equal to it by
`kroneckerSym_eq_kroneckerAtPrime`. For `p = 2` it is `1`, `−1`, `0` according as
`D ≡ 1 (mod 8)`, `D ≡ 5 (mod 8)`, or neither; for odd `p` it is the Legendre symbol. -/
def kroneckerSym (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then (if D % 8 = 1 then 1 else if D % 8 = 5 then -1 else 0)
  else legendreEuler p D

/-- The computable splitting symbol `kroneckerSym` is the symbol `kroneckerAtPrime` of
`Defs/Setup.lean`, at every prime `p`. -/
theorem kroneckerSym_eq_kroneckerAtPrime (D : ℤ) (p : ℕ) [Fact p.Prime] :
    kroneckerSym D p = kroneckerAtPrime D p := by
  unfold kroneckerSym kroneckerAtPrime
  by_cases h : p = 2
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    exact legendreEuler_eq_legendreSym p h D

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

/-- The type of `d` at a prime `p` in terms of `kroneckerAtPrime`: a line, a vertex or an
edge according as `χ_D(p) = 1, −1, 0` for `D = maximalDisc d p`. -/
theorem localType_eq (d : ℤ) (p : ℕ) [Fact p.Prime] :
    localType d p =
      if kroneckerAtPrime (maximalDisc d p) p = 1 then .line
      else if kroneckerAtPrime (maximalDisc d p) p = -1 then .vertex
      else .edge := by
  simp only [localType, kroneckerSym_eq_kroneckerAtPrime]

/-! ### The local factor of a triple `(d₁, d₂, x)` -/

/-- The integers `x` with `x² < d₁d₂` and `x ≡ d₁d₂ (mod 2)`, of both signs: the index
set of the sum in Theorems A and F of `proofs/q-3-0-1.md`. (Since `x² < d₁d₂` forces
`|x| < max(|d₁|, |d₂|)`, it is enough to search that range.) -/
def admissibleX (d₁ d₂ : ℤ) : List ℤ :=
  ((List.range (2 * max d₁.natAbs d₂.natAbs + 1)).map fun i : ℕ =>
      (i : ℤ) - (max d₁.natAbs d₂.natAbs : ℕ)).filter fun x =>
    x * x < d₁ * d₂ ∧ x % 2 = d₁ * d₂ % 2

/-- `admissibleX d₁ d₂` consists of the integers `x` with `x² < d₁d₂` and
`x ≡ d₁d₂ (mod 2)`. -/
theorem mem_admissibleX {d₁ d₂ x : ℤ} :
    x ∈ admissibleX d₁ d₂ ↔ x * x < d₁ * d₂ ∧ x % 2 = d₁ * d₂ % 2 := by
  unfold admissibleX
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  -- `x² < d₁d₂ ≤ M²` for `M = max(|d₁|, |d₂|)`, so `−M < x < M`
  set M : ℕ := max d₁.natAbs d₂.natAbs with hM
  have h₁ : |d₁| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left _ _
  have h₂ : |d₂| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right _ _
  have hprod : d₁ * d₂ ≤ (M : ℤ) * M :=
    (le_abs_self _).trans ((abs_mul d₁ d₂).le.trans
      (mul_le_mul h₁ h₂ (abs_nonneg _) (Int.natCast_nonneg M)))
  have hx : -(M : ℤ) < x ∧ x < M := by
    have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
    constructor <;> nlinarith [h.1]
  refine ⟨(x + M).toNat, ?_, ?_⟩ <;> omega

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

/-- A number `n ≥ 2` below `p²` all of whose prime factors are at least `p` is prime. -/
private theorem prime_of_lt_sq {n p : ℕ} (h2 : 2 ≤ n) (hlt : n < p * p)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) : n.Prime := by
  by_contra hn
  have h1 := Nat.minFac_sq_le_self (by omega) hn
  have h3 := hmin _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  nlinarith

/-- The two terminal cases of the trial division: `n = 1`, and `n < p²` with no prime
factor below `p`. -/
private theorem mem_one_or_prime {n p q : ℕ} (hn : n ≠ 0) (hlt : n < p * p)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) :
    (q ∈ if n < 2 then [] else if n < p * p then [n] else ([] : List ℕ)) ↔
      q.Prime ∧ q ∣ n := by
  by_cases h2 : n < 2
  · have h1 : n = 1 := by omega
    subst h1
    simp only [if_pos h2, List.not_mem_nil, Nat.dvd_one, false_iff, not_and]
    exact fun hq h => hq.ne_one h
  · rw [if_neg h2, if_pos hlt, List.mem_singleton]
    have hnp := prime_of_lt_sq (by omega) hlt hmin
    constructor
    · rintro rfl
      exact ⟨hnp, dvd_rfl⟩
    · rintro ⟨hq, hd⟩
      exact (Nat.prime_dvd_prime_iff_eq hq hnp).mp hd

/-- Trial division from `p` on, with `k + 1` steps of fuel, lists the primes dividing `n`,
provided `n < (p + k)²` and `n` has no prime factor below `p`. -/
theorem mem_primeDivisorsAux (k : ℕ) : ∀ n p : ℕ, 2 ≤ p → n ≠ 0 → n < (p + k) ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) →
    ∀ q : ℕ, q ∈ primeDivisorsAux (k + 1) n p ↔ q.Prime ∧ q ∣ n := by
  induction k with
  | zero =>
    intro n p hp hn hlt hmin q
    have hpp : n < p * p := by simpa [sq] using hlt
    rw [primeDivisorsAux, ← mem_one_or_prime hn hpp hmin, if_pos hpp, if_pos hpp]
  | succ k ih =>
    intro n p hp hn hlt hmin q
    by_cases hpp : n < p * p
    · rw [primeDivisorsAux, ← mem_one_or_prime hn hpp hmin, if_pos hpp, if_pos hpp]
    · have h2 : ¬n < 2 := by nlinarith
      have hstep : n < (p + 1 + k) ^ 2 := by rwa [show p + 1 + k = p + (k + 1) by ring]
      rw [primeDivisorsAux, if_neg h2, if_neg hpp]
      by_cases hd : n % p = 0
      · -- `p` divides `n`: it is the least prime factor of `n`
        have hpn : p ∣ n := Nat.dvd_of_mod_eq_zero hd
        have hprime : p.Prime := by
          have h1 := hmin _ (Nat.minFac_prime (by omega : p ≠ 1)) ((Nat.minFac_dvd p).trans hpn)
          exact Nat.prime_def_minFac.mpr ⟨hp, le_antisymm (Nat.minFac_le (by omega)) h1⟩
        haveI : Fact p.Prime := ⟨hprime⟩
        have hdvd : n / p ^ primeVal p n ∣ n := by
          rw [primeVal_eq_padicValNat, ← Nat.factorization_def n hprime]
          exact Nat.ordCompl_dvd n p
        have hnot : ¬p ∣ n / p ^ primeVal p n := by
          rw [primeVal_eq_padicValNat, ← Nat.factorization_def n hprime]
          exact Nat.not_dvd_ordCompl hprime hn
        have hmul : p ^ primeVal p n * (n / p ^ primeVal p n) = n := by
          rw [primeVal_eq_padicValNat, ← Nat.factorization_def n hprime]
          exact Nat.ordProj_mul_ordCompl_eq_self n p
        have hne : n / p ^ primeVal p n ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hmul
          exact hn hmul.symm
        have hle : n / p ^ primeVal p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
        rw [if_pos hd, List.mem_cons,
          ih _ (p + 1) (by omega) hne (lt_of_le_of_lt hle hstep) (fun r hr hrd => by
            have h1 := hmin r hr (hrd.trans hdvd)
            have h2 : r ≠ p := by
              rintro rfl
              exact hnot hrd
            omega) q]
        constructor
        · rintro (rfl | ⟨hq, hqd⟩)
          · exact ⟨hprime, hpn⟩
          · exact ⟨hq, hqd.trans hdvd⟩
        · rintro ⟨hq, hqd⟩
          by_cases hqp : q = p
          · exact Or.inl hqp
          · rw [← hmul] at hqd
            rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow h)) hqp
            · exact Or.inr ⟨hq, h⟩
      · -- `p` does not divide `n`
        rw [if_neg hd, ih n (p + 1) (by omega) hn hstep (fun r hr hrd => by
          have h1 := hmin r hr hrd
          have h2 : r ≠ p := by
            rintro rfl
            exact hd (Nat.mod_eq_zero_of_dvd hrd)
          omega) q]

/-- `primeDivisors n` consists of the primes dividing `n`. -/
theorem mem_primeDivisors {n q : ℕ} (hn : n ≠ 0) :
    q ∈ primeDivisors n ↔ q.Prime ∧ q ∣ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn
  exact mem_primeDivisorsAux k (k + 1) 2 le_rfl hn (by nlinarith) (fun q hq _ => hq.two_le) q

/-- `ℓ` is the only finite prime `p` with `(d, −m)_p = −1`: the condition on `x̃` in the
sum of Theorem F (`proofs/q-3-0-1.md`), for `d = d̃₁` and `m = m̃`. The Hilbert symbol is
`1` at every odd prime that divides neither `d` nor `m`, so only the primes dividing
`2dm` are inspected. -/
def HilbertNegOnlyAt (ℓ : ℕ) (d : ℤ) (m : ℕ) : Prop :=
  hilbertSym ℓ d (-(m : ℤ)) = -1 ∧
    ∀ p ∈ primeDivisors m ++ primeDivisors d.natAbs ++ [2],
      p ≠ ℓ → hilbertSym p d (-(m : ℤ)) ≠ -1

instance (ℓ : ℕ) (d : ℤ) (m : ℕ) : Decidable (HilbertNegOnlyAt ℓ d m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The summand of Theorem F of `proofs/q-3-0-1.md` for one `x̃`:
`I_ℓ(δ₁, s₁; δ₂, s₂; v_ℓ(m̃)) · ∏_{p ∣ m̃, p ≠ ℓ} N_p(m)` if `ℓ ∣ m̃ = m_x̃` and `ℓ` is the
only prime `p` with `(d̃₁, −m̃)_p = −1`, and `0` otherwise. Here `s_i = v_ℓ(f_i)`, `δ_i` says
whether `ℓ` ramifies in `ℚ(√d_i)`, `I_ℓ` is `ellFactor`, and `N_p(m)` is the local factor
of the triple `(d₁, d₂, x)` with `x = ℓ^(s₁+s₂) x̃`, so that `m = m_x = ℓ^(2(s₁+s₂)) m̃`. -/
def intersectionTerm (d₁ d₂ : ℤ) (ℓ : ℕ) (x : ℤ) : ℕ :=
  let m := mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x
  if m % ℓ = 0 ∧ HilbertNegOnlyAt ℓ (maximalDisc d₁ ℓ) m then
    ellFactor ℓ (decide (localType d₁ ℓ = .edge)) (conductorExp d₁ ℓ)
        (decide (localType d₂ ℓ = .edge)) (conductorExp d₂ ℓ) (primeVal ℓ m)
      * (((primeDivisors m).filter fun p => p ≠ ℓ).map fun p =>
          localFactorAt d₁ d₂
            (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) p).prod
  else 0

/-- The sum over `x̃` in Theorem F of `proofs/q-3-0-1.md`:
`∑_x̃ I_ℓ(δ₁, s₁; δ₂, s₂; v_ℓ(m̃)) · ∏_{p ∣ m̃, p ≠ ℓ} N_p(m)`, over the integers `x̃` with
`x̃² < d̃₁d̃₂` and `x̃ ≡ d̃₁d̃₂ (mod 2)` (the list `admissibleX d̃₁ d̃₂`). No `x̃` contributes
when `ℓ` splits in one of the two fields, and the sum is then defined to be `0`. -/
def intersectionSum (d₁ d₂ : ℤ) (ℓ : ℕ) : ℕ :=
  if localType d₁ ℓ = .line ∨ localType d₂ ℓ = .line then 0
  else ((admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)).map (intersectionTerm d₁ d₂ ℓ)).sum

/-! ### The term `H` -/

/-- The number `W = #𝒪_d^×` of units of the imaginary quadratic order of discriminant
`d` (`proofs/q-3-0-1.md`, Notation): `6` for `d = −3`, `4` for `d = −4`, `2` otherwise. -/
def unitCount (d : ℤ) : ℕ :=
  if d = -3 then 6 else if d = -4 then 4 else 2

/-- The unit count is not zero. -/
theorem unitCount_ne_zero (d : ℤ) : unitCount d ≠ 0 := by
  unfold unitCount
  split_ifs <;> decide

/-- The class number `#Pic(𝒪_d)` of the negative discriminant `d`, as the number of
reduced primitive positive definite binary quadratic forms `(a, b, c)` of discriminant
`b² − 4ac = d`: those with `|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`. A triple
with `0 ≤ b` counts once if `b = 0`, `b = a` or `a = c`, and twice (for `±b`) otherwise.
This is the number `#Pic(𝒪_d)` in the term `H` of Theorems A and F. -/
def formClassNumber (d : ℤ) : ℕ :=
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
def HasHTerm (d₁ d₂ : ℤ) (ℓ : ℕ) : Prop :=
  if d₁.natAbs < d₂.natAbs then
    0 < (primeVal ℓ d₂.natAbs - primeVal ℓ d₁.natAbs) / 2 ∧
      d₂ = d₁ * ((ℓ ^ (2 * ((primeVal ℓ d₂.natAbs - primeVal ℓ d₁.natAbs) / 2)) : ℕ) : ℤ)
  else
    0 < (primeVal ℓ d₁.natAbs - primeVal ℓ d₂.natAbs) / 2 ∧
      d₁ = d₂ * ((ℓ ^ (2 * ((primeVal ℓ d₁.natAbs - primeVal ℓ d₂.natAbs) / 2)) : ℕ) : ℤ)

instance (d₁ d₂ : ℤ) (ℓ : ℕ) : Decidable (HasHTerm d₁ d₂ ℓ) :=
  inferInstanceAs (Decidable (if _ then _ else _))

/-- The term `H` of Theorem F (`proofs/q-3-0-1.md`):
`H = (4/W) · #Pic(𝒪_d)`, with `W = #𝒪_d^×`, for the one `d` of `d₁`, `d₂` of smaller
absolute value, if `d₁/d₂ = ℓ^(2k)` with `k ≠ 0`; and `H = 0` otherwise. -/
def hTerm (d₁ d₂ : ℤ) (ℓ : ℕ) : ℚ :=
  if HasHTerm d₁ d₂ ℓ then
    if d₁.natAbs < d₂.natAbs then 4 * formClassNumber d₁ / unitCount d₁
    else 4 * formClassNumber d₂ / unitCount d₂
  else 0

/-- `W₁W₂ · H`, a natural number: `4 W' · #Pic(𝒪_d)`, with `d` the one of `d₁`, `d₂` of
smaller absolute value and `W'` the unit count of the other, if `d₁/d₂ = ℓ^(2k)` with
`k ≠ 0`; and `0` otherwise. -/
def hTermScaled (d₁ d₂ : ℤ) (ℓ : ℕ) : ℕ :=
  if HasHTerm d₁ d₂ ℓ then
    if d₁.natAbs < d₂.natAbs then 4 * unitCount d₂ * formClassNumber d₁
    else 4 * unitCount d₁ * formClassNumber d₂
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

/-- Clearing denominators: `valuationFormula` is `W₁W₂` times the right-hand side
`valuationFormulaRat` of Theorem F. -/
theorem valuationFormula_cast (d₁ d₂ : ℤ) (ℓ : ℕ) :
    (valuationFormula d₁ d₂ ℓ : ℚ) =
      unitCount d₁ * unitCount d₂ * valuationFormulaRat d₁ d₂ ℓ := by
  have h₁ : (unitCount d₁ : ℚ) ≠ 0 := by exact_mod_cast unitCount_ne_zero d₁
  have h₂ : (unitCount d₂ : ℚ) ≠ 0 := by exact_mod_cast unitCount_ne_zero d₂
  unfold valuationFormula valuationFormulaRat hTermScaled hTerm
  split_ifs
  · push_cast
    field_simp
  · push_cast
    field_simp
  · push_cast
    ring

end QuadraticOrder
