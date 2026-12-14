import QuadraticOrder.Extensions.GlobalCount

/-!
# Theorem F from its cited inputs

**Thesis.** Question 3.0.1 (research layer; not a statement of the thesis).  Theorem F of
`proofs/q-3-0-1.md` gives the valuation `v_ℓ(J(d₁, d₂)^(8/(W₁W₂)))` of a difference of
singular moduli as `H + ∑_x̃ I_ℓ · ∏_{p ≠ ℓ} N_p`.  Its left-hand side cannot be defined
here: the library has neither singular moduli nor class polynomials.  This file states
the theorem for an abstract system of data (`TheoremFInputs`) whose properties are the
statements that the proof of Theorem F takes from the literature, and proves that they
imply the formula with its explicit right-hand side `valuationFormulaRat`.

**Human-readable companion.** `proofs/thm-global-count.md`: the definition of a system of
inputs, (F1)–(F4), and Theorem 5.

**This file states/proves** (in the namespace `QuadraticOrder`):

* `nodup_primeDivisorsAux`, `nodup_primeDivisors` — the list `primeDivisors n` has no
  repetition
* `factPrimeOfPrimes` — the instance `Fact (p : ℕ).Prime` for `p : Nat.Primes`
* `LocalPair p d₁ d₂ x`, `LocalPair.optimalCount` — a pair of matrices over `ℤ_p` with
  invariants `(d₁, d₂, x)`, and the number of vertices at which both are optimally embedded
* `LocalPair.optimalCount_eq_localFactor`, `LocalPair.optimalCount_eq_one`,
  `LocalPair.optimalCount_eq_localFactorAt` — Theorem 2 of the companion for a pair
* `IsSupersingularIndex d₁ d₂ ℓ x` (decidable) — the index `x̃` can contribute to the sum
* `TheoremFInputs d₁ d₂ ℓ` — a system of inputs for Theorem F: `valuation`, `orderCount`,
  `intersection` with the four properties `valuation_eq` (F1), `orderCount_eq_zero` (F2),
  `orderCount_eq` (F3), `intersection_eq` (F4).  **These four fields are hypotheses.**
  They are quoted from the literature as argued in `proofs/q-3-0-1.md`, Part 7; nothing
  in this file proves them, and the system of inputs of `proofs/q-3-0-1.md` is not
  constructed
* `mul_pow_mem_admissibleX`, `mInvariant_mul_pow` — Step 1 of Theorem 5:
  `x = ℓ^(s₁+s₂) x̃` is an index for `(d₁, d₂)`, and `m = ℓ^(2(s₁+s₂)) m̃`
* `hilbertSym_neg_mInvariant_mul_pow`, `hilbertSym_eq_one_of_hilbertNegOnlyAt` — Step 4:
  `(d₁, -m)_p = (d̃₁, -m̃)_p`, and this symbol is `1` at every prime `p ≠ ℓ` when `ℓ` is the
  only prime at which `(d̃₁, -m̃)` has symbol `-1`
* `finprod_optimalCount` — Steps 3 and 4: the product of (F3) over all primes `p ≠ ℓ` is
  the finite product of the factors `localFactorAt d₁ d₂ x p` over the primes `p ≠ ℓ`
  dividing `m̃`
* `TheoremFInputs.intersection_mul_orderCount` — Steps 2 and 5: the term of (F1) is the
  summand of `intersectionSum`
* `TheoremFInputs.valuation_eq_valuationFormulaRat` — **Theorem 5**:
  `I.valuation = valuationFormulaRat d₁ d₂ ℓ`
* `TheoremFInputs.unitCount_mul_valuation` — the same with the denominators cleared:
  `W₁ W₂ · I.valuation = valuationFormula d₁ d₂ ℓ`
* `TheoremFInputs.nonempty_of_localPair` — the properties (F1)–(F4) are consistent: a
  system of inputs exists as soon as the pairs of matrices that (F3) asks for exist
* `example`s: the supersingular indices for `(d₁, d₂, ℓ) = (-27, -4, 3)`, and the value
  `1` that Theorem 5 gives there

**Proof strategy.** As in the companion.  For an index that is not supersingular the term
of (F1) vanishes by (F2), and so does the summand of `intersectionSum`.  For a
supersingular index, (F3) gives a pair of matrices with invariants `(d₁, d₂, x)` at every
prime `p ≠ ℓ`.  Theorem 2 of the companion (`Extensions/GlobalCount.lean`) evaluates its
count as a local factor, which is `1` when `p ∤ m`; so the product over all primes, a
`finprod` over `Nat.Primes`, is a product over the finite set of the primes `p ≠ ℓ`
dividing `m̃`, and then over the list `primeDivisors m̃`, which has no repetition.  At those
primes the symbol `(d₁, -m)_p = (d̃₁, -m̃)_p` is not `-1`, hence `1`, and the local factor
is `localFactorAt`.  With (F4) the term is `intersectionTerm`.

**Divergence from thesis.** Not in the thesis.  Relative to `proofs/q-3-0-1.md`: the
condition on `x̃` in the sum is `IsSupersingularIndex`, which adds to the Hilbert condition
of Theorem F the three conditions that `intersectionTerm` and `intersectionSum` test
(they follow from the Hilbert condition: `isSupersingularIndex_iff_hilbertNegOnlyAt` and
`isSupersingularIndex_iff_forall_prime` in `Extensions/SupersingularIndex.lean`); the pairs
of matrices of (F3) have
invariants `(d₁, d₂, x)` rather than `(d̃₁, d̃₂, x̃)` (equivalent: Remarks of the companion).
The hypothesis `IsDiscriminant d_i` of Theorem 5 is used only through `d_i ≡ 0, 1 (mod 4)`.

**Status.** WP-N (N7c) proved.  The fields (F1)–(F4) of `TheoremFInputs` are hypotheses.
-/

namespace QuadraticOrder

open Matrix

/-! ### The list of the prime divisors has no repetition -/

/-- Trial division from `p` on, with `k + 1` steps of fuel, lists no prime twice, under
the hypotheses of `mem_primeDivisorsAux`. -/
theorem nodup_primeDivisorsAux (k : ℕ) : ∀ n p : ℕ, 2 ≤ p → n ≠ 0 → n < (p + k) ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) → (primeDivisorsAux (k + 1) n p).Nodup := by
  induction k with
  | zero =>
    intro n p _ _ hlt _
    have hpp : n < p * p := by simpa [sq] using hlt
    rw [primeDivisorsAux, if_pos hpp]
    split_ifs
    · exact List.nodup_nil
    · exact List.nodup_singleton n
  | succ k ih =>
    intro n p hp hn hlt hmin
    by_cases hpp : n < p * p
    · rw [primeDivisorsAux, if_pos hpp]
      split_ifs
      · exact List.nodup_nil
      · exact List.nodup_singleton n
    · have h2 : ¬n < 2 := by nlinarith
      have hstep : n < (p + 1 + k) ^ 2 := by rwa [show p + 1 + k = p + (k + 1) by ring]
      rw [primeDivisorsAux, if_neg h2, if_neg hpp]
      by_cases hd : n % p = 0
      · -- `p` divides `n`: it is prime, and it does not divide the cofactor `n / p^v`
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
        have hne : n / p ^ primeVal p n ≠ 0 := fun h0 => by
          rw [h0] at hnot
          exact hnot (dvd_zero p)
        have hle : n / p ^ primeVal p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
        have hmin' : ∀ r : ℕ, r.Prime → r ∣ n / p ^ primeVal p n → p + 1 ≤ r := fun r hr hrd => by
          have h1 := hmin r hr (hrd.trans hdvd)
          have h2 : r ≠ p := by
            rintro rfl
            exact hnot hrd
          omega
        rw [if_pos hd, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih _ (p + 1) (by omega) hne (lt_of_le_of_lt hle hstep) hmin'⟩
        exact hnot ((mem_primeDivisorsAux k _ (p + 1) (by omega) hne
          (lt_of_le_of_lt hle hstep) hmin' p).mp hmem).2
      · -- `p` does not divide `n`
        rw [if_neg hd]
        exact ih n (p + 1) (by omega) hn hstep (fun r hr hrd => by
          have h1 := hmin r hr hrd
          have h2 : r ≠ p := by
            rintro rfl
            exact hd (Nat.mod_eq_zero_of_dvd hrd)
          omega)

/-- `primeDivisors n` lists every prime divisor of `n` once. -/
theorem nodup_primeDivisors (n : ℕ) : (primeDivisors n).Nodup := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact List.nodup_nil
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact nodup_primeDivisorsAux k (k + 1) 2 le_rfl hn.ne' (by nlinarith)
      (fun q hq _ => hq.two_le)

/-! ### Pairs of matrices with given invariants -/

/-- An element of `Nat.Primes` is a prime number: the instance by which the lattice tree
`LatticeVertex p` and the ring `ℤ_[p]` are available for `p : Nat.Primes`. -/
instance factPrimeOfPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime :=
  ⟨p.2⟩

/-- **A pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`**: two matrices `fst`,
`snd` in `M₂(ℤ_p)` with discriminants `d₁`, `d₂` and with
`2 tr(fst · snd) - tr fst · tr snd = x`.  In (F3) of `proofs/thm-global-count.md` it is the
pair `(τ_{1,p}, τ_{2,p})`: the images of the two generators of the orders under an
isomorphism of the quaternion algebra at `p` with `M₂(ℚ_p)` that takes a maximal order to
`M₂(ℤ_p)`. -/
structure LocalPair (p : ℕ) [Fact p.Prime] (d₁ d₂ x : ℤ) where
  /-- The first matrix, of discriminant `d₁`. -/
  fst : Matrix (Fin 2) (Fin 2) ℤ_[p]
  /-- The second matrix, of discriminant `d₂`. -/
  snd : Matrix (Fin 2) (Fin 2) ℤ_[p]
  /-- The pair has invariants `(d₁, d₂, x)`. -/
  hasInvariants : HasInvariants fst snd d₁ d₂ x

namespace LocalPair

variable {p : ℕ} [Fact p.Prime] {d₁ d₂ x : ℤ}

/-- The number of vertices of the lattice tree at which both matrices of the pair are
optimally embedded: the number `c_p` of (F3) of `proofs/thm-global-count.md`. -/
noncomputable def optimalCount (P : LocalPair p d₁ d₂ x) : ℕ :=
  {v | IsOptimalAt P.fst v ∧ IsOptimalAt P.snd v}.ncard

/-- Theorem 2 of `proofs/thm-global-count.md` for a pair: the count is the local factor of
the local data of `d₁`, `d₂` and of `v_p(m)`. -/
theorem optimalCount_eq_localFactor (P : LocalPair p d₁ d₂ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) :
    P.optimalCount =
      localFactor p (localType d₁ p) (conductorExp d₁ p) (localType d₂ p) (conductorExp d₂ p)
        (primeVal p (mInvariant d₁ d₂ x)) :=
  P.hasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX hd₁ hd₂ hx

/-- The count of a pair is `1` at a prime that does not divide `m`. -/
theorem optimalCount_eq_one (P : LocalPair p d₁ d₂ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) (hp : ¬p ∣ mInvariant d₁ d₂ x) : P.optimalCount = 1 :=
  P.hasInvariants.ncard_setOf_isOptimalAt_eq_one hd₁ hd₂ hx hp

/-- The count of a pair is the factor `N_p(m)` of Definition 1 of `proofs/q-3-0-1.md` when
the symbol `(d₁, -m)_p` is `1`. -/
theorem optimalCount_eq_localFactorAt (P : LocalPair p d₁ d₂ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) (hs : hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1) :
    P.optimalCount = localFactorAt d₁ d₂ x p :=
  P.hasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt hd₁ hd₂ hx hs

end LocalPair

/-! ### The inputs of Theorem F -/

/-- **Supersingular index** (`proofs/thm-global-count.md`, before (F)): the index
`x = x̃` of the sum of Theorem F can contribute.  With `d̃_i = maximalDisc d_i ℓ` and
`m̃ = mInvariant d̃₁ d̃₂ x`, the condition of Theorem F is the second one: `ℓ` is the only
prime `p` with `(d̃₁, -m̃)_p = -1`.  The three other conditions — `ℓ ∣ m̃`, and `ℓ` split in
neither of the two fields — are consequences of it for an actual pair of orders (the
quaternion algebra is then ramified at `ℓ`).  They are part of the definition because the
functions `intersectionTerm` and `intersectionSum`, which compute the right-hand side,
test them.  The implication is a statement about the Hilbert symbol alone (the symbol at `ℓ`
is `1` when `d̃₁` or `d̃₂` is a square in `ℚ_ℓ`, and when `ℓ ∤ m̃`); it is proved in
`Extensions/SupersingularIndex.lean` (`isSupersingularIndex_iff_hilbertNegOnlyAt`; with the
quantifier over all primes, `isSupersingularIndex_iff_forall_prime`), which imports this
file. -/
def IsSupersingularIndex (d₁ d₂ : ℤ) (ℓ : ℕ) (x : ℤ) : Prop :=
  mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x % ℓ = 0 ∧
    HilbertNegOnlyAt ℓ (maximalDisc d₁ ℓ)
      (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) ∧
    localType d₁ ℓ ≠ .line ∧ localType d₂ ℓ ≠ .line

/-- Whether `x̃` is a supersingular index is decided by evaluating the four conditions. -/
instance (d₁ d₂ : ℤ) (ℓ : ℕ) (x : ℤ) : Decidable (IsSupersingularIndex d₁ d₂ ℓ x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **A system of inputs for Theorem F** for `(d₁, d₂, ℓ)`
(`proofs/thm-global-count.md`, Definition): a rational number and two functions on the
index set `admissibleX d̃₁ d̃₂` of the sum, `d̃_i = maximalDisc d_i ℓ`, with the properties
(F1)–(F4).  The four properties are the statements that the proof of Theorem F in
`proofs/q-3-0-1.md`, Part 7, takes from the literature; here they are hypotheses.  For
the objects of that proof, `valuation` is `v_ℓ(J(d₁, d₂)^(8/(W₁W₂)))`, `orderCount x̃` is a
number of maximal orders of a quaternion algebra, and `intersection x̃` is an intersection
number of two divisors in a deformation space.  Write `s_i = conductorExp d_i ℓ`. -/
structure TheoremFInputs (d₁ d₂ : ℤ) (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- The number `ν = v_ℓ(J(d₁, d₂)^(8/(W₁W₂)))`. -/
  valuation : ℚ
  /-- For `x̃`: the number `n(x̃)` of maximal orders, in the quaternion algebra generated by
  a pair with invariants `(d̃₁, d̃₂, x̃)`, in which the two orders of discriminants `d₁`, `d₂`
  are optimally embedded away from `ℓ` (`proofs/q-3-0-1.md`, Part 3, Step 1 and Part 7,
  Step 5). -/
  orderCount : ℤ → ℕ
  /-- For `x̃`: the intersection number `ι(x̃)` at a supersingular point
  (`proofs/q-3-0-1.md`, Part 7, Step 1). -/
  intersection : ℤ → ℕ
  /-- **(F1) Reduction** (`proofs/q-3-0-1.md`, Part 7, Steps 3–7):
  `ν = H + ∑_x̃ ι(x̃) n(x̃)`. -/
  valuation_eq : valuation = hTerm d₁ d₂ ℓ +
    ((admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)).map fun x =>
      (intersection x * orderCount x : ℚ)).sum
  /-- **(F2) The algebra**: there is no maximal order to count unless the quaternion
  algebra is the one ramified at `ℓ` and `∞`. -/
  orderCount_eq_zero : ∀ x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ),
    ¬IsSupersingularIndex d₁ d₂ ℓ x → orderCount x = 0
  /-- **(F3) Local–global**: for a supersingular index there is, at every prime `p ≠ ℓ`,
  a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`, `x = ℓ^(s₁+s₂) x̃`, such that
  `n(x̃)` is the product over all `p ≠ ℓ` of the numbers of vertices at which the pair at
  `p` is optimally embedded. -/
  orderCount_eq : ∀ x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ),
    IsSupersingularIndex d₁ d₂ ℓ x →
    ∃ P : ∀ p : Nat.Primes, (p : ℕ) ≠ ℓ →
        LocalPair p d₁ d₂ (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)),
      orderCount x = ∏ᶠ (p : Nat.Primes) (h : (p : ℕ) ≠ ℓ), (P p h).optimalCount
  /-- **(F4) The intersection number** (Gross–Keating, with Lemma G of
  `proofs/q-3-0-1.md`): for a supersingular index, `ι(x̃) = I_ℓ(δ₁, s₁; δ₂, s₂; v_ℓ(m̃))`. -/
  intersection_eq : ∀ x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ),
    IsSupersingularIndex d₁ d₂ ℓ x →
    intersection x =
      ellFactor ℓ (decide (localType d₁ ℓ = .edge)) (conductorExp d₁ ℓ)
        (decide (localType d₂ ℓ = .edge)) (conductorExp d₂ ℓ)
        (primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x))

/-! ### Step 1: the triple `(d₁, d₂, x)` -/

section Triple

variable {d₁ d₂ x : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- Step 1 of Theorem 5: if `x̃² < d̃₁ d̃₂` and `x̃ ≡ d̃₁ d̃₂ (mod 2)`, then `x = ℓ^(s₁+s₂) x̃`
satisfies `x² < d₁ d₂` and `x ≡ d₁ d₂ (mod 2)`. -/
theorem mul_pow_mem_admissibleX
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ) ∈ admissibleX d₁ d₂ := by
  rw [mem_admissibleX] at hx ⊢
  obtain ⟨hlt, hpar⟩ := hx
  have hℓ : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  -- `d₁ d₂ = c² d̃₁ d̃₂` with `c = ℓ^(s₁+s₂) > 0`
  have hprod : d₁ * d₂ = ((ℓ : ℤ) ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ)) ^ 2 *
      (maximalDisc d₁ ℓ * maximalDisc d₂ ℓ) := by
    have h₁ := eq_pow_mul_maximalDisc (p := ℓ) d₁
    have h₂ := eq_pow_mul_maximalDisc (p := ℓ) d₂
    linear_combination d₂ * h₁ +
      (ℓ : ℤ) ^ (2 * conductorExp d₁ ℓ) * maximalDisc d₁ ℓ * h₂
  have hcast : ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ) =
      (ℓ : ℤ) ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) := by push_cast; rfl
  have hc0 : 0 < (ℓ : ℤ) ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) := pow_pos hℓ _
  rw [hcast, hprod]
  generalize (ℓ : ℤ) ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) = c at hc0 ⊢
  generalize maximalDisc d₁ ℓ * maximalDisc d₂ ℓ = E at hlt hpar ⊢
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hc0 hc0)]
  · -- parity: `x c - c² E = (x - E) c + E c (1 - c)` is even
    have h2 : (2 : ℤ) ∣ x * c - c ^ 2 * E := by
      obtain ⟨k, hk⟩ : ∃ k, x = E + 2 * k := ⟨(x - E) / 2, by omega⟩
      rcases Int.even_or_odd' c with ⟨j, hj | hj⟩
      · exact ⟨k * c + E * j * (1 - c), by rw [hk]; linear_combination (E * (1 - c)) * hj⟩
      · exact ⟨k * c - E * c * j, by rw [hk]; linear_combination (-(E * c)) * hj⟩
    omega

/-- Step 1 of Theorem 5: `m = ℓ^(2(s₁+s₂)) m̃`, for `m = m_x` with `x = ℓ^(s₁+s₂) x̃` and
`m̃ = m_x̃`. -/
theorem mInvariant_mul_pow (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    mInvariant d₁ d₂ (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) =
      ℓ ^ (2 * (conductorExp d₁ ℓ + conductorExp d₂ ℓ)) *
        mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := by
  have e₁ := four_mul_mInvariant hd₁ hd₂ (mul_pow_mem_admissibleX hx)
  have e₂ := four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have h₁ := eq_pow_mul_maximalDisc (p := ℓ) d₁
  have h₂ := eq_pow_mul_maximalDisc (p := ℓ) d₂
  push_cast at e₁
  have h4 : (4 : ℤ) * (mInvariant d₁ d₂
        (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) : ℤ) =
      4 * ((ℓ : ℤ) ^ (2 * (conductorExp d₁ ℓ + conductorExp d₂ ℓ)) *
        (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) := by
    push_cast
    linear_combination e₁ - (ℓ : ℤ) ^ (2 * (conductorExp d₁ ℓ + conductorExp d₂ ℓ)) * e₂ +
      d₂ * h₁ + (ℓ : ℤ) ^ (2 * conductorExp d₁ ℓ) * maximalDisc d₁ ℓ * h₂
  exact_mod_cast mul_left_cancel₀ (by norm_num) h4

/-- Step 4 of Theorem 5: `(d₁, -m)_p = (d̃₁, -m̃)_p` at every prime `p`, because
`d₁ = d̃₁ (ℓ^s₁)²` and `m = m̃ (ℓ^(s₁+s₂))²`. -/
theorem hilbertSym_neg_mInvariant_mul_pow (p : ℕ) [Fact p.Prime]
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    hilbertSym p d₁ (-(mInvariant d₁ d₂
        (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) : ℤ)) =
      hilbertSym p (maximalDisc d₁ ℓ)
        (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hD : maximalDisc d₁ ℓ ≠ 0 := (ne_zero_of_mem_admissibleX hx).1
  have hm : (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ) ≠ 0 := by
    exact_mod_cast mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have e₁ : maximalDisc d₁ ℓ * ((ℓ : ℤ) ^ conductorExp d₁ ℓ) ^ 2 = d₁ := by
    linear_combination (-1 : ℤ) * eq_pow_mul_maximalDisc (p := ℓ) d₁
  have e₂ : (-((ℓ ^ (2 * (conductorExp d₁ ℓ + conductorExp d₂ ℓ)) *
        mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℕ) : ℤ)) =
      -(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ) *
        ((ℓ : ℤ) ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ)) ^ 2 := by
    push_cast
    ring
  rw [mInvariant_mul_pow hd₁ hd₂ hx, e₂,
    hilbertSym_mul_sq_right _ (neg_ne_zero.mpr hm) (pow_ne_zero _ hℓ),
    ← hilbertSym_mul_sq_left hD (pow_ne_zero (conductorExp d₁ ℓ) hℓ), e₁]

/-- Step 4 of Theorem 5, at every prime `p ≠ ℓ`: if `ℓ` is the only prime at which
`(d̃₁, -m̃)` has symbol `-1`, then `(d₁, -m)_p = 1`.  The condition `HilbertNegOnlyAt` is
tested at the primes dividing `2 d̃₁ m̃`; at the other primes the symbol is `1` by
`hilbertSym_eq_one_of_not_dvd`. -/
theorem hilbertSym_eq_one_of_hilbertNegOnlyAt
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hH : HilbertNegOnlyAt ℓ (maximalDisc d₁ ℓ)
      (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x))
    (p : ℕ) [Fact p.Prime] (hp : p ≠ ℓ) :
    hilbertSym p d₁ (-(mInvariant d₁ d₂
        (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) : ℤ)) = 1 := by
  have hD : maximalDisc d₁ ℓ ≠ 0 := (ne_zero_of_mem_admissibleX hx).1
  have hm0 : mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x ≠ 0 :=
    mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  rw [hilbertSym_neg_mInvariant_mul_pow p hd₁ hd₂ hx]
  by_cases hmem : p ∈ primeDivisors (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) ++
      primeDivisors (maximalDisc d₁ ℓ).natAbs ++ [2]
  · -- a prime dividing `2 d̃₁ m̃`: the symbol is `±1` and not `-1`
    exact (hilbertSym_eq_one_or_neg_one hD
      (neg_ne_zero.mpr (by exact_mod_cast hm0))).resolve_right (hH.2 p hmem hp)
  · -- an odd prime dividing neither `d̃₁` nor `m̃`
    simp only [List.mem_append, List.mem_singleton, not_or] at hmem
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
    have hpp : p.Prime := Fact.out
    refine hilbertSym_eq_one_of_not_dvd h3 (fun hdiv => ?_) (fun hdiv => ?_)
    · exact h2 ((mem_primeDivisors (Int.natAbs_ne_zero.mpr hD)).mpr
        ⟨hpp, Int.natCast_dvd.mp hdiv⟩)
    · exact h1 ((mem_primeDivisors hm0).mpr
        ⟨hpp, Int.natCast_dvd_natCast.mp ((dvd_neg).mp hdiv)⟩)

end Triple

/-! ### Steps 3 and 4: the number of maximal orders -/

section Product

variable {d₁ d₂ x : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- Steps 3 and 4 of Theorem 5: for an index `x̃` at which `ℓ` is the only prime `p` with
`(d̃₁, -m̃)_p = -1`, and for any choice of a pair of matrices with invariants `(d₁, d₂, x)`
at every prime `p ≠ ℓ`, the product of the counts over all `p ≠ ℓ` is the finite product
of the factors `N_p(m)` over the primes `p ≠ ℓ` dividing `m̃`. -/
theorem finprod_optimalCount (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hH : HilbertNegOnlyAt ℓ (maximalDisc d₁ ℓ)
      (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x))
    (P : ∀ p : Nat.Primes, (p : ℕ) ≠ ℓ →
      LocalPair p d₁ d₂ (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ))) :
    ∏ᶠ (p : Nat.Primes) (h : (p : ℕ) ≠ ℓ), (P p h).optimalCount =
      (((primeDivisors (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)).filter
          fun p => p ≠ ℓ).map fun p =>
        localFactorAt d₁ d₂
          (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) p).prod := by
  have hX := mul_pow_mem_admissibleX hx
  have hM := mInvariant_mul_pow hd₁ hd₂ hx
  have hm0 : mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x ≠ 0 :=
    mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  -- Step 4: the symbol `(d₁, -m)_p` is `1` at the primes `p ≠ ℓ`
  have hs : ∀ p : Nat.Primes, (p : ℕ) ≠ ℓ → hilbertSym p d₁ (-(mInvariant d₁ d₂
      (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) : ℤ)) = 1 :=
    fun p h => hilbertSym_eq_one_of_hilbertNegOnlyAt hd₁ hd₂ hx hH (p : ℕ) h
  generalize hXdef : x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ) = X at *
  generalize hmdef : mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x = m at *
  -- membership in the list of the primes `p ≠ ℓ` dividing `m̃`
  have hmem : ∀ q : ℕ, q ∈ (primeDivisors m).filter (fun p => p ≠ ℓ) ↔
      (q.Prime ∧ q ∣ m) ∧ q ≠ ℓ := fun q => by
    rw [List.mem_filter, mem_primeDivisors hm0, decide_eq_true_eq]
  -- a prime `p ≠ ℓ` divides `m` if and only if it divides `m̃`
  have hdvd : ∀ p : Nat.Primes, (p : ℕ) ≠ ℓ → ((p : ℕ) ∣ mInvariant d₁ d₂ X ↔ (p : ℕ) ∣ m) :=
    fun p h => by
      rw [hM]
      exact Nat.Coprime.dvd_mul_left
        (((Nat.coprime_primes p.2 (Fact.out : ℓ.Prime)).mpr h).pow_right _)
  -- Step 3: the factor at `p ≠ ℓ` is `N_p(m)` if `p ∣ m̃`, and `1` otherwise
  have key : ∀ p : Nat.Primes, (if h : (p : ℕ) ≠ ℓ then (P p h).optimalCount else 1) =
      if (p : ℕ) ∈ (primeDivisors m).filter (fun p => p ≠ ℓ)
      then localFactorAt d₁ d₂ X p else 1 := fun p => by
    by_cases h : (p : ℕ) ≠ ℓ
    · rw [dif_pos h]
      by_cases hpm : (p : ℕ) ∣ m
      · rw [if_pos ((hmem p).mpr ⟨⟨p.2, hpm⟩, h⟩)]
        exact (P p h).optimalCount_eq_localFactorAt hd₁ hd₂ hX (hs p h)
      · rw [if_neg fun hc => hpm ((hmem p).mp hc).1.2]
        exact (P p h).optimalCount_eq_one hd₁ hd₂ hX fun hc => hpm ((hdvd p h).mp hc)
    · rw [dif_neg h, if_neg fun hc => h ((hmem p).mp hc).2]
  -- the product over all primes is a product over the list
  have hsub : (Function.mulSupport fun p : Nat.Primes =>
      if (p : ℕ) ∈ (primeDivisors m).filter (fun p => p ≠ ℓ)
      then localFactorAt d₁ d₂ X p else 1) ⊆
      (↑(((primeDivisors m).filter fun p => p ≠ ℓ).toFinset.subtype Nat.Prime) :
        Set {q : ℕ // q.Prime}) := fun p hp => by
    rw [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Finset.mem_subtype, List.mem_toFinset]
    by_contra hc
    exact hp (if_neg hc)
  rw [finprod_congr fun p : Nat.Primes => finprod_eq_dif fun h => (P p h).optimalCount,
    finprod_congr key, finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_congr rfl fun p hp => if_pos (by
      rwa [Finset.mem_subtype, List.mem_toFinset] at hp)]
  exact (Finset.prod_subtype_of_mem (fun q => localFactorAt d₁ d₂ X q) fun q hq => by
    rw [List.mem_toFinset] at hq
    exact ((hmem q).mp hq).1.1).trans (List.prod_toFinset _ ((nodup_primeDivisors m).filter _))

end Product

/-! ### Theorem F from its inputs -/

namespace TheoremFInputs

variable {d₁ d₂ x : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- Steps 2 and 5 of Theorem 5: the term `ι(x̃) n(x̃)` of (F1) is the summand of
`intersectionSum`, which is `intersectionTerm d₁ d₂ ℓ x̃` unless `ℓ` splits in one of the
two fields. -/
theorem intersection_mul_orderCount (I : TheoremFInputs d₁ d₂ ℓ)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    I.intersection x * I.orderCount x =
      if localType d₁ ℓ = .line ∨ localType d₂ ℓ = .line then 0
      else intersectionTerm d₁ d₂ ℓ x := by
  by_cases hss : IsSupersingularIndex d₁ d₂ ℓ x
  · -- a supersingular index: (F3), (F4) and `finprod_optimalCount`
    obtain ⟨P, hP⟩ := I.orderCount_eq x hx hss
    obtain ⟨hm, hH, hl₁, hl₂⟩ := hss
    rw [if_neg (not_or.mpr ⟨hl₁, hl₂⟩), I.intersection_eq x hx ⟨hm, hH, hl₁, hl₂⟩, hP,
      finprod_optimalCount hd₁ hd₂ hx hH P]
    simp only [intersectionTerm]
    rw [if_pos ⟨hm, hH⟩]
  · -- not a supersingular index: (F2), and the summand is zero
    rw [I.orderCount_eq_zero x hx hss, mul_zero]
    split_ifs with hl
    · rfl
    · simp only [intersectionTerm]
      rw [if_neg fun hc => hss ⟨hc.1, hc.2, fun e => hl (Or.inl e), fun e => hl (Or.inr e)⟩]

/-- **Theorem F from its inputs** (`proofs/thm-global-count.md`, Theorem 5): if
`(valuation, orderCount, intersection)` is a system of inputs for Theorem F for two
discriminants `d₁`, `d₂` of imaginary quadratic orders and a prime `ℓ`, then `valuation`
is the right-hand side `valuationFormulaRat d₁ d₂ ℓ` of Theorem F:
`H + ∑_x̃ I_ℓ(δ₁, s₁; δ₂, s₂; v_ℓ(m̃)) · ∏_{p ∣ m̃, p ≠ ℓ} N_p(m)`. -/
theorem valuation_eq_valuationFormulaRat (I : TheoremFInputs d₁ d₂ ℓ)
    (hd₁ : IsDiscriminant d₁) (hd₂ : IsDiscriminant d₂) :
    I.valuation = valuationFormulaRat d₁ d₂ ℓ := by
  rw [I.valuation_eq, valuationFormulaRat]
  congr 1
  -- each term of (F1) is the summand of `intersectionSum`
  have hterm : ((admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)).map fun x =>
        (I.intersection x * I.orderCount x : ℚ)) =
      (admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)).map fun x =>
        (((if localType d₁ ℓ = .line ∨ localType d₂ ℓ = .line then 0
          else intersectionTerm d₁ d₂ ℓ x : ℕ) : ℕ) : ℚ) :=
    List.map_congr_left fun x hx => by
      rw [← I.intersection_mul_orderCount hd₁.2 hd₂.2 hx, Nat.cast_mul]
  rw [hterm, intersectionSum]
  split_ifs with hl
  · simp
  · rw [Nat.cast_list_sum, List.map_map]
    rfl

/-- **Theorem F from its inputs, with the denominators cleared**: `W₁ W₂ · valuation` is
the natural number `valuationFormula d₁ d₂ ℓ`, for `W_i = unitCount d_i`. -/
theorem unitCount_mul_valuation (I : TheoremFInputs d₁ d₂ ℓ)
    (hd₁ : IsDiscriminant d₁) (hd₂ : IsDiscriminant d₂) :
    (unitCount d₁ * unitCount d₂ : ℚ) * I.valuation = valuationFormula d₁ d₂ ℓ := by
  rw [I.valuation_eq_valuationFormulaRat hd₁ hd₂, valuationFormula_cast]

/-- **The properties (F1)–(F4) are consistent, given the pairs of (F3)**
(`proofs/thm-global-count.md`, Remarks): if at every supersingular index `x̃` and every
prime `p ≠ ℓ` there is a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`, then a
system of inputs exists.  It is the system in which `orderCount` and `intersection` are
defined by the formulas that Theorem 5 derives and `valuation` by (F1).  This is a check
of the hypotheses of Theorem 5 against each other; it says nothing about `J(d₁, d₂)`. -/
theorem nonempty_of_localPair (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hP : ∀ x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ),
      IsSupersingularIndex d₁ d₂ ℓ x → ∀ p : Nat.Primes, (p : ℕ) ≠ ℓ →
        Nonempty (LocalPair p d₁ d₂
          (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)))) :
    Nonempty (TheoremFInputs d₁ d₂ ℓ) :=
  ⟨{  valuation := hTerm d₁ d₂ ℓ +
        ((admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)).map fun x =>
          ((ellFactor ℓ (decide (localType d₁ ℓ = .edge)) (conductorExp d₁ ℓ)
              (decide (localType d₂ ℓ = .edge)) (conductorExp d₂ ℓ)
              (primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)) : ℕ) *
            ((if IsSupersingularIndex d₁ d₂ ℓ x then
              (((primeDivisors (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)).filter
                  fun p => p ≠ ℓ).map fun p =>
                localFactorAt d₁ d₂
                  (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) p).prod
              else 0 : ℕ) : ℚ))).sum
      orderCount := fun x =>
        if IsSupersingularIndex d₁ d₂ ℓ x then
          (((primeDivisors (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)).filter
              fun p => p ≠ ℓ).map fun p =>
            localFactorAt d₁ d₂
              (x * ((ℓ ^ (conductorExp d₁ ℓ + conductorExp d₂ ℓ) : ℕ) : ℤ)) p).prod
        else 0
      intersection := fun x =>
        ellFactor ℓ (decide (localType d₁ ℓ = .edge)) (conductorExp d₁ ℓ)
          (decide (localType d₂ ℓ = .edge)) (conductorExp d₂ ℓ)
          (primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x))
      valuation_eq := rfl
      orderCount_eq_zero := fun _ _ h => if_neg h
      orderCount_eq := fun x hx hss =>
        ⟨fun p h => (hP x hx hss p h).some,
          (if_pos hss).trans (finprod_optimalCount hd₁ hd₂ hx hss.2.1 _).symm⟩
      intersection_eq := fun _ _ _ => rfl }⟩

end TheoremFInputs

/-! ### An instance: `(d₁, d₂, ℓ) = (-27, -4, 3)`

Here `d₁ = -3 · 3²` has conductor `3`, so `s₁ = 1`, `d̃₁ = -3`, and `x = 3 x̃`.  The index
set is `x̃ ∈ {-2, 0, 2}`, with `m̃ = 2, 3, 2`; the supersingular index is `x̃ = 0`. -/

/-- The index set of the sum for `(d₁, d₂, ℓ) = (-27, -4, 3)`. -/
example : admissibleX (maximalDisc (-27) 3) (maximalDisc (-4) 3) = [-2, 0, 2] := by decide

/-- For `(d₁, d₂, ℓ) = (-27, -4, 3)`, the index `x̃ = 0` is supersingular. -/
example : IsSupersingularIndex (-27) (-4) 3 0 := by decide

/-- For `(d₁, d₂, ℓ) = (-27, -4, 3)`, the index `x̃ = 2` is not supersingular: `3 ∤ m̃ = 2`. -/
example : ¬IsSupersingularIndex (-27) (-4) 3 2 := by decide

/-- For `(d₁, d₂, ℓ) = (-27, -4, 3)`, where `W₁ W₂ = 8`: every system of inputs has
`valuation = 1`.  (The actual value: `J(-27, -4) = -12288000 - 1728 = -2⁶ · 3 · 11² · 23²`
has `3`-adic valuation `1`.) -/
example (I : TheoremFInputs (-27) (-4) 3) : I.valuation = 1 := by
  have h := I.unitCount_mul_valuation ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have h8 : valuationFormula (-27) (-4) 3 = 8 := by decide
  have hu : (unitCount (-27) : ℚ) * (unitCount (-4) : ℚ) = 8 := by norm_num [unitCount]
  rw [h8, hu, Nat.cast_ofNat] at h
  linarith

end QuadraticOrder
