import QuadraticOrder.RootCounting.IntegerRoots
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Root counts of `g_D` modulo prime powers, `D` fundamental (Proposition 3.1.1, E1)

**Thesis.** §3.1, Proposition 3.1.1 — the root-count input of its proof by
route R2 of `WORKPLAN.md` (the thesis itself argues by unique factorization of
ideals; see "Divergence from thesis").  For a fundamental discriminant `D`, a
prime `p` and `i ≥ 1`, the number `ρ(p^i)` of roots of
`g(x) = x² − D·x + (D² − D)/4` modulo `p^i` is `2` if `(D/p) = 1`, `0` if
`(D/p) = −1`, and, if `(D/p) = 0`, it is `1` for `i = 1` and `0` for `i ≥ 2`.

**Human-readable companion.** `proofs/prop-3-1-1.md`, Steps 1–4.

**This file states/proves:**

* `not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one`,
  `not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one`,
  `dvd_of_kroneckerAtPrime_eq_zero` — Step 1: what the symbol says about roots
  modulo `p`
* `not_dvd_two_mul_sub_of_dvd_normEval`, `exists_dvd_normEval_pow_succ`,
  `exists_dvd_normEval_pow`, `dvd_normEval_pow_iff`,
  `rootCountMod_prime_pow_eq_two`, `rootCountMod_prime_pow_eq_zero` — Step 2:
  the unramified case (simple roots, one Hensel step, exactly two roots)
* `exists_dvd_normEval_of_dvd`, `dvd_two_mul_sub_of_dvd_normEval`,
  `dvd_sub_of_dvd_normEval`, `rootCountMod_prime_eq_one`, `not_sq_dvd_normEval`,
  `rootCountMod_prime_pow_eq_zero_of_dvd` — Step 3: the ramified case
* `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_one`,
  `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_neg_one`,
  `rootCountMod_prime_of_kroneckerAtPrime_eq_zero`,
  `rootCountMod_prime_pow_of_kroneckerAtPrime_eq_zero` — Step 4: the table

**Proof strategy.** As in the companion, uniformly in `p` (including `p = 2`)
except inside Step 1 and Step 3 (a), (c), where the definition of the symbol
and of a fundamental discriminant split on `p = 2`.  Every count is reduced,
through (R0)–(R2) of `RootCounting/IntegerRoots.lean`, to divisibility
statements about the integer `normEval D a`, which are derived from the
identities (I1)–(I3) of the same file.  Step 2 is one Hensel step by hand: from
the Bézout relation `s·p + r·(2a − D) = 1` and (I3); the two roots at level
`i` are `a` and `D − a` by the factorization (I2).

**Divergence from thesis.** The thesis derives Proposition 3.1.1 from the
unique factorization of ideals in the Dedekind domain `O_K`; that argument
needs `D ≠ 1`, which the frozen statements do not assume
(`proofs/prop-3-1-1.md`, Remarks 1–2).  Every lemma of this file except
`not_sq_dvd_normEval` and its two consequences holds for every integer
`D ≡ 0, 1 (mod 4)`, fundamental or not.

**Status.** WP-E (E1) proved.  New general lemmas; no frozen statement lives
in this file.
-/

namespace QuadraticOrder

variable {D : ℤ} {p : ℕ}

/-! ### Step 1: what the symbol says about roots modulo `p` -/

/-- An odd prime dividing `4·z` divides `z`. -/
private lemma dvd_of_dvd_four_mul (hp : p.Prime) (hp2 : p ≠ 2) {z : ℤ}
    (h : (p : ℤ) ∣ 4 * z) : (p : ℤ) ∣ z := by
  refine ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_left fun h4 => hp2 ?_
  have h4' : p ∣ 2 ^ 2 := by exact_mod_cast h4
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4')

/-- At `p = 2` the symbol is `1` only if `D ≡ 1 (mod 8)`. -/
private lemma emod_eight_of_kroneckerAtPrime_two_eq_one [Fact (Nat.Prime 2)]
    (h : kroneckerAtPrime D 2 = 1) : D % 8 = 1 := by
  by_contra h1
  rw [kroneckerAtPrime, if_pos rfl, if_neg h1] at h
  by_cases h5 : D % 8 = 5
  · rw [if_pos h5] at h
    exact absurd h (by norm_num)
  · rw [if_neg h5] at h
    exact absurd h (by norm_num)

/-- At `p = 2` the symbol is `−1` only if `D ≡ 5 (mod 8)`. -/
private lemma emod_eight_of_kroneckerAtPrime_two_eq_neg_one [Fact (Nat.Prime 2)]
    (h : kroneckerAtPrime D 2 = -1) : D % 8 = 5 := by
  by_contra h5
  rw [kroneckerAtPrime, if_pos rfl] at h
  by_cases h1 : D % 8 = 1
  · rw [if_pos h1] at h
    exact absurd h (by norm_num)
  · rw [if_neg h1, if_neg h5] at h
    exact absurd h (by norm_num)

/-- At `p = 2` the symbol is `0` only if `D ≢ 1, 5 (mod 8)`. -/
private lemma emod_eight_of_kroneckerAtPrime_two_eq_zero [Fact (Nat.Prime 2)]
    (h : kroneckerAtPrime D 2 = 0) : D % 8 ≠ 1 ∧ D % 8 ≠ 5 := by
  rw [kroneckerAtPrime, if_pos rfl] at h
  refine ⟨fun h1 => ?_, fun h5 => ?_⟩
  · rw [if_pos h1] at h
    exact absurd h (by norm_num)
  · have h1 : ¬ D % 8 = 1 := by omega
    rw [if_neg h1, if_pos h5] at h
    exact absurd h (by norm_num)

/-- **Step 1 (a).** If `(D/p) = 1`, then `p ∤ D` and `g` has a root modulo `p`. -/
theorem not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one [Fact p.Prime]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : kroneckerAtPrime D p = 1) :
    ¬ (p : ℤ) ∣ D ∧ ∃ a : ℤ, (p : ℤ) ∣ normEval D a := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · -- `p = 2`: the symbol is `1` exactly when `D ≡ 1 (mod 8)`
    subst hp2
    have h8 : D % 8 = 1 := emod_eight_of_kroneckerAtPrime_two_eq_one h
    obtain ⟨j, rfl⟩ : ∃ j, D = 8 * j + 1 := ⟨D / 8, by omega⟩
    -- `D` is odd, and `g(0) = (D² − D)/4 = 2j(8j + 1)` is even
    have hq : ((8 * j + 1) ^ 2 - (8 * j + 1)) / 4 = 2 * (j * (8 * j + 1)) := by
      rw [show (8 * j + 1) ^ 2 - (8 * j + 1) = 4 * (2 * (j * (8 * j + 1))) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    refine ⟨by push_cast; omega, 0, ?_⟩
    rw [normEval, hq]
    exact ⟨j * (8 * j + 1), by push_cast; ring⟩
  · -- `p` odd: the symbol is the Legendre symbol
    rw [kroneckerAtPrime, if_neg hp2] at h
    have hD0 : (D : ZMod p) ≠ 0 := fun h0 => by
      rw [(legendreSym.eq_zero_iff p D).mpr h0] at h
      exact zero_ne_one h
    refine ⟨fun hdvd => hD0 ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hdvd), ?_⟩
    -- `D ≡ Y² (mod p)` for an integer `Y`
    obtain ⟨y, hy⟩ := (legendreSym.eq_one_iff p hD0).mp h
    obtain ⟨Y, rfl⟩ : ∃ Y : ℤ, (Y : ZMod p) = y := ⟨ZMod.cast y, ZMod.intCast_zmod_cast y⟩
    have hYD : (p : ℤ) ∣ Y ^ 2 - D :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub D (Y ^ 2) p).mp (by push_cast; rw [hy]; ring)
    -- `a := (Y + D)·(p + 1)/2`, so that `2a − D = Y + p·(Y + D)`
    obtain ⟨k, hk⟩ := hp.eq_two_or_odd'.resolve_left hp2
    refine ⟨(Y + D) * (k + 1), dvd_of_dvd_four_mul hp hp2 ?_⟩
    have h2a : 2 * ((Y + D) * (k + 1)) - D = Y + p * (Y + D) := by
      rw [hk]
      push_cast
      ring
    -- (I1): `4·g(a) = (Y + p(Y + D))² − D ≡ Y² − D ≡ 0 (mod p)`
    rw [four_mul_normEval hD, h2a]
    obtain ⟨c, hc⟩ := hYD
    exact ⟨c + 2 * Y * (Y + D) + p * (Y + D) ^ 2, by linear_combination hc⟩

/-- **Step 1 (b).** If `(D/p) = −1`, then `g` has no root modulo `p`. -/
theorem not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one [Fact p.Prime]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : kroneckerAtPrime D p = -1) (a : ℤ) :
    ¬ (p : ℤ) ∣ normEval D a := by
  by_cases hp2 : p = 2
  · -- `p = 2`: the symbol is `−1` exactly when `D ≡ 5 (mod 8)`
    subst hp2
    have h8 : D % 8 = 5 := emod_eight_of_kroneckerAtPrime_two_eq_neg_one h
    obtain ⟨j, rfl⟩ : ∃ j, D = 8 * j + 5 := ⟨D / 8, by omega⟩
    -- the constant term `(D² − D)/4 = (8j + 5)(2j + 1)` is odd
    have hq : ((8 * j + 5) ^ 2 - (8 * j + 5)) / 4 = (8 * j + 5) * (2 * j + 1) := by
      rw [show (8 * j + 5) ^ 2 - (8 * j + 5) = 4 * ((8 * j + 5) * (2 * j + 1)) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    rw [normEval, hq]
    push_cast
    -- `a² − D·a = a(a − D)` is even, so `g(a)` is odd; split on the parity of `a`
    obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' a
    · rw [show (2 * b) ^ 2 - (8 * j + 5) * (2 * b) + (8 * j + 5) * (2 * j + 1) =
        2 * (2 * b ^ 2 - (8 * j + 5) * b + 8 * j ^ 2 + 9 * j + 2) + 1 by ring]
      omega
    · rw [show (2 * b + 1) ^ 2 - (8 * j + 5) * (2 * b + 1) + (8 * j + 5) * (2 * j + 1) =
        2 * (2 * b ^ 2 - 3 * b - 8 * j * b + 5 * j + 8 * j ^ 2) + 1 by ring]
      omega
  · -- `p` odd: a root would make `D ≡ (2a − D)²` a square modulo `p`, by (I1)
    rw [kroneckerAtPrime, if_neg hp2] at h
    intro hdvd
    refine (legendreSym.eq_neg_one_iff p).mp h ⟨((2 * a - D : ℤ) : ZMod p), ?_⟩
    have h1 : (p : ℤ) ∣ (2 * a - D) ^ 2 - D := by
      rw [← four_mul_normEval hD]
      exact Dvd.dvd.mul_left hdvd 4
    rw [(ZMod.intCast_eq_intCast_iff_dvd_sub D ((2 * a - D) ^ 2) p).mpr h1]
    push_cast
    ring

/-- **Step 1 (c).** If `(D/p) = 0`, then `p ∣ D`. -/
theorem dvd_of_kroneckerAtPrime_eq_zero [Fact p.Prime]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : kroneckerAtPrime D p = 0) : (p : ℤ) ∣ D := by
  by_cases hp2 : p = 2
  · -- `p = 2`: `D ≢ 1, 5 (mod 8)` and `D ≡ 0, 1 (mod 4)` force `D ≡ 0 (mod 4)`
    subst hp2
    obtain ⟨h1, h5⟩ := emod_eight_of_kroneckerAtPrime_two_eq_zero h
    push_cast
    omega
  · -- `p` odd: the Legendre symbol vanishes exactly when `p ∣ D`
    rw [kroneckerAtPrime, if_neg hp2] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp ((legendreSym.eq_zero_iff p D).mp h)

/-! ### Step 2: the unramified case — simple roots, the Hensel step, two roots -/

/-- **Step 2 (a), roots are simple.** If `p ∤ D` and `p ∣ g(a)`, then
`p ∤ 2a − D = g'(a)`: otherwise `p` would divide `(2a − D)² − 4·g(a) = D`. -/
theorem not_dvd_two_mul_sub_of_dvd_normEval (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) {a : ℤ} (ha : (p : ℤ) ∣ normEval D a) : ¬ (p : ℤ) ∣ 2 * a - D := by
  intro h
  have h1 : (p : ℤ) ∣ (2 * a - D) ^ 2 - 4 * normEval D a :=
    dvd_sub (dvd_pow h two_ne_zero) (Dvd.dvd.mul_left ha 4)
  rw [four_mul_normEval hD, sub_sub_cancel] at h1
  exact hpD h1

/-- **Step 2 (b), one Hensel step.** Let `p` be a prime with `p ∤ D` and let
`i ≥ 1`.  If `p^i ∣ g(a)`, then `p^(i+1) ∣ g(b)` for some integer `b` (namely
`b = a + t·p^i` for a suitable `t`). -/
theorem exists_dvd_normEval_pow_succ (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) {i : ℕ} (hi : 1 ≤ i) {a : ℤ} (ha : (p : ℤ) ^ i ∣ normEval D a) :
    ∃ b : ℤ, (p : ℤ) ^ (i + 1) ∣ normEval D b := by
  -- (a): `p ∤ 2a − D`, hence the Bézout relation `s·p + r·(2a − D) = 1`
  have hpa : (p : ℤ) ∣ normEval D a := (dvd_pow_self (p : ℤ) (by omega)).trans ha
  obtain ⟨s, r, hsr⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    (not_dvd_two_mul_sub_of_dvd_normEval hD hpD hpa)
  -- `g(a) = p^i·u`; take `t := −u·r` and `b := a + t·p^i`
  obtain ⟨u, hu⟩ := ha
  obtain ⟨e, rfl⟩ : ∃ e, i = e + 1 := ⟨i - 1, by omega⟩
  refine ⟨a + -(u * r) * (p : ℤ) ^ (e + 1), u * s + (u * r) ^ 2 * (p : ℤ) ^ e, ?_⟩
  -- (I3): `g(b) = p^i·u·(1 − r(2a − D)) + t²·p^(2i) = p^(i+1)·u·s + p^(2i)·t²`
  rw [normEval_add, hu]
  linear_combination (-(u * (p : ℤ) ^ (e + 1))) * hsr

/-- **Step 2 (c), roots at every level.** Let `p` be a prime with `p ∤ D`.  If
`g` has a root modulo `p`, then it has a root modulo `p^i` for every `i`. -/
theorem exists_dvd_normEval_pow (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) (h1 : ∃ a : ℤ, (p : ℤ) ∣ normEval D a) (i : ℕ) :
    ∃ a : ℤ, (p : ℤ) ^ i ∣ normEval D a := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using h1
    · obtain ⟨a, ha⟩ := ih
      exact exists_dvd_normEval_pow_succ hp hD hpD hi ha

/-- **Step 2 (d), the roots modulo `p^i` are `a` and `D − a`.** Let `p` be a
prime with `p ∤ D`, `i ≥ 1` and `p^i ∣ g(a)`.  Then an integer `x` is a root of
`g` modulo `p^i` if and only if `x ≡ a` or `x ≡ D − a (mod p^i)`. -/
theorem dvd_normEval_pow_iff (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) {i : ℕ} (hi : 1 ≤ i) {a : ℤ} (ha : (p : ℤ) ^ i ∣ normEval D a)
    (x : ℤ) :
    (p : ℤ) ^ i ∣ normEval D x ↔ (p : ℤ) ^ i ∣ x - a ∨ (p : ℤ) ^ i ∣ x - (D - a) := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : (p : ℤ) ∣ normEval D a := (dvd_pow_self (p : ℤ) (by omega)).trans ha
  have hunit := not_dvd_two_mul_sub_of_dvd_normEval hD hpD hpa
  -- (I2): `p^i ∣ g(x) ↔ p^i ∣ (x − a)(x − (D − a))`
  rw [normEval_eq_mul_add D a x, dvd_add_left ha]
  constructor
  · intro h
    -- the two factors differ by `D − 2a`, so `p` does not divide both
    by_cases hxa : (p : ℤ) ∣ x - a
    · have hxb : ¬ (p : ℤ) ∣ x - (D - a) := fun hb => hunit (by
        have h2 := dvd_sub hb hxa
        rwa [show x - (D - a) - (x - a) = 2 * a - D by ring] at h2)
      exact Or.inl ((hp'.coprime_iff_not_dvd.mpr hxb).pow_left.dvd_of_dvd_mul_right h)
    · exact Or.inr ((hp'.coprime_iff_not_dvd.mpr hxa).pow_left.dvd_of_dvd_mul_left h)
  · rintro (h | h)
    · exact Dvd.dvd.mul_right h _
    · exact Dvd.dvd.mul_left h _

/-- **Step 2 (e), first half.** Let `p` be a prime with `p ∤ D` such that `g`
has a root modulo `p`.  Then `g` has exactly two roots modulo `p^i` for every
`i ≥ 1`. -/
theorem rootCountMod_prime_pow_eq_two (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) (h1 : ∃ a : ℤ, (p : ℤ) ∣ normEval D a) {i : ℕ} (hi : 1 ≤ i) :
    rootCountMod D (p ^ i) = 2 := by
  -- (c): a root `a` modulo `p^i`
  obtain ⟨a, ha⟩ := exists_dvd_normEval_pow hp hD hpD h1 i
  have hpa : (p : ℤ) ∣ normEval D a := (dvd_pow_self (p : ℤ) (by omega)).trans ha
  refine rootCountMod_eq_two (a := a) (b := D - a) ?_ fun x => ?_
  · -- `a ≢ D − a`, because `p ∤ 2a − D` by (a)
    intro h
    rw [Nat.cast_pow, show a - (D - a) = 2 * a - D by ring] at h
    exact not_dvd_two_mul_sub_of_dvd_normEval hD hpD hpa
      ((dvd_pow_self (p : ℤ) (by omega)).trans h)
  · -- (d)
    rw [Nat.cast_pow]
    exact dvd_normEval_pow_iff hp hD hpD hi ha x

/-- **Step 2 (e), second half.** If `g` has no root modulo `p`, then it has no
root modulo `p^i` for `i ≥ 1`. -/
theorem rootCountMod_prime_pow_eq_zero (h0 : ∀ a : ℤ, ¬ (p : ℤ) ∣ normEval D a) {i : ℕ}
    (hi : 1 ≤ i) : rootCountMod D (p ^ i) = 0 :=
  rootCountMod_eq_zero fun a ha => h0 a (by
    rw [Nat.cast_pow] at ha
    exact (dvd_pow_self (p : ℤ) (by omega)).trans ha)

/-! ### Step 3: the ramified case -/

/-- **Step 3 (a).** If the prime `p` divides `D`, then `g` has a root modulo
`p`. -/
theorem exists_dvd_normEval_of_dvd (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : (p : ℤ) ∣ D) : ∃ a : ℤ, (p : ℤ) ∣ normEval D a := by
  by_cases hp2 : p = 2
  · -- `p = 2`: `D = 4k` and `g(k) = k(k − 1)` is even
    subst hp2
    have h4 : D % 4 = 0 := by
      push_cast at hpD
      omega
    obtain ⟨k, rfl⟩ : ∃ k, D = 4 * k := ⟨D / 4, by omega⟩
    have hq : ((4 * k) ^ 2 - 4 * k) / 4 = 4 * k ^ 2 - k := by
      rw [show (4 * k) ^ 2 - 4 * k = 4 * (4 * k ^ 2 - k) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    obtain ⟨c, hc⟩ := (Int.even_mul_pred_self k).two_dvd
    refine ⟨k, c, ?_⟩
    rw [normEval, hq]
    push_cast
    linear_combination hc
  · -- `p` odd: `4·g(0) = D(D − 1)` is divisible by `p`
    refine ⟨0, dvd_of_dvd_four_mul hp hp2 ?_⟩
    rw [four_mul_normEval hD]
    obtain ⟨c, rfl⟩ := hpD
    exact ⟨c * (p * c - 1), by ring⟩

/-- **Step 3 (b), first half.** If the prime `p` divides `D` and `g(a)`, then
`p ∣ 2a − D`, because `(2a − D)² = 4·g(a) + D`. -/
theorem dvd_two_mul_sub_of_dvd_normEval (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : (p : ℤ) ∣ D) {a : ℤ} (ha : (p : ℤ) ∣ normEval D a) : (p : ℤ) ∣ 2 * a - D := by
  refine (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2) ?_
  rw [show (2 * a - D) ^ 2 = 4 * normEval D a + D by rw [four_mul_normEval hD]; ring]
  exact dvd_add (Dvd.dvd.mul_left ha 4) hpD

/-- **Step 3 (b), the root modulo `p` is unique.** If the prime `p` divides `D`
and `a`, `x` are roots of `g` modulo `p`, then `x ≡ a (mod p)`. -/
theorem dvd_sub_of_dvd_normEval (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : (p : ℤ) ∣ D) {a x : ℤ} (ha : (p : ℤ) ∣ normEval D a)
    (hx : (p : ℤ) ∣ normEval D x) : (p : ℤ) ∣ x - a := by
  have h2a := dvd_two_mul_sub_of_dvd_normEval hp hD hpD ha
  -- (I2): `p ∣ (x − a)(x − (D − a))`, and `x − (D − a) = (x − a) + (2a − D)`
  rw [normEval_eq_mul_add D a x, dvd_add_left ha] at hx
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hx with h | h
  · exact h
  · have h2 := dvd_sub h h2a
    rwa [show x - (D - a) - (2 * a - D) = x - a by ring] at h2

/-- **Step 3 (b), the count.** If the prime `p` divides `D`, then `g` has
exactly one root modulo `p`. -/
theorem rootCountMod_prime_eq_one (hp : p.Prime) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (hpD : (p : ℤ) ∣ D) : rootCountMod D p = 1 := by
  obtain ⟨a, ha⟩ := exists_dvd_normEval_of_dvd hp hD hpD
  exact rootCountMod_eq_one ha fun x hx => dvd_sub_of_dvd_normEval hp hD hpD ha hx

/-- **Step 3 (c), no root modulo `p²`.** If `D` is a fundamental discriminant
and the prime `p` divides `D`, then `p² ∤ g(a)` for every integer `a`. -/
theorem not_sq_dvd_normEval (hp : p.Prime) (hD : IsFundamentalDiscriminant D)
    (hpD : (p : ℤ) ∣ D) (a : ℤ) : ¬ (p : ℤ) ^ 2 ∣ normEval D a := by
  intro h
  by_cases hp2 : p = 2
  · -- `p = 2`: `D = 4k` with `k ≡ 2, 3 (mod 4)`, and `g(a) ≡ −k` or `1 − k (mod 4)`
    subst hp2
    push_cast at hpD h
    rcases hD with ⟨h1, -⟩ | ⟨h0, -, hk⟩
    · omega
    · obtain ⟨k, rfl⟩ : ∃ k, D = 4 * k := ⟨D / 4, by omega⟩
      rw [Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)] at hk
      have hq : ((4 * k) ^ 2 - 4 * k) / 4 = 4 * k ^ 2 - k := by
        rw [show (4 * k) ^ 2 - 4 * k = 4 * (4 * k ^ 2 - k) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      rw [normEval, hq] at h
      obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' a
      · rw [show (2 * b) ^ 2 - 4 * k * (2 * b) + (4 * k ^ 2 - k) =
          4 * (b ^ 2 - 2 * k * b + k ^ 2) - k by ring] at h
        omega
      · rw [show (2 * b + 1) ^ 2 - 4 * k * (2 * b + 1) + (4 * k ^ 2 - k) =
          4 * (b ^ 2 + b - 2 * k * b - k + k ^ 2) + 1 - k by ring] at h
        omega
  · -- `p` odd: `p ∣ 2a − D`, so `p² ∣ (2a − D)² − 4·g(a) = D`
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hD4 : D % 4 = 0 ∨ D % 4 = 1 := emod_four_of_isFundamentalDiscriminant hD
    have hpa : (p : ℤ) ∣ normEval D a := (dvd_pow_self (p : ℤ) two_ne_zero).trans h
    have h2a := dvd_two_mul_sub_of_dvd_normEval hp hD4 hpD hpa
    have hsq : (p : ℤ) ^ 2 ∣ D := by
      rw [show D = (2 * a - D) ^ 2 - 4 * normEval D a by rw [four_mul_normEval hD4]; ring]
      exact dvd_sub (pow_dvd_pow_of_dvd h2a 2) (Dvd.dvd.mul_left h 4)
    -- but a fundamental discriminant is not divisible by the square of an odd prime
    rcases hD with ⟨-, hsf⟩ | ⟨h0, hsf, -⟩
    · exact hp'.not_unit (hsf _ (by rwa [← sq]))
    · have h4 : ¬ (p : ℤ) ∣ 4 := fun h4 =>
        hp'.not_unit (isUnit_of_dvd_one (dvd_of_dvd_four_mul hp hp2 (by simpa using h4)))
      rw [show D = 4 * (D / 4) by omega] at hsq
      exact hp'.not_unit (hsf _ (by
        rw [← sq]
        exact (hp'.coprime_iff_not_dvd.mpr h4).pow_left.dvd_of_dvd_mul_left hsq))

/-- **Step 3 (c), the count.** If `D` is a fundamental discriminant and the
prime `p` divides `D`, then `g` has no root modulo `p^i` for `i ≥ 2`. -/
theorem rootCountMod_prime_pow_eq_zero_of_dvd (hp : p.Prime)
    (hD : IsFundamentalDiscriminant D) (hpD : (p : ℤ) ∣ D) {i : ℕ} (hi : 2 ≤ i) :
    rootCountMod D (p ^ i) = 0 :=
  rootCountMod_eq_zero fun a ha => not_sq_dvd_normEval hp hD hpD a (by
    rw [Nat.cast_pow] at ha
    exact (pow_dvd_pow (p : ℤ) hi).trans ha)

/-! ### Step 4: the root counts of `g_D` in terms of the symbol -/

/-- **Split primes.** If `(D/p) = 1`, then `g` has exactly two roots modulo
`p^i` for every `i ≥ 1`.  (Only `D ≡ 0, 1 (mod 4)` is needed.) -/
theorem rootCountMod_prime_pow_of_kroneckerAtPrime_eq_one [Fact p.Prime]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : kroneckerAtPrime D p = 1) {i : ℕ} (hi : 1 ≤ i) :
    rootCountMod D (p ^ i) = 2 := by
  obtain ⟨hpD, h1⟩ := not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one hD h
  exact rootCountMod_prime_pow_eq_two Fact.out hD hpD h1 hi

/-- **Inert primes.** If `(D/p) = −1`, then `g` has no root modulo `p^i` for
`i ≥ 1`.  (Only `D ≡ 0, 1 (mod 4)` is needed.) -/
theorem rootCountMod_prime_pow_of_kroneckerAtPrime_eq_neg_one [Fact p.Prime]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : kroneckerAtPrime D p = -1) {i : ℕ} (hi : 1 ≤ i) :
    rootCountMod D (p ^ i) = 0 :=
  rootCountMod_prime_pow_eq_zero (not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one hD h) hi

/-- **Ramified primes, level one.** If `(D/p) = 0`, then `g` has exactly one
root modulo `p`.  (Only `D ≡ 0, 1 (mod 4)` is needed.) -/
theorem rootCountMod_prime_of_kroneckerAtPrime_eq_zero [Fact p.Prime]
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : kroneckerAtPrime D p = 0) : rootCountMod D p = 1 :=
  rootCountMod_prime_eq_one Fact.out hD (dvd_of_kroneckerAtPrime_eq_zero hD h)

/-- **Ramified primes, higher levels.** If `D` is a fundamental discriminant
and `(D/p) = 0`, then `g` has no root modulo `p^i` for `i ≥ 2`. -/
theorem rootCountMod_prime_pow_of_kroneckerAtPrime_eq_zero [Fact p.Prime]
    (hD : IsFundamentalDiscriminant D) (h : kroneckerAtPrime D p = 0) {i : ℕ} (hi : 2 ≤ i) :
    rootCountMod D (p ^ i) = 0 :=
  rootCountMod_prime_pow_eq_zero_of_dvd Fact.out hD
    (dvd_of_kroneckerAtPrime_eq_zero (emod_four_of_isFundamentalDiscriminant hD) h) hi

end QuadraticOrder
