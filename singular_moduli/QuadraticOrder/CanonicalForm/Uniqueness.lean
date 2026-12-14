import QuadraticOrder.CanonicalForm.Membership
import Mathlib.Data.Int.ModEq

/-!
# Uniqueness of the normal-form parameters (Lemma 3.2.4, part (v))

**Thesis.** §3.2, Lemma 3.2.4: for a fixed exponent `k`, the residue class of
`A` modulo `p^{2k−m}` is determined by the ideal `(p^k, p^{m−k}(τ − A))`.  The
thesis proves this for `p ∣ f` and does not separate different `k` (ERRATA
E6.4b); here both directions are proved for every prime `p` and every `d`,
including the separation of different `k` (route R1 of `WORKPLAN.md`).

**Human-readable companion.** `proofs/lem-3-2-4.md`, "Part (v): uniqueness".

**This file states/proves:**

* `canonicalAdmissible_congr` — admissibility depends only on the class of
  `A` modulo `p^{2k−m}`
* `canonicalIdeal_eq_of_modEq` — (⇐): congruent parameters give the same ideal
  (no primality needed)
* `canonicalIdeal_eq_iff_of_prime` — for `p` prime and admissible `(k, A)`,
  `(k', B)`: the canonical ideals agree iff `k = k'` and
  `A ≡ B (mod p^{2k−m})`; the frozen `canonicalIdeal_inj` is the (⇒) direction
  at `k = k'`

**Proof strategy.** Both directions are read off the membership criterion
(Lemma M, `add_smul_tau_mem_canonicalIdeal_iff`), as in the companion.
(⇐): for `p^{m−k} ∣ y` the two conditions `p^k ∣ x + A·y`, `p^k ∣ x + B·y`
differ by `(B − A)·y`, divisible by `p^{2k−m}·p^{m−k} = p^k`.
(⇒): Lemma C applied to both presentations gives `k' ≤ k` and `k ≤ k'`; then
Lemma M applied to the generator `p^{m−k}(τ − B) = −B·p^{m−k} + p^{m−k}·τ`
gives `p^k ∣ p^{m−k}(A − B)`, and cancelling `p^{m−k}` (fact (P1)) gives the
congruence.

**Divergence from thesis.** The thesis compares generators in the quotient
ring `(ℤ/p^k)[x]/(ḡ)`; the conclusion is the same.  The (⇐) direction and the
equality `k = k'` are not stated in the thesis; they are needed for the
bijection (`CanonicalForm/Count.lean`) and by Lemma 3.2.8.

**Status.** WP-C (C4) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d : ℤ} {p k k' m : ℕ} {A B : ℤ}

/-- Admissibility depends only on the residue class of `A` modulo `p^{2k−m}`:
`g(B) − g(A) = (B − A)(B + A − d)`. -/
theorem canonicalAdmissible_congr (h : A ≡ B [ZMOD (p : ℤ) ^ (2 * k - m)]) :
    CanonicalAdmissible d p k m A ↔ CanonicalAdmissible d p k m B := by
  unfold CanonicalAdmissible
  -- `p^{2k−m} ∣ g(A) − g(B)`, as `g(A) − g(B) = (B − A)·(d − A − B)`.
  refine dvd_iff_dvd_of_dvd_sub ?_
  have hBA : (p : ℤ) ^ (2 * k - m) ∣ B - A := Int.modEq_iff_dvd.mp h
  have hg : A ^ 2 - d * A + (d ^ 2 - d) / 4 - (B ^ 2 - d * B + (d ^ 2 - d) / 4) =
      (B - A) * (d - A - B) := by ring
  rw [hg]
  exact Dvd.dvd.mul_right hBA _

/-- **Uniqueness, direction (⇐)** (`proofs/lem-3-2-4.md`, Part (v)): if
`A ≡ B (mod p^{2k−m})` then the canonical ideals `(p^k, p^{m−k}(τ − A))` and
`(p^k, p^{m−k}(τ − B))` coincide.  No primality of `p` is needed. -/
theorem canonicalIdeal_eq_of_modEq (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A) (h : A ≡ B [ZMOD (p : ℤ) ^ (2 * k - m)]) :
    canonicalIdeal d p k m A = canonicalIdeal d p k m B := by
  have hB : CanonicalAdmissible d p k m B := (canonicalAdmissible_congr h).mp hA
  -- Compare the two ideals through the membership criterion (M).
  ext z
  obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau z
  rw [add_smul_tau_mem_canonicalIdeal_iff h1 h2 hA,
    add_smul_tau_mem_canonicalIdeal_iff h1 h2 hB]
  refine and_congr_right fun hy => ?_
  -- For `p^{m−k} ∣ y`: `(x + A·y) − (x + B·y) = (A − B)·y` is divisible by
  -- `p^{2k−m}·p^{m−k} = p^k`.
  refine dvd_iff_dvd_of_dvd_sub ?_
  have hAB : (p : ℤ) ^ (2 * k - m) ∣ A - B := dvd_sub_comm.mp (Int.modEq_iff_dvd.mp h)
  have hpow : (p : ℤ) ^ k = (p : ℤ) ^ (2 * k - m) * (p : ℤ) ^ (m - k) :=
    pow_eq_pow_mul_pow_of_add_eq _ (by omega)
  have hsub : x + A * y - (x + B * y) = (A - B) * y := by ring
  rw [hsub, hpow]
  exact mul_dvd_mul hAB hy

/-- **Uniqueness of the normal-form parameters** (Lemma 3.2.4 (v)), for every
prime `p`: two canonical ideals with admissible parameters `(k, A)` and
`(k', B)` (same `m`) coincide if and only if `k = k'` and
`A ≡ B (mod p^{2k−m})`.  The frozen `canonicalIdeal_inj` is the direction (⇒)
at `k = k'`, for a prime dividing the conductor. -/
theorem canonicalIdeal_eq_iff_of_prime (hp : p.Prime) (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (h1' : m ≤ 2 * k') (h2' : k' ≤ m) (hA : CanonicalAdmissible d p k m A)
    (hB : CanonicalAdmissible d p k' m B) :
    canonicalIdeal d p k m A = canonicalIdeal d p k' m B ↔
      k = k' ∧ A ≡ B [ZMOD (p : ℤ) ^ (2 * k - m)] := by
  constructor
  · intro h
    -- Lemma C on both presentations: `p^k` lies in the second ideal, so
    -- `k' ≤ k`; `p^{k'}` lies in the first, so `k ≤ k'`.
    have hk'k : k' ≤ k := by
      rw [← natCast_pow_mem_canonicalIdeal_iff_of_prime (d := d) hp h1' h2' hB, ← h,
        natCast_pow_mem_canonicalIdeal_iff_of_prime hp h1 h2 hA]
    have hkk' : k ≤ k' := by
      rw [← natCast_pow_mem_canonicalIdeal_iff_of_prime (d := d) hp h1 h2 hA, h,
        natCast_pow_mem_canonicalIdeal_iff_of_prime hp h1' h2' hB]
    obtain rfl : k = k' := le_antisymm hkk' hk'k
    refine ⟨rfl, ?_⟩
    -- The generator `p^{m−k}(τ − B) = −B·p^{m−k} + p^{m−k}·τ` of the second
    -- ideal lies in the first.
    have hgen : ((-(B * (p : ℤ) ^ (m - k)) : ℤ) : QuadraticOrder d) +
        ((p : ℤ) ^ (m - k)) • tau ∈ canonicalIdeal d p k m A := by
      have hrw : ((-(B * (p : ℤ) ^ (m - k)) : ℤ) : QuadraticOrder d) +
          ((p : ℤ) ^ (m - k)) • tau =
            (p : QuadraticOrder d) ^ (m - k) * (tau - (B : QuadraticOrder d)) := by
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [h, hrw]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    -- Lemma M for the first ideal: `p^k ∣ −B·p^{m−k} + A·p^{m−k}`.
    obtain ⟨-, hdiv⟩ := (add_smul_tau_mem_canonicalIdeal_iff h1 h2 hA _ _).mp hgen
    -- Cancel `p^{m−k}` (P1): `p^{2k−m} ∣ A − B`.
    have hp0 : (p : ℤ) ^ (m - k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hpow : (p : ℤ) ^ k = (p : ℤ) ^ (m - k) * (p : ℤ) ^ (2 * k - m) :=
      pow_eq_pow_mul_pow_of_add_eq _ (by omega)
    have hfac : -(B * (p : ℤ) ^ (m - k)) + A * (p : ℤ) ^ (m - k) =
        (p : ℤ) ^ (m - k) * (A - B) := by ring
    rw [hfac, hpow, mul_dvd_mul_iff_left hp0] at hdiv
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdiv)
  · rintro ⟨rfl, h⟩
    exact canonicalIdeal_eq_of_modEq h1 h2 hA h

end QuadraticOrder
