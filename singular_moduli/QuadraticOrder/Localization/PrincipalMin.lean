import QuadraticOrder.Localization.Basic
import QuadraticOrder.CanonicalForm
import QuadraticOrder.CanonicalForm.Membership
import QuadraticOrder.CanonicalForm.Invertible
import QuadraticOrder.Domain
import QuadraticOrder.RootCounting.ConductorValuation
import QuadraticOrder.Defs.Counting

/-!
# Contraction of a principal local ideal (Lemma 3.2.7)

**Thesis.** Lemma 3.2.7, restated at the level of ideals of `O_d` (the form the
thesis's proof of Corollary 3.1.3 uses; the Lean proof of Corollary 3.1.3* does not
consume it — route R3 of `WORKPLAN.md`): the contraction to `O_d` of the local
principal ideal `(p^r(τ − a))·(O_d)_P` is the canonical ideal
`(p^{r+ν}, p^r(τ − a))` where `ν = v_p(N(τ − a)) = v_p(g(a))` — equivalently,
`p^{r+ν}` is the minimal `p`-power in the local ideal.

Standing hypotheses explicit per ERRATA E6.2 (unique prime over `p`; false for
split `p`).  The thesis's shift variable `s` is renamed `a` to avoid the
collision with Lemma 3.2.6's modulus exponent (ERRATA E6.7).

**Human-readable companion.** `proofs/lem-3-2-7.md`.

**This file proves:**

* `normEval_ne_zero` — `g(a) ≠ 0` for an imaginary quadratic discriminant
* `canonicalAdmissible_add_padicValInt` — the parameters `k = r + ν`,
  `m = 2r + ν`, `A = a` are admissible
* `comap_map_eq_self_of_natCast_pow_mem` — Step 1: an ideal of `O_d` containing
  a power of `p` is the contraction of its extension to `(O_d)_P`
* `map_canonicalIdeal_eq_map_span_tau_sub` — Step 2: the canonical ideal and
  its generator `p^r(τ − a)` have the same extension
* `comap_map_span_tau_sub_eq_canonicalIdeal` (frozen) — Lemma 3.2.7, the
  contraction identity
* `algebraMap_natCast_pow_mem_map_span_tau_sub_iff` — Step 4, the thesis's own
  statement: `p^j` lies in the local ideal iff `j ≥ r + ν`

**Proof strategy.** The steps of the companion.  Step 1: if `x` maps into the
extension of `I`, then `β·x ∈ I` for some `β ∉ P`; the integer `t = β·β̄` is
prime to `p` (`exists_mul_conj_eq_intCast_of_notMem`, Lemma N of Lemma 3.2.2),
`t·x ∈ I`, and `1 = u·t + v·p^k` gives `x ∈ I`.  Step 2: `g(a) = p^ν·u` with
`p ∤ u`, so `p^{r+ν}·u = p^r(τ − a)(τ̄ − a)` and `u` is a unit of `(O_d)_P`.
Step 3 combines them; Step 4 reads the powers of `p` off the canonical ideal
(`natCast_pow_mem_canonicalIdeal_iff_of_prime`).

**Divergence from thesis.** The thesis argues with a rank-one determinant in
the basis `(1, √d/2)` of `ℤ_(p)[τ]`; the proof here uses neither coordinates in
the local ring nor the fraction field.  `WORKPLAN.md` (D2) sketches Step 1
through "`I` is `P`-primary" (`isPrimary_of_idealIndex_prime_pow`); the direct
argument also covers `I = ⊤` (`r = ν = 0`), which is not primary.

**Status.** WP-D (D2) proved.  The frozen statement is unchanged.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-! ### The parameters of the canonical ideal -/

/-- `g(a) = N(τ − a)` is nonzero for an imaginary quadratic discriminant `d`
(it is positive: `4·g(a) = (2a − d)² − d`).  This is what makes
`padicValInt p (normEval d a)` the exact `p`-adic valuation of `g(a)`. -/
theorem normEval_ne_zero (hd : IsDiscriminant d) (a : ℤ) : normEval d a ≠ 0 := by
  intro h
  -- `g(a) = N(−a + 1·τ)`, and the norm form is positive definite.
  have hN : normForm d (-a) 1 = normEval d a := by
    simp only [normForm, normEval]
    ring
  exact one_ne_zero ((normForm_eq_zero_iff hd.1 hd.2).mp (hN.trans h)).2

/-- The parameters of Lemma 3.2.7 are admissible: with `ν = v_p(g(a))`,
`k = r + ν` and `m = 2r + ν`, the exponent `2k − m` is `ν`, and `p^ν ∣ g(a)`. -/
theorem canonicalAdmissible_add_padicValInt (hp : p.Prime) (r : ℕ) (a : ℤ) :
    CanonicalAdmissible d p (r + padicValInt p (normEval d a))
      (2 * r + padicValInt p (normEval d a)) a := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold CanonicalAdmissible
  rw [show 2 * (r + padicValInt p (normEval d a)) - (2 * r + padicValInt p (normEval d a)) =
    padicValInt p (normEval d a) by omega]
  exact padicValInt_dvd (normEval d a)

/-! ### Step 1: ideals containing a power of `p` are contracted -/

/-- **Step 1 of Lemma 3.2.7.**  For `p ∣ f` and `P` the prime of `O_d`
containing `p`: an ideal `I` of `O_d` that contains a power of `p` is the
contraction of its extension to the localization `(O_d)_P`. -/
theorem comap_map_eq_self_of_natCast_pow_mem [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime] (hP : (p : QuadraticOrder d) ∈ P)
    {I : Ideal (QuadraticOrder d)} {k : ℕ} (hk : (p : QuadraticOrder d) ^ k ∈ I) :
    Ideal.comap (algebraMap (QuadraticOrder d) (Localization.AtPrime P))
      (Ideal.map (algebraMap (QuadraticOrder d) (Localization.AtPrime P)) I) = I := by
  have hp : p.Prime := ConductorPrimeSetup.p_prime (d := d) (D := D) (f := f)
  refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
  -- An element of the extension is a fraction with numerator in `I`: `β·x ∈ I`
  -- for some `β ∉ P`.
  rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hx
  obtain ⟨s, hs, hsx⟩ := hx
  -- Replace `β` by the integer `t = β·β̄`, prime to `p` (Lemma N of Lemma 3.2.2).
  obtain ⟨t, ht, hst⟩ := exists_mul_conj_eq_intCast_of_notMem (D := D) (f := f) P hP hs
  have htx : (t : QuadraticOrder d) * x ∈ I := by
    rw [← hst, mul_comm s, mul_assoc]
    exact I.mul_mem_left _ hsx
  -- `t` and `p^k` are coprime: `u·t + v·p^k = 1`, so `x = u·(t·x) + v·(p^k·x) ∈ I`.
  obtain ⟨u, v, huv⟩ : IsCoprime t ((p : ℤ) ^ k) :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ht).symm).pow_right
  have hx : x = (u : QuadraticOrder d) * ((t : QuadraticOrder d) * x) +
      (v : QuadraticOrder d) * ((p : QuadraticOrder d) ^ k * x) := by
    have h1 := congrArg (Int.cast : ℤ → QuadraticOrder d) huv
    push_cast at h1
    linear_combination (-x) * h1
  rw [hx]
  exact I.add_mem (I.mul_mem_left _ htx) (I.mul_mem_left _ (I.mul_mem_right _ hk))

/-! ### Step 2: the extension of the canonical ideal -/

/-- **Step 2 of Lemma 3.2.7.**  With `ν = v_p(g(a))`, the canonical ideal
`(p^{r+ν}, p^r(τ − a))` and its generator `p^r(τ − a)` generate the same ideal
of `(O_d)_P`: `p^{r+ν}·u = p^r(τ − a)(τ̄ − a)` with `u = g(a)/p^ν` a unit of
the local ring. -/
theorem map_canonicalIdeal_eq_map_span_tau_sub [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime]
    (hP : (p : QuadraticOrder d) ∈ P) (r : ℕ) (a : ℤ) :
    Ideal.map (algebraMap (QuadraticOrder d) (Localization.AtPrime P))
        (canonicalIdeal d p (r + padicValInt p (normEval d a))
          (2 * r + padicValInt p (normEval d a)) a) =
      Ideal.map (algebraMap (QuadraticOrder d) (Localization.AtPrime P))
        (Ideal.span {(p : QuadraticOrder d) ^ r * (tau - (a : QuadraticOrder d))}) := by
  haveI : Fact p.Prime := ⟨ConductorPrimeSetup.p_prime (d := d) (D := D) (f := f)⟩
  have hd : IsDiscriminant d :=
    ⟨ConductorPrimeSetup.d_neg (D := D) (f := f) (p := p), ConductorPrimeSetup.emod_four d D f p⟩
  set ν := padicValInt p (normEval d a) with hν
  -- The second generator of the canonical ideal is `p^{m−k}(τ − a)` with `m − k = r`.
  have hmk : 2 * r + ν - (r + ν) = r := by omega
  -- `g(a) = p^ν·u` with `p ∤ u`, because `ν` is the exact valuation of `g(a) ≠ 0`.
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := p) (normEval d a)
  rw [← hν] at hu
  have hpu : ¬ (p : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (p : ℤ) ^ (ν + 1) ∣ normEval d a := ⟨c, by rw [hu]; ring⟩
    rcases (padicValInt_dvd_iff (ν + 1) (normEval d a)).mp hdvd with h0 | hle
    · exact normEval_ne_zero hd a h0
    · omega
  -- `u ∉ P` (Step 1 of Lemma 3.2.2), so `u` is a unit of the local ring.
  have hunit : IsUnit (algebraMap (QuadraticOrder d) (Localization.AtPrime P)
      (u : QuadraticOrder d)) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr fun h =>
      hpu ((intCast_mem_iff_dvd_of_natCast_mem (D := D) (f := f) P hP u).mp h)
  -- Identity (2) of the companion: `p^{r+ν}·u = p^r(τ − a)·(τ̄ − a)`.
  have hkey : (p : QuadraticOrder d) ^ (r + ν) * (u : QuadraticOrder d) =
      (p : QuadraticOrder d) ^ r * (tau - (a : QuadraticOrder d)) *
        (tauConj - (a : QuadraticOrder d)) := by
    rw [mul_assoc, tau_sub_mul_tauConj_sub, hu]
    push_cast
    ring
  apply le_antisymm
  · -- Both generators of the canonical ideal lie in the principal local ideal.
    rw [canonicalIdeal, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro x (rfl | rfl)
    · -- `p^{r+ν}`: divide identity (2) by the unit `u`.
      rw [SetLike.mem_coe, Ideal.mem_comap, ← Ideal.mul_unit_mem_iff_mem _ hunit, ← map_mul, hkey]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · rw [hmk]
      exact Ideal.le_comap_map (Ideal.mem_span_singleton_self _)
  · -- Conversely `p^r(τ − a)` is a generator of the canonical ideal.
    refine Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have hgen : (p : QuadraticOrder d) ^ (2 * r + ν - (r + ν)) * (tau - (a : QuadraticOrder d)) ∈
        canonicalIdeal d p (r + ν) (2 * r + ν) a :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rwa [hmk] at hgen

/-! ### Lemma 3.2.7 -/

/-- **Lemma 3.2.7** (contraction form).  For `p ∣ f`, `P` the unique prime
over `p`, `r ≥ 0`, `a ∈ ℤ`, and `ν := v_p(g(a))` (`g(a) = normEval d a`):
the contraction of `(p^r(τ − a))·(O_d)_P` to `O_d` is the canonical ideal
with parameters `k = r + ν`, `m = 2r + ν` (so `m − k = r`). -/
theorem comap_map_span_tau_sub_eq_canonicalIdeal [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime]
    (hP : (p : QuadraticOrder d) ∈ P) (r : ℕ) (a : ℤ) :
    Ideal.comap (algebraMap (QuadraticOrder d) (Localization.AtPrime P))
      (Ideal.map (algebraMap (QuadraticOrder d) (Localization.AtPrime P))
        (Ideal.span {(p : QuadraticOrder d) ^ r * (tau - (a : QuadraticOrder d))})) =
      canonicalIdeal d p (r + padicValInt p (normEval d a))
        (2 * r + padicValInt p (normEval d a)) a := by
  -- Step 3: the local ideal is the extension of the canonical ideal (Step 2), and
  -- the canonical ideal contains `p^{r+ν}`, hence is contracted (Step 1).
  rw [← map_canonicalIdeal_eq_map_span_tau_sub (D := D) (f := f) P hP r a]
  exact comap_map_eq_self_of_natCast_pow_mem (D := D) (f := f) P hP
    (Ideal.subset_span (Set.mem_insert _ _))

/-- **Lemma 3.2.7, the thesis's statement** (Step 4 of the companion).  For
`p ∣ f` and `P` the unique prime over `p`: the power `p^j` lies in the local
principal ideal `(p^r(τ − a))·(O_d)_P` exactly when `j ≥ r + v_p(g(a))`.  So
the smallest power of `p` in that ideal is `p^{r + v_p(N(τ − a))}`. -/
theorem algebraMap_natCast_pow_mem_map_span_tau_sub_iff [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime]
    (hP : (p : QuadraticOrder d) ∈ P) (r : ℕ) (a : ℤ) (j : ℕ) :
    algebraMap (QuadraticOrder d) (Localization.AtPrime P) ((p : QuadraticOrder d) ^ j) ∈
        Ideal.map (algebraMap (QuadraticOrder d) (Localization.AtPrime P))
          (Ideal.span {(p : QuadraticOrder d) ^ r * (tau - (a : QuadraticOrder d))}) ↔
      r + padicValInt p (normEval d a) ≤ j := by
  have hp : p.Prime := ConductorPrimeSetup.p_prime (d := d) (D := D) (f := f)
  -- Membership in the local ideal is membership in its contraction, the canonical
  -- ideal, whose integers are the multiples of `p^{r+ν}` (Lemma 3.2.4 (iii)).
  rw [← Ideal.mem_comap, comap_map_span_tau_sub_eq_canonicalIdeal (D := D) (f := f) P hP r a]
  exact natCast_pow_mem_canonicalIdeal_iff_of_prime hp (by omega) (by omega)
    (canonicalAdmissible_add_padicValInt hp r a) j

end QuadraticOrder
