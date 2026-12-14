import QuadraticOrder.Prime.QuotientIso
import Mathlib.FieldTheory.Separable

/-!
# Prime classification, part 4: the ramified case

**Thesis.** §3.2, Proposition 3.2.1 — the *ramified* branch: a rational prime
`p` ramifies in `O_d` exactly when `p ∣ d`. Algebraically, `(p)` fails to be a
radical ideal: `O/(p)` acquires a nonzero nilpotent (the dual-numbers picture).

**This file proves:**

* `tau_sq_mem_span_p_of_p_dvd_d` — `τ² ∈ (p)` when `p ∣ d`
* `tau_not_mem_span_p`           — `τ ∉ (p)` (always; `τ` is a basis element)
* `span_p_not_isRadical_of_p_dvd_d` — together: `(p)` is not radical
* `prime_ramified_iff`           — `(p)` not radical ↔ `p ∣ d`

The reverse direction of `prime_ramified_iff` (`p ∤ d ⇒ (p)` radical) uses
separability of `polyMod d p` via an explicit Bézout identity, transported
across `quadraticOrderModP_equiv_polyModQuot`.

**Divergence from thesis.** "Ramified" is phrased here as `¬ (p).IsRadical`,
with `τ` as an explicit order-2 nilpotent witness. The reverse direction reduces
to `Separable (polyMod d p)` and transports `IsReduced` across
`quadraticOrderModP_equiv_polyModQuot` in place of the thesis's hand
computation.
-/

open Polynomial

namespace QuadraticOrder

variable {d : ℤ} {p : ℕ}

/-- **Ramification witness**: when `p ∣ d` (with `p ≠ 2`, `d ≡ 0 ∨ 1 (mod 4)`),
`τ²` lies in `(p) ⊆ QuadraticOrder d`. -/
theorem tau_sq_mem_span_p_of_p_dvd_d
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) (hpd : (p : ℤ) ∣ d) :
    (tau (d := d)) ^ 2 ∈ Ideal.span {(p : QuadraticOrder d)} := by
  have hp_dvd_q : (p : ℤ) ∣ (d ^ 2 - d) / 4 := by
    have h0 := congr_arg (Polynomial.coeff · 0) (polyMod_eq_X_sq_of_p_dvd_d hp2 hd hpd)
    simp only [polyMod_coeff_zero, Polynomial.coeff_X_pow] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  rw [show (tau (d := d)) ^ 2 = d • tau - ((d ^ 2 - d) / 4 : ℤ) • (1 : QuadraticOrder d) from
    by linear_combination tau_minimal_poly (d := d)]
  obtain ⟨k, hk⟩ := hpd
  obtain ⟨m, hm⟩ := hp_dvd_q
  refine Ideal.sub_mem _ ?_ ?_
  · rw [show (d : ℤ) • (tau (d := d)) = (p : QuadraticOrder d) * (k • tau) from by
      rw [hk, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [show ((d ^ 2 - d) / 4 : ℤ) • (1 : QuadraticOrder d) =
        (p : QuadraticOrder d) * (m • (1 : QuadraticOrder d)) from by
      rw [hm, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- `τ` is not in the ideal `(p)` of `QuadraticOrder d` for any prime `p`. -/
theorem tau_not_mem_span_p [Fact p.Prime] :
    tau (d := d) ∉ Ideal.span {(p : QuadraticOrder d)} := by
  intro hmem
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp hmem
  have hsmul : (p : ℕ) • α = tau (d := d) := by rw [nsmul_eq_mul, ← mul_comm α, hα]
  have hlhs : ((basis (d := d)).basis.repr ((p : ℕ) • α)) ⟨1, by simp⟩ = 1 := by
    rw [hsmul]; exact basis_repr_tau_one
  rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hlhs
  exact (Nat.prime_iff_prime_int.mp Fact.out).not_dvd_one ⟨_, hlhs.symm⟩

/-- When `p ∣ d` (with `p ≠ 2`, `d ≡ 0 ∨ 1 (mod 4)`), `(p)` is not radical. -/
theorem span_p_not_isRadical_of_p_dvd_d
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) (hpd : (p : ℤ) ∣ d) :
    ¬ (Ideal.span {(p : QuadraticOrder d)}).IsRadical := by
  intro hrad
  exact tau_not_mem_span_p (d := d) (p := p)
    (hrad ⟨2, tau_sq_mem_span_p_of_p_dvd_d hp2 hd hpd⟩)

/-- **Ramified iff at the ideal level**: `(p)` fails to be radical in
`QuadraticOrder d` iff `p ∣ d`. -/
theorem prime_ramified_iff [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d % 4 = 0 ∨ d % 4 = 1) :
    ¬ (Ideal.span {(p : QuadraticOrder d)}).IsRadical ↔ (p : ℤ) ∣ d := by
  refine ⟨?_, span_p_not_isRadical_of_p_dvd_d hp2 hd⟩
  contrapose!
  intro hpd
  have hd0 : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h4q : (4 : (ZMod p)[X]) * C (((d ^ 2 - d) / 4 : ℤ) : ZMod p) =
      C (d : ZMod p) ^ 2 - C (d : ZMod p) := by
    have h := congrArg (Int.cast (R := ZMod p)) (Int.mul_ediv_cancel' (dvd_four_of_valid_disc hd))
    push_cast at h
    simpa only [map_mul, map_ofNat, map_sub, map_pow] using congrArg C h
  have hinv : C (d : ZMod p) * C (d : ZMod p)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hd0, map_one]
  have hder : derivative (polyMod d p) = 2 * X - C (d : ZMod p) := by
    rw [polyMod_eq]; simp [derivative_sub, derivative_add]; ring
  have hsep : (polyMod d p).Separable := by
    refine ⟨-4 * C (d : ZMod p)⁻¹, C (d : ZMod p)⁻¹ * (2 * X - C (d : ZMod p)), ?_⟩
    rw [hder, polyMod_eq]
    linear_combination -C (d : ZMod p)⁻¹ * h4q + hinv
  haveI : IsReduced ((ZMod p)[X] ⧸ Ideal.span {polyMod d p}) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp
      (isRadical_iff_span_singleton.mp hsep.squarefree.isRadical)
  haveI : IsReduced (QuadraticOrder d ⧸ Ideal.span {(p : QuadraticOrder d)}) :=
    isReduced_of_injective (quadraticOrderModP_equiv_polyModQuot d p).toRingHom
      (quadraticOrderModP_equiv_polyModQuot d p).injective
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr inferInstance

end QuadraticOrder
