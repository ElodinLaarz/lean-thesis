import QuadraticOrder.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Layer 2a: Reduction of `poly d` mod `p` and prime classification
-/

open Polynomial

namespace QuadraticOrder

variable (d : ℤ) (p : ℕ)

/-- Reduction of `poly d` modulo `p` in `(ZMod p)[X]`. -/
noncomputable def polyMod : (ZMod p)[X] :=
  (poly d).map (Int.castRingHom (ZMod p))

lemma polyMod_eq :
    polyMod d p = X ^ 2 - C (d : ZMod p) * X + C (((d ^ 2 - d) / 4 : ℤ) : ZMod p) := by
  unfold polyMod poly
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X]

lemma polyMod_monic : (polyMod d p).Monic :=
  (poly_monic d).map _

variable {d p}

lemma polyMod_natDegree [Fact p.Prime] : (polyMod d p).natDegree = 2 := by
  rw [polyMod, (poly_monic d).natDegree_map]
  unfold poly
  compute_degree!

lemma polyMod_eval (x : ZMod p) :
    (polyMod d p).eval x = x ^ 2 - (d : ZMod p) * x + (((d ^ 2 - d) / 4 : ℤ) : ZMod p) := by
  rw [polyMod_eq]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]

private lemma two_ne_zero_zmod [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out (p := p.Prime)).two_le)

private lemma four_mul_q_zmod (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (4 : ZMod p) * (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = (d : ZMod p) ^ 2 - (d : ZMod p) := by
  have h := congrArg (Int.cast (R := ZMod p)) (four_mul_ediv_of_valid_disc hd)
  push_cast at h
  exact h

private lemma polyMod_eval_eq_zero_iff [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d % 4 = 0 ∨ d % 4 = 1) (x : ZMod p) :
    (polyMod d p).eval x = 0 ↔ (2 * x - (d : ZMod p)) ^ 2 = (d : ZMod p) := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero (two_ne_zero_zmod hp2) (two_ne_zero_zmod hp2)
  have heq : 4 * (polyMod d p).eval x = (2 * x - (d : ZMod p)) ^ 2 - (d : ZMod p) := by
    rw [polyMod_eval]
    linear_combination four_mul_q_zmod (p := p) hd
  rw [← mul_eq_zero_iff_left h4, heq, sub_eq_zero]

/-- For odd prime `p` and valid discriminant `d`, `polyMod d p` has a root iff `d` is a square. -/
theorem polyMod_exists_root_iff_isSquare_d
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (∃ x : ZMod p, (polyMod d p).eval x = 0) ↔ IsSquare (d : ZMod p) := by
  simp_rw [polyMod_eval_eq_zero_iff hp2 hd]
  refine ⟨fun ⟨x, hx⟩ => ⟨2 * x - d, by linear_combination -hx⟩, fun ⟨s, hs⟩ => ?_⟩
  refine ⟨(s + d) / 2, ?_⟩
  rw [mul_div_cancel₀ _ (two_ne_zero_zmod hp2)]
  linear_combination -hs

/-- `polyMod d p` has a root in `ZMod p` iff `(d/p) ≠ -1`. -/
theorem polyMod_exists_root_iff_legendreSym_ne_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (∃ x : ZMod p, (polyMod d p).eval x = 0) ↔ legendreSym p d ≠ -1 := by
  rw [polyMod_exists_root_iff_isSquare_d hp2 hd, Ne, legendreSym.eq_neg_one_iff, not_not]

/-- A monic quadratic in `(ZMod p)[X]` splits iff it has a root. -/
theorem polyMod_splits_iff_exists_root [Fact p.Prime] :
    (polyMod d p).Splits ↔ ∃ x : ZMod p, (polyMod d p).eval x = 0 := by
  refine ⟨fun hs => hs.exists_eval_eq_zero ?_,
    fun ⟨x, hx⟩ => Polynomial.Splits.of_natDegree_eq_two polyMod_natDegree hx⟩
  rw [Polynomial.degree_eq_natDegree (polyMod_monic d p).ne_zero, polyMod_natDegree]
  decide

/-- `polyMod d p` splits in `(ZMod p)[X]` iff `(d/p) ≠ -1`. -/
theorem polyMod_splits_iff_legendreSym_ne_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (polyMod d p).Splits ↔ legendreSym p d ≠ -1 := by
  rw [polyMod_splits_iff_exists_root, polyMod_exists_root_iff_legendreSym_ne_neg_one hp2 hd]

/-- Ramified polynomial reduction: `p ∣ d` implies `polyMod d p = X ^ 2`. -/
theorem polyMod_eq_X_sq_of_p_dvd_d
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) (hpd : (p : ℤ) ∣ d) :
    polyMod d p = X ^ 2 := by
  have hd0 : (d : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hpd
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero (two_ne_zero_zmod hp2) (two_ne_zero_zmod hp2)
  have hq0 : (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = 0 := by
    have h4q : (4 : ZMod p) * (((d ^ 2 - d) / 4 : ℤ) : ZMod p) = 0 := by
      rw [four_mul_q_zmod (p := p) hd, hd0]; ring
    exact (mul_eq_zero.mp h4q).resolve_left h4
  rw [polyMod_eq, hd0, hq0]
  simp

/-- Split polynomial reduction: `(d/p) = 1` gives two distinct roots in `ZMod p`. -/
theorem polyMod_exists_two_distinct_roots_of_legendreSym_eq_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (h_split : legendreSym p d = 1) :
    ∃ r s : ZMod p, r ≠ s ∧ (polyMod d p).eval r = 0 ∧ (polyMod d p).eval s = 0 := by
  have hd0 : (d : ZMod p) ≠ 0 := fun h => by
    rw [(legendreSym.eq_zero_iff p d).mpr h] at h_split; exact absurd h_split (by decide)
  obtain ⟨t, ht⟩ := (legendreSym.eq_one_iff p hd0).mp h_split
  have ht0 : t ≠ 0 := fun h => hd0 (by rw [ht, h, mul_zero])
  have h2 := two_ne_zero_zmod hp2
  refine ⟨((d : ZMod p) + t) / 2, ((d : ZMod p) - t) / 2, fun hrs => ht0 ?_, ?_, ?_⟩
  · have hmul : 2 * (((d : ZMod p) + t) / 2) = 2 * (((d : ZMod p) - t) / 2) := congrArg (2 * ·) hrs
    rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2] at hmul
    exact (mul_eq_zero.mp (show (2 : ZMod p) * t = 0 by linear_combination hmul)).resolve_left h2
  · rw [polyMod_eval_eq_zero_iff hp2 hd, mul_div_cancel₀ _ h2]
    linear_combination -ht
  · rw [polyMod_eval_eq_zero_iff hp2 hd, mul_div_cancel₀ _ h2]
    linear_combination -ht

/-- Structural bridge: `QuadraticOrder d / (p) ≃+* (ZMod p)[X] / (polyMod d p)`. -/
noncomputable def quadraticOrderModP_equiv_polyModQuot
    (d : ℤ) (p : ℕ) [Fact p.Prime] :
    (QuadraticOrder d ⧸ Ideal.span {(p : QuadraticOrder d)}) ≃+*
      ((ZMod p)[X] ⧸ Ideal.span {polyMod d p}) :=
  (Ideal.quotEquivOfEq (I := Ideal.span {(p : QuadraticOrder d)})
    (J := Ideal.map (AdjoinRoot.of (poly d)) (Ideal.span {(p : ℤ)}))
    (by rw [Ideal.map_span, Set.image_singleton]; simp)).trans <|
    (AdjoinRoot.quotEquivQuotMap (poly d) (Ideal.span {(p : ℤ)})).toRingEquiv.trans <|
      Ideal.quotientEquiv _ (Ideal.span {polyMod d p})
        (Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p)) <| by
          have h : (Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p))
              ((poly d).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))) = polyMod d p := by
            rw [Polynomial.mapEquiv_apply, Polynomial.map_map,
              Int.quotientSpanNatEquivZMod_comp_Quotient_mk]
            rfl
          rw [Ideal.map_span, Set.image_singleton]
          exact congrArg (fun q => Ideal.span {q}) h.symm

/-- `(p)` is maximal in `QuadraticOrder d` iff `polyMod d p` is irreducible over `ZMod p`. -/
theorem span_p_isMaximal_iff_irreducible_polyMod
    (d : ℤ) (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : QuadraticOrder d)}).IsMaximal ↔ Irreducible (polyMod d p) := by
  let e := quadraticOrderModP_equiv_polyModQuot d p
  have hmax : (Ideal.span {(p : QuadraticOrder d)}).IsMaximal ↔
      (Ideal.span {polyMod d p}).IsMaximal := by
    simp only [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact ⟨fun h => e.symm.toMulEquiv.isField h, fun h => e.toMulEquiv.isField h⟩
  rw [hmax]
  exact ⟨fun h =>
      ((Ideal.span_singleton_prime (polyMod_monic d p).ne_zero).mp h.isPrime).irreducible,
    PrincipalIdealRing.isMaximal_of_irreducible⟩

/-- `polyMod d p` is irreducible over `ZMod p` iff `(d/p) = -1`. -/
theorem polyMod_irreducible_iff_legendreSym_eq_neg_one
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    Irreducible (polyMod d p) ↔ legendreSym p d = -1 := by
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three (polyMod_monic d p)
    (by rw [polyMod_natDegree]) (by rw [polyMod_natDegree]; decide),
    Multiset.eq_zero_iff_forall_notMem]
  simp_rw [Polynomial.mem_roots (polyMod_monic d p).ne_zero, Polynomial.IsRoot.def, ← not_exists]
  rw [polyMod_exists_root_iff_legendreSym_ne_neg_one hp2 hd, not_not]

/-- Inert characterisation: `(p)` is maximal in `QuadraticOrder d` iff `(d/p) = -1`. -/
theorem prime_inert_iff
    [Fact p.Prime] (hp2 : p ≠ 2) (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (Ideal.span {(p : QuadraticOrder d)}).IsMaximal ↔ legendreSym p d = -1 := by
  rw [span_p_isMaximal_iff_irreducible_polyMod,
    polyMod_irreducible_iff_legendreSym_eq_neg_one hp2 hd]

/-- Ramified characterisation: `(p)` fails to be radical in `QuadraticOrder d` iff `p ∣ d`. -/
theorem prime_ramified_iff [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d % 4 = 0 ∨ d % 4 = 1) :
    ¬ (Ideal.span {(p : QuadraticOrder d)}).IsRadical ↔ (p : ℤ) ∣ d := by
  let e := quadraticOrderModP_equiv_polyModQuot d p
  have hrad : (Ideal.span {(p : QuadraticOrder d)}).IsRadical ↔
      (Ideal.span {polyMod d p}).IsRadical := by
    simp only [Ideal.isRadical_iff_quotient_reduced]
    exact ⟨fun h => by letI := h; exact isReduced_of_injective e.symm.toRingHom e.symm.injective,
      fun h => by letI := h; exact isReduced_of_injective e.toRingHom e.injective⟩
  rw [hrad, not_iff_comm]
  refine ⟨fun hpd => ?_, fun hrad' hpd => ?_⟩
  · have hd0 : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4q : (4 : (ZMod p)[X]) * C (((d ^ 2 - d) / 4 : ℤ) : ZMod p) =
        C (d : ZMod p) ^ 2 - C (d : ZMod p) := by
      simpa only [map_mul, map_ofNat, map_sub, map_pow] using
        congrArg C (four_mul_q_zmod (p := p) hd)
    have hinv : C (d : ZMod p) * C (d : ZMod p)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd0, map_one]
    have hder : derivative (polyMod d p) = 2 * X - C (d : ZMod p) := by
      rw [polyMod_eq]; simp [derivative_sub, derivative_add]; ring
    have hsep : (polyMod d p).Separable := by
      refine ⟨-4 * C (d : ZMod p)⁻¹, C (d : ZMod p)⁻¹ * (2 * X - C (d : ZMod p)), ?_⟩
      rw [hder, polyMod_eq]
      linear_combination -C (d : ZMod p)⁻¹ * h4q + hinv
    exact isRadical_iff_span_singleton.mp hsep.squarefree.isRadical
  · rw [polyMod_eq_X_sq_of_p_dvd_d hp2 hd hpd] at hrad'
    have hdvd : (X ^ 2 : (ZMod p)[X]) ∣ X :=
      Ideal.mem_span_singleton.mp (hrad' ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    simp at hdeg

end QuadraticOrder
