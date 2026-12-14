import Mathlib.RingTheory.AdjoinRoot

open scoped Polynomial

/-- The defining polynomial of `QuadraticOrder d`. -/
noncomputable def poly (d : ℤ) : ℤ[X] :=
  Polynomial.X ^ 2 - Polynomial.C d * Polynomial.X + Polynomial.C ((d ^ 2 - d) / 4)

/-- `QuadraticOrder d` is the quadratic `ℤ`-algebra `ℤ[X] / (X^2 - d·X + (d^2 - d)/4)`. -/
abbrev QuadraticOrder (d : ℤ) : Type :=
  AdjoinRoot (poly d)

namespace QuadraticOrder

/-- The defining polynomial is monic of degree 2. -/
lemma poly_monic (d : ℤ) : (poly d).Monic := by
  rw [show poly d = Polynomial.X ^ 2 - (Polynomial.C d * Polynomial.X -
      Polynomial.C ((d ^ 2 - d) / 4)) from by unfold poly; ring]
  refine Polynomial.monic_X_pow_sub ((Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_))
  · exact (Polynomial.degree_C_mul_X_le d).trans_lt (by norm_cast)
  · exact Polynomial.degree_C_le.trans_lt (by norm_cast)

/-- When `d ≡ 0` or `1 (mod 4)`, `4 * ((d^2 - d) / 4) = d^2 - d`. -/
lemma four_mul_ediv_of_valid_disc {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    4 * ((d ^ 2 - d) / 4) = d ^ 2 - d := by
  refine Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ?_)
  rcases hd with h | h <;> simp [Int.sub_emod, sq, Int.mul_emod, h]

variable {d : ℤ}

/-- The element `τ` corresponding to `(d + √d) / 2` in the order. -/
noncomputable def tau : QuadraticOrder d :=
  AdjoinRoot.root _

/-- `τ` is a root of the defining polynomial `poly d` in `QuadraticOrder d`. -/
@[simp] lemma poly_aeval_tau :
    Polynomial.aeval (tau (d := d)) (poly d) = 0 := by
  rw [tau, AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_self

/-- `τ` satisfies `τ² - d·τ + ((d² - d)/4)·1 = 0`. -/
lemma tau_minimal_poly :
    tau ^ 2 - d • tau + ((d ^ 2 - d) / 4 : ℤ) • (1 : QuadraticOrder d) = 0 := by
  simpa only [poly, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using poly_aeval_tau (d := d)

/-- `QuadraticOrder d` has a `ℤ`-module power basis `{1, τ}` of rank 2. -/
noncomputable def basis : PowerBasis ℤ (QuadraticOrder d) :=
  AdjoinRoot.powerBasis' (poly_monic d)

/-- `QuadraticOrder d` is a free `ℤ`-module of rank 2. -/
instance : Module.Free ℤ (QuadraticOrder d) :=
  (poly_monic d).free_adjoinRoot

/-- `QuadraticOrder d` is a finite `ℤ`-module. -/
instance : Module.Finite ℤ (QuadraticOrder d) :=
  (poly_monic d).finite_adjoinRoot

/-- The norm form on `QuadraticOrder d`: `N(a + b·τ) = a² + d·a·b + ((d² - d)/4)·b²`. -/
def normForm (d a b : ℤ) : ℤ :=
  a ^ 2 + d * a * b + ((d ^ 2 - d) / 4) * b ^ 2

/-- The norm form is multiplicative: `N(αβ) = N(α)·N(β)`. -/
theorem normForm_mul (a b c e : ℤ) :
    normForm d (a * c - ((d ^ 2 - d) / 4) * (b * e)) (a * e + b * c + d * b * e) =
    normForm d a b * normForm d c e := by
  simp only [normForm]
  ring

/-- The Galois conjugate of `τ`: `τ̄ = d·1 - τ`. -/
noncomputable def tauConj : QuadraticOrder d := d • (1 : QuadraticOrder d) - tau

/-- Vieta sum: `τ + τ̄ = d·1`. -/
lemma tau_add_tauConj : tau + tauConj = d • (1 : QuadraticOrder d) := by
  unfold tauConj; ring

/-- Vieta product: `τ·τ̄ = ((d² - d)/4)·1`. -/
lemma tau_mul_tauConj :
    tau * tauConj = ((d ^ 2 - d) / 4 : ℤ) • (1 : QuadraticOrder d) := by
  unfold tauConj
  linear_combination -tau_minimal_poly (d := d)

/-- The conjugate `τ̄` satisfies `τ̄² - d·τ̄ + ((d² - d)/4)·1 = 0`. -/
lemma tauConj_minimal_poly :
    tauConj ^ 2 - d • tauConj + ((d ^ 2 - d) / 4 : ℤ) • (1 : QuadraticOrder d) = 0 := by
  unfold tauConj
  linear_combination tau_minimal_poly (d := d)

/-- The Galois conjugate `τ̄` is also a root of `poly d`. -/
@[simp] lemma poly_aeval_tauConj :
    Polynomial.aeval (tauConj (d := d)) (poly d) = 0 := by
  simpa only [poly, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using tauConj_minimal_poly (d := d)

/-- Norm factorisation: `(a + b·τ)(a + b·τ̄) = N(a, b)·1`. -/
lemma normForm_eq_mul_conj (a b : ℤ) :
    (a • (1 : QuadraticOrder d) + b • tau) * (a • (1 : QuadraticOrder d) + b • tauConj) =
      (normForm d a b) • (1 : QuadraticOrder d) := by
  have h := tau_minimal_poly (d := d)
  simp only [normForm, tauConj, zsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linear_combination -(b : QuadraticOrder d) ^ 2 * h

/-- The difference of the two roots: `τ - τ̄ = 2·τ - d·1`. -/
lemma tau_sub_tauConj : tau - tauConj = 2 • tau - d • (1 : QuadraticOrder d) := by
  unfold tauConj; abel

/-- General discriminant identity: `(τ - τ̄)² = (d² - 4·⌊(d² - d)/4⌋)·1`. -/
lemma tau_sub_tauConj_sq :
    (tau - tauConj) ^ 2 = (d ^ 2 - 4 * ((d ^ 2 - d) / 4) : ℤ) • (1 : QuadraticOrder d) := by
  rw [tau_sub_tauConj]
  linear_combination (4 : QuadraticOrder d) * tau_minimal_poly (d := d)

/-- When `d ≡ 0` or `1 (mod 4)`, `(τ - τ̄)² = d·1`. -/
lemma tau_sub_tauConj_sq_of_valid_disc (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (tau - tauConj) ^ 2 = d • (1 : QuadraticOrder d) := by
  rw [tau_sub_tauConj_sq]
  congr 1
  linarith [four_mul_ediv_of_valid_disc hd]

end QuadraticOrder
