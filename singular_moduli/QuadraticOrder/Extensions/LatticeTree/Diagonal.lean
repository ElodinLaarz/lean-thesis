import QuadraticOrder.Extensions.LatticeTree.LocalStep
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Diagonalizing a matrix of split discriminant over `ℤ_p`

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The algebra behind the count of the common vertices of two lines of the lattice tree: a
matrix whose primitive form has a discriminant that is fundamental at `p` of type `L`
(`p` split) is diagonal in a suitable basis of `ℤ_p²`, by Hensel's lemma; and the
determinant of the commutator of two matrices, one of them diagonal, is the product of
three coefficients of their forms.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, section "Two lines":
(7.7) and (7.8).

**This file defines** (in the namespace `QuadraticOrder`):

* `dirVecX P t`, `dirVecY P t` — the coordinates of the vector `z_P(t)`: `(1, ξ̃ + t)` for
  a direction `P = ξ`, and `(t, 1)` for `P = ∞`

**and proves:**

* `det_conj_mul_conj_sub`, `det_mul_sub_mul_of_diagonal` — (7.8): the determinant of the
  commutator in another basis, and when the first matrix is diagonal
* `isUnit_iff_not_dvd`, `pow_dvd_iff_le_valuation`, `valuation_eq_zero_of_not_dvd` —
  units and valuations in `ℤ_p`
* `IsFundamentalAt.not_dvd_of_line` — a fundamental discriminant of type `L` is a unit
* `form_dirVec`, `exists_dirVal_add_eq_zero`, `isUnit_det_dirVec` — the form at the
  vector `z_P(t)`; Hensel's lemma at a simple root; the matrix of two such vectors at
  distinct directions is unimodular
* `HasForm.exists_conj_diagonal` — (7.7): the diagonalization

**Proof strategy.** As in the companion.  Hensel's lemma is Mathlib's `hensels_lemma`,
applied to the polynomial `val_P + der_P T + thd_P T²` at `T = 0`.  That the form of
`adj(κ) N κ` is `p^c (0, β, 0)` with `β` a unit is not computed: its outer coefficients
are the values of the form at the two columns of `κ`, which vanish, and the content of
`adj(κ) N κ` is that of `N` because `κ` is unimodular (`isScalarMod_conj_iff`).

**Divergence from thesis.** Not in the thesis.  The two identities for the commutator
are stated over any commutative ring.

**Status.** WP-N (N6b) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex

/-! ### (7.8): the commutator -/

section Commutator

variable {R : Type*} [CommRing R]

/-- **(7.8) of `proofs/thm-tree-dictionary.md`, first half.**  With
`M_i = adj(g) τ_i g`, the commutator `M₁ M₂ - M₂ M₁` is
`det g · adj(g) (τ₁ τ₂ - τ₂ τ₁) g`, because `g adj(g) = det g`; so its determinant is
`(det g)⁴ det (τ₁ τ₂ - τ₂ τ₁)`. -/
theorem det_conj_mul_conj_sub (g τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) :
    ((g.adjugate * τ₁ * g) * (g.adjugate * τ₂ * g) -
        (g.adjugate * τ₂ * g) * (g.adjugate * τ₁ * g)).det =
      g.det ^ 4 * (τ₁ * τ₂ - τ₂ * τ₁).det := by
  -- `(adj(g) a g) (adj(g) b g) = det g · adj(g) (a b) g`
  have key : ∀ a b : Matrix (Fin 2) (Fin 2) R,
      (g.adjugate * a * g) * (g.adjugate * b * g) = g.det • (g.adjugate * (a * b) * g) := by
    intro a b
    calc (g.adjugate * a * g) * (g.adjugate * b * g)
        = g.adjugate * a * (g * g.adjugate) * b * g := by simp only [Matrix.mul_assoc]
      _ = g.det • (g.adjugate * (a * b) * g) := by
        rw [mul_adjugate]
        simp [Matrix.mul_assoc]
  rw [key, key, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, det_smul, det_mul, det_mul,
    det_adjugate]
  simp only [Fintype.card_fin]
  ring

/-- **(7.8) of `proofs/thm-tree-dictionary.md`, second half.**  If `M₁` is diagonal, with
diagonal entries `a` and `d`, the commutator `M₁ M₂ - M₂ M₁` has diagonal `0` and the
entries `(a - d) (M₂)₀₁`, `(d - a) (M₂)₁₀` off the diagonal; so its determinant is
`(d - a)² (M₂)₀₁ (M₂)₁₀`. -/
theorem det_mul_sub_mul_of_diagonal {M₁ M₂ : Matrix (Fin 2) (Fin 2) R} (h10 : M₁ 1 0 = 0)
    (h01 : M₁ 0 1 = 0) :
    (M₁ * M₂ - M₂ * M₁).det = (M₁ 1 1 - M₁ 0 0) ^ 2 * M₂ 0 1 * M₂ 1 0 := by
  simp only [det_fin_two, sub_apply, mul_apply, Fin.sum_univ_two, h10, h01]
  ring

end Commutator

variable {p : ℕ} [Fact p.Prime]

/-! ### Units and valuations in `ℤ_p` -/

/-- An element of `ℤ_p` is a unit exactly when `p` does not divide it. -/
theorem isUnit_iff_not_dvd (x : ℤ_[p]) : IsUnit x ↔ ¬ (p : ℤ_[p]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]

/-- For `x ≠ 0` in `ℤ_p`: `p^n ∣ x` if and only if `n ≤ v_p(x)`. -/
theorem pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

/-- A unit of `ℤ_p` has valuation `0`. -/
theorem valuation_eq_zero_of_not_dvd {x : ℤ_[p]} (hx : ¬ (p : ℤ_[p]) ∣ x) :
    x.valuation = 0 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ dvd_zero _)
  by_contra h
  exact hx (by simpa using (pow_dvd_iff_le_valuation hx0 1).mpr (by omega))

/-- A fundamental discriminant at `p` of type `L` is a unit: for odd `p` by definition,
and for `p = 2` because it is `≡ 1 (mod 8)`. -/
theorem IsFundamentalAt.not_dvd_of_line {D : ℤ_[p]} (hD : IsFundamentalAt p D .line) :
    ¬ (p : ℤ_[p]) ∣ D := by
  by_cases hp : p = 2
  · simp only [IsFundamentalAt, if_pos hp] at hD
    obtain ⟨m, hm⟩ := hD
    rw [natCast_eq_two hp]
    rintro ⟨d, hd⟩
    -- `D = 2 d` and `D = 1 + 8 m`: then `1 = 2 (d - 4 m)`
    exact not_two_dvd_one hp ⟨d - 4 * m, by linear_combination hd - hm⟩
  · simp only [IsFundamentalAt, if_neg hp] at hD
    exact hD.1

/-! ### (7.7): root vectors, by Hensel's lemma -/

variable {A B C : ℤ_[p]}

/-- The first coordinate of the vector `z_P(t)` of `proofs/thm-tree-dictionary.md`,
(7.7): `1` for a direction `P = ξ`, and `t` for `P = ∞`. -/
noncomputable def dirVecX : Option (ZMod p) → ℤ_[p] → ℤ_[p]
  | some _, _ => 1
  | none, t => t

/-- The second coordinate of the vector `z_P(t)` of `proofs/thm-tree-dictionary.md`,
(7.7): `ξ̃ + t` for a direction `P = ξ`, and `1` for `P = ∞`. -/
noncomputable def dirVecY : Option (ZMod p) → ℤ_[p] → ℤ_[p]
  | some ξ, t => ((ξ.val : ℕ) : ℤ_[p]) + t
  | none, _ => 1

/-- **(7.7), the Taylor expansion.**  The value of the form `A x² + B x y + C y²` at the
vector `z_P(t)` is `val_P + der_P t + thd_P t²`. -/
theorem form_dirVec (A B C : ℤ_[p]) (P : Option (ZMod p)) (t : ℤ_[p]) :
    A * dirVecX P t ^ 2 + B * dirVecX P t * dirVecY P t + C * dirVecY P t ^ 2 =
      dirVal A B C P + dirDer A B C P * t + dirThd A B C P * t ^ 2 := by
  rcases P with _ | ξ <;> simp only [dirVecX, dirVecY, dirVal, dirDer, dirThd] <;> ring

/-- **(7.7), Hensel's lemma.**  At a simple root `P` modulo `p` of the form `(A, B, C)`
(`p ∣ val_P` and `p ∤ der_P`) the polynomial `val_P + der_P T + thd_P T²` has a root
`t ∈ p ℤ_p`. -/
theorem exists_dirVal_add_eq_zero {P : Option (ZMod p)}
    (hP : (p : ℤ_[p]) ∣ dirVal A B C P) (hP' : ¬ (p : ℤ_[p]) ∣ dirDer A B C P) :
    ∃ t : ℤ_[p], (p : ℤ_[p]) ∣ t ∧
      dirVal A B C P + dirDer A B C P * t + dirThd A B C P * t ^ 2 = 0 := by
  generalize dirVal A B C P = a at hP ⊢
  generalize dirDer A B C P = b at hP' ⊢
  generalize dirThd A B C P = c
  -- the polynomial `F = a + b T + c T²`: `F(0) = a` and `F'(0) = b`
  let F : Polynomial ℤ_[p] :=
    Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have h0 : Polynomial.aeval (0 : ℤ_[p]) F = a := by simp [F]
  have h1 : Polynomial.aeval (0 : ℤ_[p]) (Polynomial.derivative F) = b := by simp [F]
  have hb : ‖b‖ = 1 := PadicInt.isUnit_iff.mp ((isUnit_iff_not_dvd b).mpr hP')
  -- the hypothesis of Hensel's lemma at `0`: `‖F(0)‖ < 1 = ‖F'(0)‖²`
  have hnorm : ‖Polynomial.aeval (0 : ℤ_[p]) F‖ <
      ‖Polynomial.aeval (0 : ℤ_[p]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [h0, h1, hb, one_pow, PadicInt.norm_lt_one_iff_dvd]
    exact hP
  obtain ⟨t, ht, ht', -, -⟩ := hensels_lemma hnorm
  refine ⟨t, ?_, ?_⟩
  · -- `‖t - 0‖ < ‖F'(0)‖ = 1`
    rw [sub_zero, h1, hb] at ht'
    exact (PadicInt.norm_lt_one_iff_dvd t).mp ht'
  · simpa [F] using ht

/-- **(7.7), the matrix of two root vectors.**  For two distinct directions `P₁ ≠ P₂` and
`t₁, t₂ ∈ p ℤ_p`, the matrix with columns `z_{P₁}(t₁)`, `z_{P₂}(t₂)` is unimodular: its
determinant is `ξ₂ - ξ₁`, `1` or `-1` modulo `p`. -/
theorem isUnit_det_dirVec {P₁ P₂ : Option (ZMod p)} (hne : P₁ ≠ P₂) {t₁ t₂ : ℤ_[p]}
    (h₁ : (p : ℤ_[p]) ∣ t₁) (h₂ : (p : ℤ_[p]) ∣ t₂) :
    IsUnit (!![dirVecX P₁ t₁, dirVecX P₂ t₂; dirVecY P₁ t₁, dirVecY P₂ t₂]).det := by
  rw [isUnit_iff_not_dvd, det_fin_two_of]
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  rcases P₁ with _ | ξ₁ <;> rcases P₂ with _ | ξ₂
  · exact absurd rfl hne
  · -- `∞` and `ξ₂`: the determinant is `t₁ (ξ̃₂ + t₂) - 1`
    simp only [dirVecX, dirVecY]
    rintro ⟨d, hd⟩
    exact PadicInt.prime_p.not_dvd_one
      ⟨s₁ * (((ξ₂.val : ℕ) : ℤ_[p]) + (p : ℤ_[p]) * s₂) - d,
        by linear_combination (-1 : ℤ_[p]) * hd⟩
  · -- `ξ₁` and `∞`: the determinant is `1 - t₂ (ξ̃₁ + t₁)`
    simp only [dirVecX, dirVecY]
    rintro ⟨d, hd⟩
    exact PadicInt.prime_p.not_dvd_one
      ⟨s₂ * (((ξ₁.val : ℕ) : ℤ_[p]) + (p : ℤ_[p]) * s₁) + d, by linear_combination hd⟩
  · -- `ξ₁` and `ξ₂`: the determinant is `(ξ̃₂ + t₂) - (ξ̃₁ + t₁)`, and `ξ₁ ≠ ξ₂`
    simp only [dirVecX, dirVecY]
    rintro ⟨d, hd⟩
    have h : (p : ℤ_[p]) ∣ ((ξ₂.val : ℕ) : ℤ_[p]) - ((ξ₁.val : ℕ) : ℤ_[p]) :=
      ⟨d - s₂ + s₁, by linear_combination hd⟩
    rw [← toZMod_eq_zero_iff_dvd, map_sub, toZMod_val, toZMod_val, sub_eq_zero] at h
    exact hne (by rw [h])

/-! ### (7.7): the diagonalization -/

variable {N : Matrix (Fin 2) (Fin 2) ℤ_[p]} {c : ℕ}

/-- **(7.7) of `proofs/thm-tree-dictionary.md`: diagonalization.**  Let `N` have the
primitive form `(A, B, C)` and content `c`, with `B² - 4 A C` fundamental at `p` of type
`L`.  Then there is a unimodular matrix `κ` such that the form of `adj(κ) N κ` is
`p^c (0, β, 0)` with `β` a unit: in the basis given by the columns of `κ`, the matrix `N`
is diagonal. -/
theorem HasForm.exists_conj_diagonal (h : HasForm N c A B C)
    (hD : IsFundamentalAt p (B ^ 2 - 4 * A * C) .line) :
    ∃ (κ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (β : ℤ_[p]), IsUnit κ.det ∧
      HasForm (κ.adjugate * N * κ) c 0 β 0 := by
  -- the two roots `P₁ ≠ P₂` of the form modulo `p`
  have hcard := ncard_setOf_dvd_dirVal h.primitive hD
  rw [LocusType.deg] at hcard
  obtain ⟨P₁, P₂, hne, hS⟩ := Set.ncard_eq_two.mp hcard
  have hP₁ : (p : ℤ_[p]) ∣ dirVal A B C P₁ := by
    have : P₁ ∈ {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P} := by
      rw [hS]
      exact Set.mem_insert _ _
    exact this
  have hP₂ : (p : ℤ_[p]) ∣ dirVal A B C P₂ := by
    have : P₂ ∈ {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P} := by
      rw [hS]
      exact Set.mem_insert_of_mem _ rfl
    exact this
  -- they are simple roots, by (3.3); lift them by Hensel's lemma
  have hΔ := hD.not_dvd_of_line
  obtain ⟨t₁, ht₁, hq₁⟩ :=
    exists_dirVal_add_eq_zero hP₁ (not_dvd_dirDer_of_not_dvd_disc hΔ hP₁)
  obtain ⟨t₂, ht₂, hq₂⟩ :=
    exists_dirVal_add_eq_zero hP₂ (not_dvd_dirDer_of_not_dvd_disc hΔ hP₂)
  rw [← form_dirVec] at hq₁ hq₂
  -- `κ` has the two root vectors as columns
  set κ : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    !![dirVecX P₁ t₁, dirVecX P₂ t₂; dirVecY P₁ t₁, dirVecY P₂ t₂] with hκ
  have hκu : IsUnit κ.det := isUnit_det_dirVec hne ht₁ ht₂
  -- by (2.1) the outer coefficients of the form of `adj(κ) N κ` are the values of the
  -- form of `N` at the columns of `κ`
  have e10 : (κ.adjugate * N * κ) 1 0 = 0 := by
    rw [conj_apply_one_zero, h.apply_one_zero, h.apply_diag, h.apply_zero_one]
    simp only [hκ, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination (p : ℤ_[p]) ^ c * hq₁
  have e01 : (κ.adjugate * N * κ) 0 1 = 0 := by
    rw [conj_apply_zero_one, h.apply_one_zero, h.apply_diag, h.apply_zero_one]
    simp only [hκ, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination (-(p : ℤ_[p]) ^ c) * hq₂
  -- the content of `adj(κ) N κ` is `c`, as for `N`: so the middle coefficient is
  -- `p^c β` with `p ∤ β`
  have hs : IsScalarMod (κ.adjugate * N * κ) c :=
    (isScalarMod_conj_iff hκu N c).mpr h.isScalarMod
  have hns : ¬ IsScalarMod (κ.adjugate * N * κ) (c + 1) := fun h' =>
    h.not_isScalarMod_succ ((isScalarMod_conj_iff hκu N _).mp h')
  obtain ⟨β, hβ⟩ := hs.2.1
  refine ⟨κ, β, hκu, ⟨by rw [e10, mul_zero], hβ, by rw [e01, mul_zero, neg_zero], ?_⟩⟩
  rintro ⟨-, hpβ, -⟩
  refine hns ⟨by rw [e10]; exact dvd_zero _, ?_, by rw [e01]; exact dvd_zero _⟩
  rw [hβ, pow_succ]
  exact mul_dvd_mul_left _ hpβ

end QuadraticOrder
