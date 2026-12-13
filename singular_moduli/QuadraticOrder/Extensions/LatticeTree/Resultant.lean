import QuadraticOrder.Extensions.LatticeTree.LocalStep

/-!
# The resultant of two binary forms, and the commutator of two matrices at a vertex

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Step 5 of the proof of the dictionary between optimal embeddings and distances: the
determinant of the commutator of two matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` is, up to sign, the
resultant of their forms; at a vertex `v` of the lattice tree this gives the identity
`v_p(det (τ₁ τ₂ - τ₂ τ₁)) = 2 (h₁(v) + h₂(v)) + ε(v)`, where `ε(v)` is the valuation of the
resultant of the two primitive forms at `v`, and `ε(v)` is read off from the common roots
modulo `p` of these forms.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Step 5: (5.1)–(5.6).

**This file defines** (in the namespace `QuadraticOrder`):

* `formRes A₁ B₁ C₁ A₂ B₂ C₂` — the resultant
  `(A₁ C₂ - A₂ C₁)² - (A₁ B₂ - A₂ B₁) (B₁ C₂ - B₂ C₁)` of the binary forms `(A₁, B₁, C₁)`
  and `(A₂, B₂, C₂)` over a commutative ring

**and proves:**

* `det_comm_eq_neg_formRes`, `conj_mul_conj`, `det_comm_conj`, `det_comm_swap` — (5.1):
  the determinant of a commutator is minus the resultant of the forms, and it is
  multiplied by `(det g)⁴` under `N ↦ adj(g) N g`
* `formRes_comm`, `formRes_mul` — symmetry, and (5.2)
* `formRes_swap`, `formRes_translate`, `formRes_dir` — (5.3): the resultant does not change
  when a direction is moved to the origin in both forms
* `formRes_eq_add`, `formRes_eq_sq_add`, `formRes_zero_left`, `dvd_formRes`,
  `dvd_formRes_sub_mul`, `dvd_formRes_sub_sq`, `sq_dvd_formRes` — (5.4)
* `dvd_formRes_of_dvd_dirVal`, `dvd_dirVal_of_dvd_formRes`, `sq_dvd_formRes_of_dvd_dir`,
  `not_dvd_eval_of_vertex`, `not_dvd_formRes_of_vertex` — (5.5): the resultant and the
  roots modulo `p`
* `det_comm_localMatrix`, `det_comm_mul_pow_level`, `formRes_ne_zero`,
  `valuation_det_comm_add`, `valuation_det_comm`, `pow_dvd_formRes_iff` — (5.6): the key
  identity at a vertex

Two facts about the valuation of `ℤ_p` (`p^n ∣ x ↔ n ≤ v_p(x)` for `x ≠ 0`, and
`v_p(-x) = v_p(x)`) are private to this file.

**Proof strategy.** As in the companion.  The identities are polynomial identities and
are proved by `ring` after unfolding `formRes`; the statements about roots are stated for
the coefficients `(dirVal, dirDer, dirThd)` of a form at a direction, to which
`formRes_dir` reduces them.  That a form of fundamental discriminant of type `V` takes
unit values at primitive vectors is proved in `ZMod p`.

**Divergence from thesis.** Not in the thesis.  The expression `formRes` is the resultant
of the two forms, but no theory of resultants is used.

**Status.** WP-N (N6b) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex

/-! ### The resultant of two binary forms over a commutative ring -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The **resultant** of the binary quadratic forms `A₁ x² + B₁ x y + C₁ y²` and
`A₂ x² + B₂ x y + C₂ y²` (`proofs/thm-tree-dictionary.md`, Step 5).  Over a field it
vanishes exactly when the two forms have a common zero on the projective line. -/
def formRes (A₁ B₁ C₁ A₂ B₂ C₂ : R) : R :=
  (A₁ * C₂ - A₂ * C₁) ^ 2 - (A₁ * B₂ - A₂ * B₁) * (B₁ * C₂ - B₂ * C₁)

variable (A₁ B₁ C₁ A₂ B₂ C₂ : R)

/-- The resultant is symmetric in the two forms. -/
theorem formRes_comm : formRes A₂ B₂ C₂ A₁ B₁ C₁ = formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  simp only [formRes]
  ring

/-- **(5.2) of `proofs/thm-tree-dictionary.md`.**  The resultant is homogeneous of degree
`2` in each form. -/
theorem formRes_mul (c₁ c₂ : R) :
    formRes (c₁ * A₁) (c₁ * B₁) (c₁ * C₁) (c₂ * A₂) (c₂ * B₂) (c₂ * C₂) =
      c₁ ^ 2 * c₂ ^ 2 * formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  simp only [formRes]
  ring

/-- **(5.3), the direction `∞`.**  The resultant does not change when the coefficients of
`x²` and `y²` are exchanged in both forms. -/
theorem formRes_swap : formRes C₁ B₁ A₁ C₂ B₂ A₂ = formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  simp only [formRes]
  ring

/-- **(5.3), a finite direction.**  The resultant does not change under the substitution
`(x, y) ↦ (x, ξ x + y)` in both forms. -/
theorem formRes_translate (ξ : R) :
    formRes (A₁ + B₁ * ξ + C₁ * ξ ^ 2) (B₁ + 2 * C₁ * ξ) C₁
      (A₂ + B₂ * ξ + C₂ * ξ ^ 2) (B₂ + 2 * C₂ * ξ) C₂ = formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  simp only [formRes]
  ring

/-- **(5.4), first identity.**  The resultant is `A₁ q₁(C₂, -B₂)` plus a multiple of
`A₂`. -/
theorem formRes_eq_add :
    formRes A₁ B₁ C₁ A₂ B₂ C₂ = A₁ * (A₁ * C₂ ^ 2 + B₁ * C₂ * (-B₂) + C₁ * (-B₂) ^ 2) +
      A₂ * (A₂ * C₁ ^ 2 - 2 * A₁ * C₁ * C₂ + B₁ ^ 2 * C₂ - B₁ * B₂ * C₁) := by
  simp only [formRes]
  ring

/-- **(5.4), second identity.**  The resultant is `(A₁ C₂)²` plus a combination of `A₂`
and `B₂`. -/
theorem formRes_eq_sq_add :
    formRes A₁ B₁ C₁ A₂ B₂ C₂ = (A₁ * C₂) ^ 2 +
      A₂ * (A₂ * C₁ ^ 2 - 2 * A₁ * C₁ * C₂ + B₁ ^ 2 * C₂ - B₁ * B₂ * C₁) +
      B₂ * (A₁ * (B₂ * C₁ - B₁ * C₂)) := by
  simp only [formRes]
  ring

/-- The resultant of the form `β x y` and the form `(A, B, C)` is `β² A C`. -/
theorem formRes_zero_left (β A B C : R) : formRes 0 β 0 A B C = β ^ 2 * A * C := by
  simp only [formRes]
  ring

variable {A₁ B₁ C₁ A₂ B₂ C₂} {d : R}

/-- **(5.4) (i).**  If `d` divides the coefficients of `x²` of both forms, it divides
their resultant. -/
theorem dvd_formRes (h₁ : d ∣ A₁) (h₂ : d ∣ A₂) : d ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  exact ⟨d * (x * C₂ - y * C₁) ^ 2 - (x * B₂ - y * B₁) * (B₁ * C₂ - B₂ * C₁),
    by simp only [formRes]; ring⟩

/-- **(5.4) (ii).**  If `d ∣ A₂`, the resultant is `≡ A₁ q₁(C₂, -B₂)` modulo `d`. -/
theorem dvd_formRes_sub_mul (h : d ∣ A₂) :
    d ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ -
      A₁ * (A₁ * C₂ ^ 2 + B₁ * C₂ * (-B₂) + C₁ * (-B₂) ^ 2) := by
  rw [formRes_eq_add, add_sub_cancel_left]
  exact h.mul_right _

/-- **(5.4) (iii).**  If `d ∣ A₂` and `d ∣ B₂`, the resultant is `≡ (A₁ C₂)²` modulo
`d`. -/
theorem dvd_formRes_sub_sq (hA : d ∣ A₂) (hB : d ∣ B₂) :
    d ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ - (A₁ * C₂) ^ 2 := by
  rw [formRes_eq_sq_add, add_assoc, add_sub_cancel_left]
  exact dvd_add (hA.mul_right _) (hB.mul_right _)

/-- **(5.4) (iv).**  If `d` divides the coefficients of `x²` and of `x y` of both forms,
then `d²` divides their resultant. -/
theorem sq_dvd_formRes (hA₁ : d ∣ A₁) (hB₁ : d ∣ B₁) (hA₂ : d ∣ A₂) (hB₂ : d ∣ B₂) :
    d ^ 2 ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  obtain ⟨a₁, rfl⟩ := hA₁
  obtain ⟨b₁, rfl⟩ := hB₁
  obtain ⟨a₂, rfl⟩ := hA₂
  obtain ⟨b₂, rfl⟩ := hB₂
  exact ⟨(a₁ * C₂ - a₂ * C₁) ^ 2 - (a₁ * b₂ - a₂ * b₁) * (d * b₁ * C₂ - d * b₂ * C₁),
    by simp only [formRes]; ring⟩

/-! ### (5.1): commutators -/

/-- **(5.1) of `proofs/thm-tree-dictionary.md`.**  The determinant of the commutator of
two `2 × 2` matrices is minus the resultant of their forms
`(N 1 0, N 1 1 - N 0 0, -N 0 1)`. -/
theorem det_comm_eq_neg_formRes (N₁ N₂ : Matrix (Fin 2) (Fin 2) R) :
    (N₁ * N₂ - N₂ * N₁).det =
      -formRes (N₁ 1 0) (N₁ 1 1 - N₁ 0 0) (-N₁ 0 1) (N₂ 1 0) (N₂ 1 1 - N₂ 0 0) (-N₂ 0 1) := by
  rw [det_fin_two]
  simp only [formRes, sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The determinant of the commutator does not depend on the order of the two
matrices. -/
theorem det_comm_swap (N₁ N₂ : Matrix (Fin 2) (Fin 2) R) :
    (N₂ * N₁ - N₁ * N₂).det = (N₁ * N₂ - N₂ * N₁).det := by
  rw [det_comm_eq_neg_formRes, det_comm_eq_neg_formRes, formRes_comm]

/-- **(5.1).**  `(adj(g) N₁ g) (adj(g) N₂ g) = det g · adj(g) N₁ N₂ g`. -/
theorem conj_mul_conj (g N₁ N₂ : Matrix (Fin 2) (Fin 2) R) :
    g.adjugate * N₁ * g * (g.adjugate * N₂ * g) = g.det • (g.adjugate * (N₁ * N₂) * g) := by
  calc g.adjugate * N₁ * g * (g.adjugate * N₂ * g)
      = g.adjugate * N₁ * (g * g.adjugate) * N₂ * g := by simp only [Matrix.mul_assoc]
    _ = g.det • (g.adjugate * (N₁ * N₂) * g) := by
      rw [mul_adjugate]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- **(5.1) of `proofs/thm-tree-dictionary.md`.**  Under `N ↦ adj(g) N g` the determinant
of the commutator of two matrices is multiplied by `(det g)⁴`. -/
theorem det_comm_conj (g N₁ N₂ : Matrix (Fin 2) (Fin 2) R) :
    (g.adjugate * N₁ * g * (g.adjugate * N₂ * g) -
      g.adjugate * N₂ * g * (g.adjugate * N₁ * g)).det =
      g.det ^ 4 * (N₁ * N₂ - N₂ * N₁).det := by
  rw [conj_mul_conj, conj_mul_conj, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, det_smul,
    det_mul, det_mul, det_adjugate, Fintype.card_fin]
  ring

end CommRing

variable {p : ℕ} [Fact p.Prime]

/-! ### Two facts about the valuation of `ℤ_p`

They are private: the first is also `pow_dvd_iff_le_valuation` of
`LatticeTree/Diagonal.lean`, which this file does not import. -/

/-- `p^n` divides a non-zero `x ∈ ℤ_p` if and only if `n ≤ v_p(x)`. -/
private theorem pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

/-- `v_p(-x) = v_p(x)`. -/
private theorem valuation_neg (x : ℤ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
    refine le_antisymm ?_ ?_
    · exact (pow_dvd_iff_le_valuation hx _).mp
        ((dvd_neg).mp ((pow_dvd_iff_le_valuation hx' _).mpr le_rfl))
    · exact (pow_dvd_iff_le_valuation hx' _).mp
        ((dvd_neg).mpr ((pow_dvd_iff_le_valuation hx _).mpr le_rfl))

/-! ### (5.3), (5.5): the resultant and the roots modulo `p` -/

section Roots

variable {A₁ B₁ C₁ A₂ B₂ C₂ : ℤ_[p]} {P : Option (ZMod p)}

/-- **(5.3) of `proofs/thm-tree-dictionary.md`.**  The resultant of two forms is the
resultant of their coefficients `(val, der, thd)` at any direction `P`. -/
theorem formRes_dir (A₁ B₁ C₁ A₂ B₂ C₂ : ℤ_[p]) (P : Option (ZMod p)) :
    formRes (dirVal A₁ B₁ C₁ P) (dirDer A₁ B₁ C₁ P) (dirThd A₁ B₁ C₁ P)
      (dirVal A₂ B₂ C₂ P) (dirDer A₂ B₂ C₂ P) (dirThd A₂ B₂ C₂ P) =
      formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  rcases P with _ | ξ
  · exact formRes_swap A₁ B₁ C₁ A₂ B₂ C₂
  · exact formRes_translate A₁ B₁ C₁ A₂ B₂ C₂ _

/-- **(5.5) (i) of `proofs/thm-tree-dictionary.md`.**  If two forms have a common root
modulo `p`, then `p` divides their resultant. -/
theorem dvd_formRes_of_dvd_dirVal (h₁ : (p : ℤ_[p]) ∣ dirVal A₁ B₁ C₁ P)
    (h₂ : (p : ℤ_[p]) ∣ dirVal A₂ B₂ C₂ P) : (p : ℤ_[p]) ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  rw [← formRes_dir A₁ B₁ C₁ A₂ B₂ C₂ P]
  exact dvd_formRes h₁ h₂

/-- **(5.5) (ii) of `proofs/thm-tree-dictionary.md`.**  If `P` is a double root modulo `p`
of the primitive form `(A₂, B₂, C₂)` and `p` divides the resultant of `(A₁, B₁, C₁)` and
`(A₂, B₂, C₂)`, then `P` is a root of `(A₁, B₁, C₁)`: the resultant is
`≡ (val₁ thd₂)²` and `thd₂` is a unit. -/
theorem dvd_dirVal_of_dvd_formRes
    (hprim : ¬ ((p : ℤ_[p]) ∣ A₂ ∧ (p : ℤ_[p]) ∣ B₂ ∧ (p : ℤ_[p]) ∣ C₂))
    (hv : (p : ℤ_[p]) ∣ dirVal A₂ B₂ C₂ P) (hd : (p : ℤ_[p]) ∣ dirDer A₂ B₂ C₂ P)
    (hres : (p : ℤ_[p]) ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂) : (p : ℤ_[p]) ∣ dirVal A₁ B₁ C₁ P := by
  rw [← formRes_dir A₁ B₁ C₁ A₂ B₂ C₂ P] at hres
  -- `p ∣ (val₁ thd₂)²`
  have h := dvd_sub hres (dvd_formRes_sub_sq (A₁ := dirVal A₁ B₁ C₁ P)
    (B₁ := dirDer A₁ B₁ C₁ P) (C₁ := dirThd A₁ B₁ C₁ P) (C₂ := dirThd A₂ B₂ C₂ P) hv hd)
  rw [sub_sub_cancel] at h
  -- `thd₂` is a unit, by primitivity
  rcases PadicInt.prime_p.dvd_mul.mp (PadicInt.prime_p.dvd_of_dvd_pow h) with h' | h'
  · exact h'
  · exact absurd (dvd_of_dvd_dir hv hd h') hprim

/-- **(5.5) (iii) of `proofs/thm-tree-dictionary.md`.**  If `P` is a double root modulo
`p` of both forms, then `p²` divides their resultant. -/
theorem sq_dvd_formRes_of_dvd_dir (hv₁ : (p : ℤ_[p]) ∣ dirVal A₁ B₁ C₁ P)
    (hd₁ : (p : ℤ_[p]) ∣ dirDer A₁ B₁ C₁ P) (hv₂ : (p : ℤ_[p]) ∣ dirVal A₂ B₂ C₂ P)
    (hd₂ : (p : ℤ_[p]) ∣ dirDer A₂ B₂ C₂ P) :
    (p : ℤ_[p]) ^ 2 ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  rw [← formRes_dir A₁ B₁ C₁ A₂ B₂ C₂ P]
  exact sq_dvd_formRes hv₁ hd₁ hv₂ hd₂

/-- **(5.5) (iv), first part.**  A form `(a, b, c)` whose discriminant is fundamental at
`p` of type `V` takes unit values at all vectors `(x, y)` with `x`, `y` not both
divisible by `p`: it has no root modulo `p`, and `(x : y)` is a direction. -/
theorem not_dvd_eval_of_vertex {a b c : ℤ_[p]}
    (hD : IsFundamentalAt p (b ^ 2 - 4 * a * c) .vertex) {x y : ℤ_[p]}
    (hxy : ¬ ((p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y)) :
    ¬ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  intro h
  rw [← toZMod_eq_zero_iff_dvd, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_pow] at h
  by_cases hx : PadicInt.toZMod x = 0
  · -- `p ∣ x`: then `y` is a unit, the value is `≡ c y²`, and `∞` would be a root
    have hy : PadicInt.toZMod y ≠ 0 := fun hy =>
      hxy ⟨(toZMod_eq_zero_iff_dvd x).mp hx, (toZMod_eq_zero_iff_dvd y).mp hy⟩
    refine not_dvd_dirVal_of_vertex hD none ?_
    rw [hx] at h
    have hc : PadicInt.toZMod c * PadicInt.toZMod y ^ 2 = 0 := by
      linear_combination h
    exact (toZMod_eq_zero_iff_dvd c).mp ((mul_eq_zero.mp hc).resolve_right (pow_ne_zero 2 hy))
  · -- `x` is a unit: the value is `≡ x² f(ξ)` with `ξ ≡ y / x`, and `ξ` would be a root
    refine not_dvd_dirVal_of_vertex hD (some (PadicInt.toZMod y / PadicInt.toZMod x)) ?_
    rw [dvd_dirVal_iff, resVal]
    have h' : PadicInt.toZMod x ^ 2 * (PadicInt.toZMod a +
        PadicInt.toZMod b * (PadicInt.toZMod y / PadicInt.toZMod x) +
        PadicInt.toZMod c * (PadicInt.toZMod y / PadicInt.toZMod x) ^ 2) = 0 := by
      field_simp
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hx)

/-- **(5.5) (iv) of `proofs/thm-tree-dictionary.md`.**  If the discriminant of
`(A₁, B₁, C₁)` is fundamental at `p` of type `V` and the primitive form `(A₂, B₂, C₂)`
has a root modulo `p`, then `p` does not divide the resultant of the two forms: with the
root moved to the origin the resultant is `≡ val₁ · q₁(thd₂, -der₂)`. -/
theorem not_dvd_formRes_of_vertex
    (hD : IsFundamentalAt p (B₁ ^ 2 - 4 * A₁ * C₁) .vertex)
    (hprim : ¬ ((p : ℤ_[p]) ∣ A₂ ∧ (p : ℤ_[p]) ∣ B₂ ∧ (p : ℤ_[p]) ∣ C₂))
    (hv : (p : ℤ_[p]) ∣ dirVal A₂ B₂ C₂ P) : ¬ (p : ℤ_[p]) ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ := by
  intro hres
  rw [← formRes_dir A₁ B₁ C₁ A₂ B₂ C₂ P] at hres
  -- `p ∣ val₁ · q₁ᴾ(thd₂, -der₂)`
  have h := dvd_sub hres (dvd_formRes_sub_mul (A₁ := dirVal A₁ B₁ C₁ P)
    (B₁ := dirDer A₁ B₁ C₁ P) (C₁ := dirThd A₁ B₁ C₁ P) (B₂ := dirDer A₂ B₂ C₂ P)
    (C₂ := dirThd A₂ B₂ C₂ P) hv)
  rw [sub_sub_cancel] at h
  rcases PadicInt.prime_p.dvd_mul.mp h with h' | h'
  · -- `P` is not a root of the first form
    exact not_dvd_dirVal_of_vertex hD P h'
  · -- the form `q₁ᴾ` has the discriminant of `q₁`, and `(thd₂, -der₂)` is primitive
    have hD' : IsFundamentalAt p
        (dirDer A₁ B₁ C₁ P ^ 2 - 4 * dirVal A₁ B₁ C₁ P * dirThd A₁ B₁ C₁ P) .vertex := by
      rw [dirDer_sq_sub]
      exact hD
    refine not_dvd_eval_of_vertex hD' (fun hxy => hprim ?_) h'
    exact dvd_of_dvd_dir hv ((dvd_neg).mp hxy.2) hxy.1

end Roots

/-! ### (5.6): the key identity at a vertex -/

variable {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {v : LatticeVertex p} {k₁ k₂ : ℕ}
  {A₁ B₁ C₁ A₂ B₂ C₂ : ℤ_[p]}

/-- **(5.6), first step.**  The determinant of the commutator of the matrices `N₁`, `N₂`
of `τ₁`, `τ₂` at the vertex `v` is `p^(4 level v)` times that of `τ₁`, `τ₂`. -/
theorem det_comm_localMatrix (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (v : LatticeVertex p) :
    (localMatrix τ₁ v * localMatrix τ₂ v - localMatrix τ₂ v * localMatrix τ₁ v).det =
      (p : ℤ_[p]) ^ (4 * v.level) * (τ₁ * τ₂ - τ₂ * τ₁).det := by
  rw [localMatrix, localMatrix, det_comm_conj, show v.basis.det ^ 4 = (v.basis.det ^ 2) ^ 2
    by ring, det_basis_sq, ← pow_mul, show 2 * v.level * 2 = 4 * v.level by ring]

/-- **(5.6) of `proofs/thm-tree-dictionary.md`: the key identity.**  Let `(A_i, B_i, C_i)`
be the primitive form of `τ_i` at the vertex `v` and `k_i` its content.  Then
`det (τ₁ τ₂ - τ₂ τ₁) · p^(4 level v) = -p^(2 k₁ + 2 k₂) R`, where `R` is the resultant of
the two primitive forms. -/
theorem det_comm_mul_pow_level (h₁ : HasForm (localMatrix τ₁ v) k₁ A₁ B₁ C₁)
    (h₂ : HasForm (localMatrix τ₂ v) k₂ A₂ B₂ C₂) :
    (τ₁ * τ₂ - τ₂ * τ₁).det * (p : ℤ_[p]) ^ (4 * v.level) =
      -((p : ℤ_[p]) ^ (2 * k₁ + 2 * k₂) * formRes A₁ B₁ C₁ A₂ B₂ C₂) := by
  -- the commutator of `N₁`, `N₂`, computed from the forms `p^(k_i) (A_i, B_i, C_i)`
  have h := det_comm_eq_neg_formRes (localMatrix τ₁ v) (localMatrix τ₂ v)
  rw [det_comm_localMatrix, h₁.apply_one_zero, h₁.apply_diag, h₁.apply_zero_one,
    h₂.apply_one_zero, h₂.apply_diag, h₂.apply_zero_one, neg_neg, neg_neg, formRes_mul] at h
  rw [mul_comm, h]
  ring

/-- **(5.6).**  If `det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`, the resultant of the two primitive forms at
a vertex is not zero. -/
theorem formRes_ne_zero (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (h₁ : HasForm (localMatrix τ₁ v) k₁ A₁ B₁ C₁)
    (h₂ : HasForm (localMatrix τ₂ v) k₂ A₂ B₂ C₂) : formRes A₁ B₁ C₁ A₂ B₂ C₂ ≠ 0 := by
  intro h0
  have h := det_comm_mul_pow_level h₁ h₂
  rw [h0, mul_zero, neg_zero] at h
  exact hm ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ natCast_prime_ne_zero))

/-- **(5.6), valuations.**  With `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`, contents `k₁`, `k₂` and
`R` the resultant of the primitive forms at `v`:
`v_p(m) + 4 level v = 2 (k₁ + k₂) + v_p(R)`. -/
theorem valuation_det_comm_add (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (h₁ : HasForm (localMatrix τ₁ v) k₁ A₁ B₁ C₁)
    (h₂ : HasForm (localMatrix τ₂ v) k₂ A₂ B₂ C₂) :
    (τ₁ * τ₂ - τ₂ * τ₁).det.valuation + 4 * v.level =
      2 * (k₁ + k₂) + (formRes A₁ B₁ C₁ A₂ B₂ C₂).valuation := by
  have h := congrArg PadicInt.valuation (det_comm_mul_pow_level h₁ h₂)
  rw [mul_comm, PadicInt.valuation_p_pow_mul _ _ hm, valuation_neg,
    PadicInt.valuation_p_pow_mul _ _ (formRes_ne_zero hm h₁ h₂)] at h
  omega

/-- **(5.6) of `proofs/thm-tree-dictionary.md`, in terms of the heights.**  With
`m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0` and `R` the resultant of the primitive forms of `τ₁`, `τ₂`
at `v`: `v_p(m) = 2 (h₁(v) + h₂(v)) + v_p(R)`. -/
theorem valuation_det_comm (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (h₁ : HasForm (localMatrix τ₁ v) k₁ A₁ B₁ C₁)
    (h₂ : HasForm (localMatrix τ₂ v) k₂ A₂ B₂ C₂) :
    ((τ₁ * τ₂ - τ₂ * τ₁).det.valuation : ℤ) =
      2 * (height τ₁ v + height τ₂ v) + (formRes A₁ B₁ C₁ A₂ B₂ C₂).valuation := by
  have h := valuation_det_comm_add hm h₁ h₂
  rw [h₁.height_eq, h₂.height_eq]
  omega

/-- **(5.6), divisibility.**  With `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`: `p^j` divides the
resultant of the primitive forms of `τ₁`, `τ₂` at `v` if and only if
`2 (h₁(v) + h₂(v)) + j ≤ v_p(m)`. -/
theorem pow_dvd_formRes_iff (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (h₁ : HasForm (localMatrix τ₁ v) k₁ A₁ B₁ C₁)
    (h₂ : HasForm (localMatrix τ₂ v) k₂ A₂ B₂ C₂) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ ↔
      2 * (height τ₁ v + height τ₂ v) + j ≤ ((τ₁ * τ₂ - τ₂ * τ₁).det.valuation : ℤ) := by
  rw [pow_dvd_iff_le_valuation (formRes_ne_zero hm h₁ h₂), valuation_det_comm hm h₁ h₂]
  omega

end QuadraticOrder
