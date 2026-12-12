import QuadraticOrder.Extensions.LatticeTree.Resultant
import QuadraticOrder.Extensions.LatticeTree.HeightLocus

/-!
# The relative position of the loci of two matrices in the lattice tree

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Step 6 of the proof of the dictionary between optimal embeddings and distances: for two
matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` of discriminants `p^(2 w_i) D_i`, with `D_i` fundamental at
`p` of type `t_i`, and with `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`, the loci
`A_i = heightLocus τ_i w_i` are in the relative position prescribed by `μ = v_p(m)`.  The
number of common vertices of two lines is a hypothesis here; it is proved in
`LatticeTree/LineLine.lean`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Step 6: (6.1)–(6.5) and
the conclusion.

**This file proves** (in the namespace `QuadraticOrder`; `μ` is `v_p(m)`, and `A_i` is
`heightLocus τ_i w_i`):

* `IsLocus.eq_singleton_of_mem`, `IsLocus.eq_pair_of_mem` — a locus of type `V` is the
  singleton of any of its points, and a locus of type `E` is the pair of any two of its
  points
* `HasForm.dvd_dir_of_height_nbr` — the step formula read backwards: the direction of a
  higher neighbour is a double root
* `HasForm.disc_eq_of_mem_heightLocus`, `HasForm.nbr_mem_heightLocus_iff` — (6.2): at a
  vertex of the locus the primitive form has discriminant `D`, and the neighbours in the
  locus are those in the directions of its roots
* `IsFundamentalAt.dvd_of_edge`, `exists_dvd_dirVal_of_ne_vertex`,
  `exists_dvd_dir_of_edge` — roots of a form of fundamental discriminant, and the common
  root that a form of type `E` has with a form whose resultant with it is divisible by `p`
* `exists_forms_of_mem_inter` — (6.1) and (6.2) at a common vertex of the two loci
* `position_of_disjoint` — (6.3): disjoint loci
* `two_mul_le_valuation_of_mem_inter`, `inter_eq_singleton_of_valuation_eq` — (6.4)
* `false_of_vertex_of_ne_vertex`, `heightLocus_subset_of_edge`,
  `add_two_le_valuation_of_edge_edge` — (6.5)
* `inPosition_heightLocus` — the conclusion: `InPosition` for the two loci, given the
  count for two lines

**Proof strategy.** As in the companion.  The identity (5.6) is used in the form
`pow_dvd_formRes_iff`: `p^j` divides the resultant of the two primitive forms at `v` if
and only if `2 (h₁(v) + h₂(v)) + j ≤ μ`.  The left side is decided by the roots of the
two forms modulo `p` ((5.5), in `LatticeTree/Resultant.lean`), and the roots are the
directions of the neighbours of `v` in the loci ((6.2)).

**Divergence from thesis.** Not in the thesis.  The statement (6.4) that two loci with
`μ = 2 (w₁ + w₂)` have exactly one common vertex is proved for all types, two lines
included; the hypothesis on two lines is used for `μ > 2 (w₁ + w₂)` only.

**Status.** WP-N (N6b) proved.
-/

namespace QuadraticOrder

open SimpleGraph LatticeVertex Matrix

/-! ### Loci of type `V` and `E` through given points -/

section Locus

variable {V : Type*} {G : SimpleGraph V} {A : Set V}

/-- A locus of type `V` is the singleton of any of its points. -/
theorem IsLocus.eq_singleton_of_mem (h : IsLocus G .vertex A) {v : V} (hv : v ∈ A) :
    A = {v} := by
  cases h with
  | vertex a =>
    obtain rfl : v = a := hv
    rfl

/-- A locus of type `E` is the pair of any two distinct points of it. -/
theorem IsLocus.eq_pair_of_mem (h : IsLocus G .edge A) {v u : V} (hv : v ∈ A) (hu : u ∈ A)
    (hne : v ≠ u) : A = {v, u} := by
  cases h with
  | @edge a b hab =>
    rcases hv with rfl | rfl <;> rcases hu with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Set.pair_comm _ _
    · exact absurd rfl hne

end Locus

variable {p : ℕ} [Fact p.Prime]

/-! ### One matrix: the step formula backwards, and (6.2) -/

section One

variable {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {D : ℤ_[p]} {t : LocusType} {w k : ℕ}
  {v : LatticeVertex p} {A B C : ℤ_[p]} {P : Option (ZMod p)}

/-- **The step formula (2.5), backwards.**  If the neighbour of `v` in the direction `P`
is one higher than `v`, then `P` is a double root modulo `p` of the primitive form of `τ`
at `v`. -/
theorem HasForm.dvd_dir_of_height_nbr (h : HasForm (localMatrix τ v) k A B C)
    (hP : height τ (v.nbr P) = height τ v + 1) :
    (p : ℤ_[p]) ∣ dirVal A B C P ∧ (p : ℤ_[p]) ∣ dirDer A B C P := by
  by_cases h1 : (p : ℤ_[p]) ∣ dirVal A B C P
  · by_cases h2 : (p : ℤ_[p]) ^ 2 ∣ dirVal A B C P ∧ (p : ℤ_[p]) ∣ dirDer A B C P
    · exact ⟨h1, h2.2⟩
    · -- `e_P = 1`: the neighbour has the same height
      have := height_nbr_of_dvd h h1 h2
      omega
  · -- `e_P = 0`: the neighbour is lower
    have := height_nbr_of_not_dvd h h1
    omega

/-- **(6.2) of `proofs/thm-tree-dictionary.md`, the discriminant.**  At a vertex of the
locus of `τ` the primitive form of `τ` has discriminant `D`. -/
theorem HasForm.disc_eq_of_mem_heightLocus (h : HasForm (localMatrix τ v) k A B C)
    (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D) (hv : v ∈ heightLocus τ w) :
    B ^ 2 - 4 * A * C = D := by
  rw [mem_heightLocus, h.height_eq] at hv
  have hk : k = v.level + w := by omega
  -- (2.3): `p^(2 level) p^(2w) D = p^(2k) Δ`
  have key := h.disc_localMatrix
  rw [hd] at key
  refine mul_left_cancel₀ (pow_ne_zero (2 * k) natCast_prime_ne_zero) ?_
  rw [← key, ← mul_assoc, ← pow_add, hk, mul_add]

/-- **(6.2) of `proofs/thm-tree-dictionary.md`, the neighbours.**  Let `v` be a vertex of
the locus of `τ`.  The neighbour of `v` in the direction `P` lies in the locus if and
only if `P` is a root modulo `p` of the primitive form of `τ` at `v`. -/
theorem HasForm.nbr_mem_heightLocus_iff (h : HasForm (localMatrix τ v) k A B C)
    (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D) (hD : IsFundamentalAt p D t)
    (hv : v ∈ heightLocus τ w) (P : Option (ZMod p)) :
    v.nbr P ∈ heightLocus τ w ↔ (p : ℤ_[p]) ∣ dirVal A B C P := by
  have hΔ := h.disc_eq_of_mem_heightLocus hd hv
  rw [mem_heightLocus] at hv ⊢
  constructor
  · -- not a root: the neighbour is lower
    intro hu
    by_contra hP
    have := height_nbr_of_not_dvd h hP
    omega
  · -- a root: `e_P = 1`, by (3.6) and (3.2)
    intro hP
    rw [← hv]
    refine height_nbr_of_dvd h hP fun hP' => ?_
    obtain ⟨x, hx, hx'⟩ := exists_disc_eq_of_sq_dvd hP'.1 hP'.2
    exact hD.ne_sq_mul hx (hΔ ▸ hx')

/-- A fundamental discriminant at `p` of type `E` is divisible by `p`. -/
theorem IsFundamentalAt.dvd_of_edge (hD : IsFundamentalAt p D .edge) : (p : ℤ_[p]) ∣ D := by
  by_cases hp : p = 2
  · simp only [IsFundamentalAt, if_pos hp] at hD
    rw [natCast_eq_two hp]
    rcases hD with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨8 * m + 4, by linear_combination hm⟩
    · exact ⟨8 * m + 6, by linear_combination hm⟩
  · simp only [IsFundamentalAt, if_neg hp] at hD
    exact hD.1

/-- A primitive form whose discriminant is fundamental at `p` of type `E` or `L` has a
root modulo `p`. -/
theorem exists_dvd_dirVal_of_ne_vertex
    (hprim : ¬ ((p : ℤ_[p]) ∣ A ∧ (p : ℤ_[p]) ∣ B ∧ (p : ℤ_[p]) ∣ C))
    (hD : IsFundamentalAt p (B ^ 2 - 4 * A * C) t) (ht : t ≠ .vertex) :
    ∃ P : Option (ZMod p), (p : ℤ_[p]) ∣ dirVal A B C P := by
  -- the number of roots is `t.deg ≠ 0`
  have hne : {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_setOf_dvd_dirVal hprim hD]
    cases t
    · exact absurd rfl ht
    · simp [LocusType.deg]
    · simp [LocusType.deg]
  exact hne

end One

/-- **(6.5), the common root.**  Let `(A₁, B₁, C₁)` be a primitive form whose discriminant
is fundamental at `p` of type `E`, and let `p` divide its resultant with `(A₂, B₂, C₂)`.
Then the root of the first form, which is a double root, is a root of the second. -/
theorem exists_dvd_dir_of_edge {A₁ B₁ C₁ A₂ B₂ C₂ : ℤ_[p]}
    (hprim : ¬ ((p : ℤ_[p]) ∣ A₁ ∧ (p : ℤ_[p]) ∣ B₁ ∧ (p : ℤ_[p]) ∣ C₁))
    (hD : IsFundamentalAt p (B₁ ^ 2 - 4 * A₁ * C₁) .edge)
    (hres : (p : ℤ_[p]) ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂) :
    ∃ P : Option (ZMod p), (p : ℤ_[p]) ∣ dirVal A₁ B₁ C₁ P ∧
      (p : ℤ_[p]) ∣ dirDer A₁ B₁ C₁ P ∧ (p : ℤ_[p]) ∣ dirVal A₂ B₂ C₂ P := by
  -- `p ∣ Δ₁`: there is a root, and it is double, by (3.5) and (3.3)
  obtain ⟨P, hP⟩ := exists_dvd_dirVal hD.dvd_of_edge
  have hder := dvd_dirDer_of_dvd_disc hD.dvd_of_edge hP
  rw [← formRes_comm] at hres
  exact ⟨P, hP, hder, dvd_dirVal_of_dvd_formRes hprim hP hder hres⟩

/-! ### Two matrices -/

variable {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {D₁ D₂ : ℤ_[p]} {t₁ t₂ : LocusType}
  {w₁ w₂ : ℕ} {v : LatticeVertex p}

/-- **(6.1) and (6.2) of `proofs/thm-tree-dictionary.md` at a common vertex.**  Let `v`
be a common vertex of the loci of `τ₁` and `τ₂`.  The primitive forms `(A_i, B_i, C_i)`
of `τ_i` at `v` have discriminants fundamental of type `t_i`; the neighbours of `v` in
the locus of `τ_i` are those in the directions of the roots of the `i`-th form; and
`p^j` divides the resultant of the two forms if and only if `2 (w₁ + w₂) + j ≤ μ`. -/
theorem exists_forms_of_mem_inter (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁)
    (hD₁ : IsFundamentalAt p D₁ t₁) (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂)
    (hD₂ : IsFundamentalAt p D₂ t₂) (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (hv₁ : v ∈ heightLocus τ₁ w₁) (hv₂ : v ∈ heightLocus τ₂ w₂) :
    ∃ A₁ B₁ C₁ A₂ B₂ C₂ : ℤ_[p],
      ¬ ((p : ℤ_[p]) ∣ A₁ ∧ (p : ℤ_[p]) ∣ B₁ ∧ (p : ℤ_[p]) ∣ C₁) ∧
      ¬ ((p : ℤ_[p]) ∣ A₂ ∧ (p : ℤ_[p]) ∣ B₂ ∧ (p : ℤ_[p]) ∣ C₂) ∧
      IsFundamentalAt p (B₁ ^ 2 - 4 * A₁ * C₁) t₁ ∧
      IsFundamentalAt p (B₂ ^ 2 - 4 * A₂ * C₂) t₂ ∧
      (∀ P, v.nbr P ∈ heightLocus τ₁ w₁ ↔ (p : ℤ_[p]) ∣ dirVal A₁ B₁ C₁ P) ∧
      (∀ P, v.nbr P ∈ heightLocus τ₂ w₂ ↔ (p : ℤ_[p]) ∣ dirVal A₂ B₂ C₂ P) ∧
      ∀ j : ℕ, (p : ℤ_[p]) ^ j ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ ↔
        2 * (w₁ + w₂) + j ≤ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by
  obtain ⟨k₁, A₁, B₁, C₁, h₁⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd₁ hD₁) v
  obtain ⟨k₂, A₂, B₂, C₂, h₂⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd₂ hD₂) v
  refine ⟨A₁, B₁, C₁, A₂, B₂, C₂, h₁.primitive, h₂.primitive, ?_, ?_,
    h₁.nbr_mem_heightLocus_iff hd₁ hD₁ hv₁, h₂.nbr_mem_heightLocus_iff hd₂ hD₂ hv₂,
    fun j => ?_⟩
  · rw [h₁.disc_eq_of_mem_heightLocus hd₁ hv₁]
    exact hD₁
  · rw [h₂.disc_eq_of_mem_heightLocus hd₂ hv₂]
    exact hD₂
  · -- (5.6) with `h₁(v) = w₁`, `h₂(v) = w₂`
    rw [pow_dvd_formRes_iff hm h₁ h₂, mem_heightLocus.mp hv₁, mem_heightLocus.mp hv₂]
    omega

/-- **(6.3) of `proofs/thm-tree-dictionary.md`: disjoint loci.**  If the loci of `τ₁` and
`τ₂` are disjoint, then `μ` is even, `μ < 2 (w₁ + w₂)`, and the least distance between a
point of the first and a point of the second is `w₁ + w₂ - μ / 2`. -/
theorem position_of_disjoint (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁)
    (hD₁ : IsFundamentalAt p D₁ t₁) (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂)
    (hD₂ : IsFundamentalAt p D₂ t₂) (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (hdisj : Disjoint (heightLocus τ₁ w₁) (heightLocus τ₂ w₂)) :
    Even (τ₁ * τ₂ - τ₂ * τ₁).det.valuation ∧
      (τ₁ * τ₂ - τ₂ * τ₁).det.valuation < 2 * (w₁ + w₂) ∧
      ∃ a₁ ∈ heightLocus τ₁ w₁, ∃ a₂ ∈ heightLocus τ₂ w₂,
        (latticeTree p).dist a₁ a₂ = w₁ + w₂ - (τ₁ * τ₂ - τ₂ * τ₁).det.valuation / 2 ∧
        ∀ b₁ ∈ heightLocus τ₁ w₁, ∀ b₂ ∈ heightLocus τ₂ w₂,
          (latticeTree p).dist a₁ a₂ ≤ (latticeTree p).dist b₁ b₂ := by
  have hconn := (latticeTree_isTree (p := p)).isConnected
  have hne₁ := (isLocus_heightLocus hd₁ hD₁).nonempty
  have hne₂ := (isLocus_heightLocus hd₂ hD₂).nonempty
  -- a pair `(a₁, a₂)` at the least distance `β`
  obtain ⟨a₁, ha₁, a₂, ha₂, hmin⟩ : ∃ a₁ ∈ heightLocus τ₁ w₁, ∃ a₂ ∈ heightLocus τ₂ w₂,
      ∀ b₁ ∈ heightLocus τ₁ w₁, ∀ b₂ ∈ heightLocus τ₂ w₂,
        (latticeTree p).dist a₁ a₂ ≤ (latticeTree p).dist b₁ b₂ := by
    have hS : {d | ∃ b₁ ∈ heightLocus τ₁ w₁, ∃ b₂ ∈ heightLocus τ₂ w₂,
        (latticeTree p).dist b₁ b₂ = d}.Nonempty :=
      let ⟨b₁, hb₁⟩ := hne₁
      let ⟨b₂, hb₂⟩ := hne₂
      ⟨_, b₁, hb₁, b₂, hb₂, rfl⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, h⟩ := Nat.sInf_mem hS
    exact ⟨a₁, ha₁, a₂, ha₂, fun b₁ hb₁ b₂ hb₂ => h ▸ Nat.sInf_le ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
  -- `u`, the neighbour of `a₁` towards `a₂`
  have hne : a₁ ≠ a₂ := fun h => Set.disjoint_left.mp hdisj ha₁ (h ▸ ha₂)
  obtain ⟨u, hau, hu⟩ := hconn.exists_adj_dist_add_one_eq hne
  -- `d(a₁, A₂) = β` and `d(u, A₂) = β - 1`
  have hda : (latticeTree p).distTo (heightLocus τ₂ w₂) a₁ = (latticeTree p).dist a₁ a₂ := by
    refine le_antisymm (distTo_le ha₂ a₁) ?_
    obtain ⟨b, hb, hb'⟩ := (latticeTree p).exists_mem_dist_eq_distTo hne₂ a₁
    rw [← hb']
    exact hmin a₁ ha₁ b hb
  have hdu : (latticeTree p).distTo (heightLocus τ₂ w₂) u + 1 = (latticeTree p).dist a₁ a₂ := by
    obtain ⟨b, hb, hb'⟩ := (latticeTree p).exists_mem_dist_eq_distTo hne₂ u
    have h1 := distTo_le (G := latticeTree p) ha₂ u
    have h2 := hmin a₁ ha₁ b hb
    have h3 := hconn.dist_triangle (u := a₁) (v := u) (w := b)
    have h4 : (latticeTree p).dist a₁ u = 1 := dist_eq_one_iff_adj.mpr hau
    omega
  -- so `u` is one higher than `a₁` for `τ₂`
  have hasc : height τ₂ u = height τ₂ a₁ + 1 := by
    rw [height_eq_sub_distTo hd₂ hD₂ a₁, height_eq_sub_distTo hd₂ hD₂ u]
    omega
  -- and `u` is not in the locus of `τ₁`
  have hu₁ : u ∉ heightLocus τ₁ w₁ := fun hu₁ => by
    have := hmin u hu₁ a₂ ha₂
    omega
  -- the primitive forms at `a₁`, and the direction `P` of `u`
  obtain ⟨k₁, A₁, B₁, C₁, h₁⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd₁ hD₁) a₁
  obtain ⟨k₂, A₂, B₂, C₂, h₂⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd₂ hD₂) a₁
  obtain ⟨P, rfl⟩ := (a₁.adj_iff_exists_nbr u).mp hau
  -- `P` is a double root of the second form and not a root of the first: `p ∤ R`
  obtain ⟨hv₂, hder₂⟩ := h₂.dvd_dir_of_height_nbr hasc
  have hv₁ : ¬ (p : ℤ_[p]) ∣ dirVal A₁ B₁ C₁ P := fun h =>
    hu₁ ((h₁.nbr_mem_heightLocus_iff hd₁ hD₁ ha₁ P).mpr h)
  have hres : ¬ (p : ℤ_[p]) ∣ formRes A₁ B₁ C₁ A₂ B₂ C₂ := fun h =>
    hv₁ (dvd_dirVal_of_dvd_formRes h₂.primitive hv₂ hder₂ h)
  -- (5.6) at `a₁`: `μ = 2 (h₁(a₁) + h₂(a₁)) = 2 (w₁ + w₂ - β)`
  have hK0 := (pow_dvd_formRes_iff hm h₁ h₂ 0).mp (by simp)
  have hK1 := mt (pow_dvd_formRes_iff hm h₁ h₂ 1).mpr (by simpa using hres)
  have e₁ : height τ₁ a₁ = w₁ := ha₁
  have e₂ := height_eq_sub_distTo hd₂ hD₂ a₁
  rw [hda] at e₂
  refine ⟨⟨w₁ + w₂ - (latticeTree p).dist a₁ a₂, by omega⟩, by omega, a₁, ha₁, a₂, ha₂,
    by omega, hmin⟩

/-- **(6.4) of `proofs/thm-tree-dictionary.md`, the bound.**  If the loci of `τ₁` and `τ₂`
have a common vertex, then `2 (w₁ + w₂) ≤ μ`. -/
theorem two_mul_le_valuation_of_mem_inter
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ t₁)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ t₂)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) (hv₁ : v ∈ heightLocus τ₁ w₁)
    (hv₂ : v ∈ heightLocus τ₂ w₂) : 2 * (w₁ + w₂) ≤ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by
  obtain ⟨A₁, B₁, C₁, A₂, B₂, C₂, -, -, -, -, -, -, hK⟩ :=
    exists_forms_of_mem_inter hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂
  simpa using (hK 0).mp (by simp)

/-- **(6.4) of `proofs/thm-tree-dictionary.md`, one common vertex.**  If `v` is a common
vertex of the loci of `τ₁` and `τ₂` and `μ = 2 (w₁ + w₂)`, then `v` is their only common
vertex: the direction of a second one would be a common root of the two primitive forms
at `v`. -/
theorem inter_eq_singleton_of_valuation_eq
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ t₁)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ t₂)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) (hv₁ : v ∈ heightLocus τ₁ w₁)
    (hv₂ : v ∈ heightLocus τ₂ w₂)
    (hμ : (τ₁ * τ₂ - τ₂ * τ₁).det.valuation = 2 * (w₁ + w₂)) :
    heightLocus τ₁ w₁ ∩ heightLocus τ₂ w₂ = {v} := by
  have hT := latticeTree_isTree (p := p)
  obtain ⟨A₁, B₁, C₁, A₂, B₂, C₂, -, -, -, -, hn₁, hn₂, hK⟩ :=
    exists_forms_of_mem_inter hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hv₁, hv₂⟩, fun v' hv' => ?_⟩
  by_contra hne
  -- `u`, the neighbour of `v` towards `v'`, lies in both loci by convexity
  obtain ⟨u, hvu, hu⟩ := hT.isConnected.exists_adj_dist_add_one_eq (Ne.symm hne)
  have hu₁ : u ∈ heightLocus τ₁ w₁ :=
    hT.mem_of_isConvex_of_adj ((isLocus_heightLocus hd₁ hD₁).isConvex hT) hv₁ hv'.1 hvu hu
  have hu₂ : u ∈ heightLocus τ₂ w₂ :=
    hT.mem_of_isConvex_of_adj ((isLocus_heightLocus hd₂ hD₂).isConvex hT) hv₂ hv'.2 hvu hu
  -- its direction is a common root, so `p ∣ R` and `μ ≥ 2 (w₁ + w₂) + 1`
  obtain ⟨P, rfl⟩ := (v.adj_iff_exists_nbr u).mp hvu
  have := (hK 1).mp
    (by simpa using dvd_formRes_of_dvd_dirVal ((hn₁ P).mp hu₁) ((hn₂ P).mp hu₂))
  omega

/-- **(6.5) of `proofs/thm-tree-dictionary.md`, a locus of type `V`.**  If
`μ > 2 (w₁ + w₂)` and the locus of `τ₁` is a vertex, the locus of `τ₂`, if it is an edge
or a line, does not contain that vertex. -/
theorem false_of_vertex_of_ne_vertex
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ .vertex)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ t₂)
    (ht₂ : t₂ ≠ .vertex) (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) (hv₁ : v ∈ heightLocus τ₁ w₁)
    (hv₂ : v ∈ heightLocus τ₂ w₂)
    (hlt : 2 * (w₁ + w₂) < (τ₁ * τ₂ - τ₂ * τ₁).det.valuation) : False := by
  obtain ⟨A₁, B₁, C₁, A₂, B₂, C₂, -, hprim₂, hF₁, hF₂, -, -, hK⟩ :=
    exists_forms_of_mem_inter hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂
  -- the second form has a root, so `p ∤ R` by (5.5) (iv); but `p ∣ R` because `n ≥ 1`
  obtain ⟨P, hP⟩ := exists_dvd_dirVal_of_ne_vertex hprim₂ hF₂ ht₂
  exact not_dvd_formRes_of_vertex hF₁ hprim₂ hP (by simpa using (hK 1).mpr (by omega))

/-- **(6.5) of `proofs/thm-tree-dictionary.md`, a locus of type `E`.**  If
`μ > 2 (w₁ + w₂)`, the locus of `τ₁` is an edge and the two loci have a common vertex,
then the locus of `τ₁` is contained in the locus of `τ₂`. -/
theorem heightLocus_subset_of_edge
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ .edge)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ t₂)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) (hv₁ : v ∈ heightLocus τ₁ w₁)
    (hv₂ : v ∈ heightLocus τ₂ w₂)
    (hlt : 2 * (w₁ + w₂) < (τ₁ * τ₂ - τ₂ * τ₁).det.valuation) :
    heightLocus τ₁ w₁ ⊆ heightLocus τ₂ w₂ := by
  obtain ⟨A₁, B₁, C₁, A₂, B₂, C₂, hprim₁, -, hF₁, -, hn₁, hn₂, hK⟩ :=
    exists_forms_of_mem_inter hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂
  -- the double root `P` of the first form is a root of the second
  obtain ⟨P, hP₁, -, hP₂⟩ :=
    exists_dvd_dir_of_edge hprim₁ hF₁ (by simpa using (hK 1).mpr (by omega))
  -- so the edge is `{v, ν_P(v)}`, and both ends are in the locus of `τ₂`
  rw [(isLocus_heightLocus hd₁ hD₁).eq_pair_of_mem hv₁ ((hn₁ P).mpr hP₁) (v.adj_nbr P).ne]
  rintro x (rfl | rfl)
  · exact hv₂
  · exact (hn₂ P).mpr hP₂

/-- **(6.5) of `proofs/thm-tree-dictionary.md`, two edges.**  If `μ > 2 (w₁ + w₂)` and
the loci of `τ₁` and `τ₂` are edges with a common vertex, then `μ ≥ 2 (w₁ + w₂) + 2`:
the two primitive forms have a common double root. -/
theorem add_two_le_valuation_of_edge_edge
    (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAt p D₁ .edge)
    (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAt p D₂ .edge)
    (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0) (hv₁ : v ∈ heightLocus τ₁ w₁)
    (hv₂ : v ∈ heightLocus τ₂ w₂)
    (hlt : 2 * (w₁ + w₂) < (τ₁ * τ₂ - τ₂ * τ₁).det.valuation) :
    2 * (w₁ + w₂) + 2 ≤ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by
  obtain ⟨A₁, B₁, C₁, A₂, B₂, C₂, hprim₁, -, hF₁, hF₂, -, -, hK⟩ :=
    exists_forms_of_mem_inter hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂
  obtain ⟨P, hP₁, hder₁, hP₂⟩ :=
    exists_dvd_dir_of_edge hprim₁ hF₁ (by simpa using (hK 1).mpr (by omega))
  -- `P` is a double root of both forms: `p² ∣ R`
  exact (hK 2).mp (sq_dvd_formRes_of_dvd_dir hP₁ hder₁ hP₂
    (dvd_dirDer_of_dvd_disc hF₂.dvd_of_edge hP₂))

/-- **Theorem 3 of `proofs/thm-tree-dictionary.md`, the position of the two loci.**  Let
`τ₁, τ₂ ∈ M₂(ℤ_p)` have discriminants `p^(2 w_i) D_i` with `D_i` fundamental at `p` of
type `t_i`, and let `m = det (τ₁ τ₂ - τ₂ τ₁) ≠ 0`.  Then the loci `heightLocus τ₁ w₁` and
`heightLocus τ₂ w₂` are in the relative position prescribed by `μ = v_p(m)`.

The hypothesis `hLL` is the count of the common vertices of two lines that meet; it is
used only when `μ > 2 (w₁ + w₂)`. -/
theorem inPosition_heightLocus (hd₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * D₁)
    (hD₁ : IsFundamentalAt p D₁ t₁) (hd₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * D₂)
    (hD₂ : IsFundamentalAt p D₂ t₂) (hm : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0)
    (hLL : t₁ = .line → t₂ = .line → (heightLocus τ₁ w₁ ∩ heightLocus τ₂ w₂).Nonempty →
      (heightLocus τ₁ w₁ ∩ heightLocus τ₂ w₂).ncard =
        (τ₁ * τ₂ - τ₂ * τ₁).det.valuation - 2 * (w₁ + w₂) + 1) :
    InPosition (latticeTree p) t₁ (heightLocus τ₁ w₁) w₁ t₂ (heightLocus τ₂ w₂) w₂
      (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by
  -- by (6.3), loci without a common vertex have `μ < 2 (w₁ + w₂)`
  have hcommon : 2 * (w₁ + w₂) ≤ (τ₁ * τ₂ - τ₂ * τ₁).det.valuation →
      ∃ v, v ∈ heightLocus τ₁ w₁ ∧ v ∈ heightLocus τ₂ w₂ := by
    intro hle
    by_contra hno
    have hdisj : Disjoint (heightLocus τ₁ w₁) (heightLocus τ₂ w₂) :=
      Set.disjoint_left.mpr fun v hv₁ hv₂ => hno ⟨v, hv₁, hv₂⟩
    have := (position_of_disjoint hd₁ hD₁ hd₂ hD₂ hm hdisj).2.1
    omega
  -- the hypotheses with the two matrices exchanged
  have hm' : (τ₂ * τ₁ - τ₁ * τ₂).det ≠ 0 := by rwa [det_comm_swap]
  unfold InPosition
  split_ifs with h1 h2
  · -- `n < 0`: the loci are disjoint by (6.4), and (6.3) applies
    have hdisj : Disjoint (heightLocus τ₁ w₁) (heightLocus τ₂ w₂) :=
      Set.disjoint_left.mpr fun v hv₁ hv₂ => by
        have := two_mul_le_valuation_of_mem_inter hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂
        omega
    obtain ⟨hev, -, a₁, ha₁, a₂, ha₂, hdist, hmin⟩ :=
      position_of_disjoint hd₁ hD₁ hd₂ hD₂ hm hdisj
    exact ⟨hev, hdisj, a₁, ha₁, a₂, ha₂, hdist, hmin⟩
  · -- `n = 0`: exactly one common vertex, by (6.4)
    obtain ⟨v, hv₁, hv₂⟩ := hcommon h2.ge
    exact ⟨v, inter_eq_singleton_of_valuation_eq hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂ h2⟩
  · -- `n > 0`: (6.5), by types
    have hlt : 2 * (w₁ + w₂) < (τ₁ * τ₂ - τ₂ * τ₁).det.valuation := by omega
    have hlt' : 2 * (w₂ + w₁) < (τ₂ * τ₁ - τ₁ * τ₂).det.valuation := by
      rw [det_comm_swap]
      omega
    obtain ⟨v, hv₁, hv₂⟩ := hcommon hlt.le
    cases t₁ <;> cases t₂
    · -- `V/V`: both loci are `{v}`
      change heightLocus τ₁ w₁ = heightLocus τ₂ w₂
      rw [(isLocus_heightLocus hd₁ hD₁).eq_singleton_of_mem hv₁,
        (isLocus_heightLocus hd₂ hD₂).eq_singleton_of_mem hv₂]
    · -- `V/E` does not occur
      exact false_of_vertex_of_ne_vertex hd₁ hD₁ hd₂ hD₂ (by simp) hm hv₁ hv₂ hlt
    · -- `V/L` does not occur
      exact false_of_vertex_of_ne_vertex hd₁ hD₁ hd₂ hD₂ (by simp) hm hv₁ hv₂ hlt
    · -- `E/V` does not occur
      exact false_of_vertex_of_ne_vertex hd₂ hD₂ hd₁ hD₁ (by simp) hm' hv₂ hv₁ hlt'
    · -- `E/E`: each edge lies in the other, and `n ≥ 2`
      exact ⟨(heightLocus_subset_of_edge hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂ hlt).antisymm
        (heightLocus_subset_of_edge hd₂ hD₂ hd₁ hD₁ hm' hv₂ hv₁ hlt'),
        add_two_le_valuation_of_edge_edge hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂ hlt⟩
    · -- `E/L`: the edge lies on the line
      exact heightLocus_subset_of_edge hd₁ hD₁ hd₂ hD₂ hm hv₁ hv₂ hlt
    · -- `L/V` does not occur
      exact false_of_vertex_of_ne_vertex hd₂ hD₂ hd₁ hD₁ (by simp) hm' hv₂ hv₁ hlt'
    · -- `L/E`: the edge lies on the line
      exact heightLocus_subset_of_edge hd₂ hD₂ hd₁ hD₁ hm' hv₂ hv₁ hlt'
    · -- `L/L`: the count for two lines
      exact hLL rfl rfl ⟨v, hv₁, hv₂⟩

end QuadraticOrder
