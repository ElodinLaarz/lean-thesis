import QuadraticOrder.Extensions.LatticeTree.Height

/-!
# Optimal embedding at a vertex of the lattice tree is height zero

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Step 4 of the proof of the dictionary between optimal embeddings and distances: a
non-scalar matrix `τ ∈ M₂(ℤ_p)` is optimally embedded at a vertex `v` exactly when its
height at `v` is `0`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Step 4: (4.1)–(4.3).

**This file proves** (in the namespace `QuadraticOrder`):

* `forall_exists_mulVec_eq_iff` — (4.1): for a matrix `g` of non-zero determinant `d`,
  `σ (g ℤ_p²) ⊆ c (g ℤ_p²)` if and only if `c d` divides every entry of `adj(g) σ g`
* `LatticeVertex.forall_mem_lattice_iff` — (4.1) for the lattice of a vertex:
  `σ L(v) ⊆ c L(v)` if and only if `c p^level` divides every entry of
  `adj(g_v) σ g_v`
* `pow_level_dvd_localMatrix_zero` — (4.2): `p^level` divides the first row of `N_v`
* `isOptimalAt_iff_height_eq_zero` — (4.3): for a non-scalar `τ`,
  `IsOptimalAt τ v ↔ height τ v = 0`
* `not_isOptimalAt_smul_one` — a scalar matrix is optimally embedded at no vertex

**Proof strategy.** As in the companion.  The inclusion `σ L ⊆ c L` is written with the
basis `g_v` of `L(v)` (`LatticeVertex.mem_lattice_iff`); testing it on the two basis
vectors gives the divisibility of the entries of `adj(g_v) σ g_v`, and conversely the
matrix of quotients gives the inclusion after cancelling `det g_v`.  Height zero is
"`N_v` is scalar modulo `p^level` and not modulo `p^(level + 1)`".

**Divergence from thesis.** Not in the thesis.  The hypothesis that `τ` is not scalar is
`∃ k, ¬ IsScalarMod τ k`; it cannot be dropped, because `content` is `0` for a scalar
matrix, so that a scalar `τ` has height `0` at the root, where it is not optimally
embedded.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex

variable {p : ℕ} [Fact p.Prime]

/-! ### (4.1): inclusions of lattices and divisibility of entries -/

/-- **(4.1) of `proofs/thm-tree-dictionary.md`.**  Let `g` have determinant `d ≠ 0`.
Then `σ (g ℤ_p²) ⊆ c (g ℤ_p²)` if and only if `c d` divides every entry of
`adj(g) σ g`. -/
theorem forall_exists_mulVec_eq_iff {g : Matrix (Fin 2) (Fin 2) ℤ_[p]} (hg : g.det ≠ 0)
    (σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (c : ℤ_[p]) :
    (∀ u : Fin 2 → ℤ_[p], ∃ u' : Fin 2 → ℤ_[p], σ *ᵥ (g *ᵥ u) = c • (g *ᵥ u')) ↔
      ∀ i j, c * g.det ∣ (g.adjugate * σ * g) i j := by
  constructor
  · -- test on the basis vector `e_j`: `adj(g) σ g e_j = c d u'`
    intro h i j
    obtain ⟨u', hu'⟩ := h (Pi.single j 1)
    refine ⟨u' i, ?_⟩
    have h1 : (g.adjugate * σ * g) *ᵥ Pi.single j 1 = (c * g.det) • u' := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hu', mulVec_smul, mulVec_mulVec, adjugate_mul,
        smul_mulVec, one_mulVec, smul_smul]
    have h2 := congrFun h1 i
    rwa [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at h2
  · -- `adj(g) σ g = c d M` gives `d σ g = c d g M`, and `d` is cancelled
    intro h u
    choose M hM using h
    have hN : g.adjugate * σ * g = (c * g.det) • (of M) := by
      ext i j
      rw [hM i j, smul_apply, of_apply, smul_eq_mul]
    have h1 : g.det • (σ * g) = g.det • (c • (g * of M)) := by
      calc g.det • (σ * g) = g * (g.adjugate * σ * g) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, smul_mul_assoc,
              Matrix.one_mul, smul_mul_assoc]
        _ = g.det • (c • (g * of M)) := by
            rw [hN, mul_smul_comm, smul_smul, mul_comm]
    have key : σ * g = c • (g * of M) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at h2
      exact mul_left_cancel₀ hg h2
    exact ⟨of M *ᵥ u, by rw [mulVec_mulVec, key, smul_mulVec, mulVec_mulVec]⟩

/-- **(4.1) for the lattice of a vertex.**  `σ L(v) ⊆ c L(v)` if and only if
`c p^level` divides every entry of `adj(g_v) σ g_v`. -/
theorem LatticeVertex.forall_mem_lattice_iff (v : LatticeVertex p)
    (σ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (c : ℤ_[p]) :
    (∀ z ∈ v.lattice, ∃ y ∈ v.lattice, σ *ᵥ z = c • y) ↔
      ∀ i j, c * (p : ℤ_[p]) ^ v.level ∣ (v.basis.adjugate * σ * v.basis) i j := by
  -- the lattice is `g_v ℤ_p²`
  have h1 : (∀ z ∈ v.lattice, ∃ y ∈ v.lattice, σ *ᵥ z = c • y) ↔
      ∀ u : Fin 2 → ℤ_[p], ∃ u' : Fin 2 → ℤ_[p],
        σ *ᵥ (v.basis *ᵥ u) = c • (v.basis *ᵥ u') := by
    constructor
    · intro h u
      obtain ⟨y, hy, hσ⟩ := h _ ((v.mem_lattice_iff _).mpr ⟨u, rfl⟩)
      obtain ⟨u', rfl⟩ := (v.mem_lattice_iff y).mp hy
      exact ⟨u', hσ⟩
    · intro h z hz
      obtain ⟨u, rfl⟩ := (v.mem_lattice_iff z).mp hz
      obtain ⟨u', hu'⟩ := h u
      exact ⟨_, (v.mem_lattice_iff _).mpr ⟨u', rfl⟩, hu'⟩
  -- `det g_v = ε p^level` with `ε` a unit
  obtain ⟨ε, hε, hdet⟩ := v.exists_det_basis
  have hu : IsUnit ε := IsUnit.of_mul_eq_one ε hε
  rw [h1, forall_exists_mulVec_eq_iff v.det_basis_ne_zero]
  simp only [hdet, mul_left_comm c ε, hu.mul_left_dvd]

/-! ### (4.2): the first row of `N_v` -/

/-- **(4.2) of `proofs/thm-tree-dictionary.md`.**  `p^level` divides the two entries of
the first row of `N_v = adj(g_v) τ g_v`: the first row of `adj(g_v)` is `(0, -p^n)` for
`fin n a` and `(p^(n+1), 0)` for `inf n b`. -/
theorem pow_level_dvd_localMatrix_zero (τ : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (v : LatticeVertex p) (j : Fin 2) : (p : ℤ_[p]) ^ v.level ∣ localMatrix τ v 0 j := by
  have h : localMatrix τ v 0 j =
      v.basis 1 1 * (τ * v.basis) 0 j - v.basis 0 1 * (τ * v.basis) 1 j := by
    rw [localMatrix, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  rw [h]
  rcases v with ⟨n, a⟩ | ⟨n, b⟩
  · -- `g 1 1 = 0`, `g 0 1 = p^n`
    refine dvd_sub ?_ (Dvd.intro _ rfl)
    simp [basis]
  · -- `g 1 1 = p^(n+1)`, `g 0 1 = 0`
    refine dvd_sub (Dvd.intro _ rfl) ?_
    simp [basis]

/-! ### (4.3): optimal embedding is height zero -/

variable {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]}

/-- **(4.3) of `proofs/thm-tree-dictionary.md`: optimal embedding is height zero.**  A
non-scalar matrix `τ ∈ M₂(ℤ_p)` is optimally embedded at the vertex `v` (it preserves the
lattice of `v`, and no `(τ - s) / p` does) if and only if its height at `v` is `0`.

The hypothesis says that `τ` is not a scalar matrix
(`exists_not_isScalarMod_of_ne_smul_one`, `exists_not_isScalarMod_of_matrixDisc_ne_zero`).
For a scalar matrix the statement fails at the root: it is not optimally embedded there,
and its height there is `0` by the convention `content = 0`. -/
theorem isOptimalAt_iff_height_eq_zero (hτ : ∃ k, ¬ IsScalarMod τ k)
    (v : LatticeVertex p) : IsOptimalAt τ v ↔ height τ v = 0 := by
  obtain ⟨ε, hε, hdet⟩ := v.exists_det_basis
  -- `τ L ⊆ L` means that `p^n` divides every entry of `N`
  have hA : (∀ z ∈ v.lattice, τ *ᵥ z ∈ v.lattice) ↔
      ∀ i j, (p : ℤ_[p]) ^ v.level ∣ localMatrix τ v i j := by
    have h := v.forall_mem_lattice_iff τ 1
    simp only [one_smul, exists_eq_right', one_mul] at h
    exact h
  -- `(τ - s) L ⊆ p L` means that `p^(n+1)` divides every entry of `N - s ε p^n`
  have hB : ∀ s : ℤ_[p],
      (∀ z ∈ v.lattice, ∃ y ∈ v.lattice, (τ - s • 1) *ᵥ z = (p : ℤ_[p]) • y) ↔
        ∀ i j, (p : ℤ_[p]) ^ (v.level + 1) ∣
          (localMatrix τ v - (s * (ε * (p : ℤ_[p]) ^ v.level)) • 1) i j := by
    intro s
    have h := v.forall_mem_lattice_iff (τ - s • 1) (p : ℤ_[p])
    have hconj : v.basis.adjugate * (τ - s • 1) * v.basis =
        localMatrix τ v - (s * (ε * (p : ℤ_[p]) ^ v.level)) • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc,
        adjugate_mul, smul_smul, hdet, localMatrix]
    rw [hconj, ← pow_succ'] at h
    exact h
  -- height zero means: `N` is scalar modulo `p^n` and not modulo `p^(n+1)`
  have hN := isScalarMod_content (exists_not_isScalarMod_localMatrix hτ v)
  have hh : height τ v = 0 ↔ content (localMatrix τ v) = v.level := by
    rw [height]
    omega
  rw [hh, IsOptimalAt, hA]
  constructor
  · -- optimal ⟹ height zero
    rintro ⟨hdvd, hnot⟩
    refine content_eq_of ⟨hdvd 1 0, dvd_sub (hdvd 1 1) (hdvd 0 0), hdvd 0 1⟩ ?_
    rintro ⟨h10, hd, h01⟩
    -- with `N 0 0 = p^n c₀` and `s = ε c₀`, the matrix `N - s ε p^n` is `N - N 0 0`
    obtain ⟨c₀, hc₀⟩ := hdvd 0 0
    refine hnot ⟨ε * c₀, (hB _).mpr ?_⟩
    have hs : ε * c₀ * (ε * (p : ℤ_[p]) ^ v.level) = localMatrix τ v 0 0 := by
      rw [hc₀]
      linear_combination (c₀ * (p : ℤ_[p]) ^ v.level) * hε
    rw [hs]
    intro i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using h01
    · simpa using h10
    · simpa using hd
  · -- height zero ⟹ optimal
    intro hc
    rw [hc] at hN
    obtain ⟨⟨h10, hd, h01⟩, hnot⟩ := hN
    -- `p^n` divides the first row by (4.2), and the rest because `N` is scalar mod `p^n`
    have h00 := pow_level_dvd_localMatrix_zero τ v 0
    have h11 : (p : ℤ_[p]) ^ v.level ∣ localMatrix τ v 1 1 := by
      have h := dvd_add hd h00
      rwa [sub_add_cancel] at h
    refine ⟨fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact h00
      · exact pow_level_dvd_localMatrix_zero τ v 1
      · exact h10
      · exact h11
    · -- if `(τ - s) L ⊆ p L`, then `N` is scalar modulo `p^(n+1)`
      rintro ⟨s, hs⟩
      rw [hB] at hs
      refine hnot ⟨?_, ?_, ?_⟩
      · simpa using hs 1 0
      · have h := dvd_sub (hs 1 1) (hs 0 0)
        simpa using h
      · simpa using hs 0 1

/-- A scalar matrix is optimally embedded at no vertex: `(c - s) L ⊆ p L` for `s = c`.
This is why `isOptimalAt_iff_height_eq_zero` is stated for non-scalar matrices. -/
theorem not_isOptimalAt_smul_one (c : ℤ_[p]) (v : LatticeVertex p) :
    ¬ IsOptimalAt (c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[p])) v := by
  rintro ⟨-, h⟩
  exact h ⟨c, fun z _ => ⟨0, v.lattice.zero_mem, by simp⟩⟩

end QuadraticOrder
