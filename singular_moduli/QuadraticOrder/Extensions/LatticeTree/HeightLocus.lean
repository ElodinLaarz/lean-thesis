import QuadraticOrder.Extensions.LatticeTree.LocalStep
import QuadraticOrder.Extensions.LatticeTree.OptimalHeight
import QuadraticOrder.Extensions.Tree.Potential

/-!
# The locus of a matrix in the lattice tree, and the height as a distance

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
For a matrix `τ ∈ M₂(ℤ_p)` of discriminant `p^(2w) D`, with `D` fundamental at `p` of
type `t`, the set of the vertices of the lattice tree at which the height of `τ` is `w`
is a locus of type `t` — a vertex, an edge or a line, as `p` is inert, ramified or split
for `D` — and the height of `τ` at any vertex is `w` minus the distance to that locus.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Theorem 2 (Steps 3 and 5).

**This file defines** (in the namespace `QuadraticOrder`):

* `heightLocus τ w` — the set of the vertices at which the height of `τ` is `w`

**and proves:**

* `isLocus_heightLocus` — it is a locus of type `t`
* `height_eq_sub_distTo` — `h_τ(v) = w - d(v, heightLocus τ w)`
* `height_eq_zero_iff_distTo_eq` — the height vanishes exactly at distance `w` from the
  locus
* `hasLocus_heightLocus` — the one-matrix theorem: the matrix is optimally embedded at
  `v` if and only if `v` is at distance `w` from the locus

**Proof strategy.** The three local properties of the height
(`height_le`, `exists_adj_height_eq_add_one`, `exists_setOf_adj_height_eq`) are the
hypotheses of the potential lemma `isLocus_setOf_eq_and_eq_sub_distTo`, applied to the
lattice tree.  Optimal embedding is height zero (`isOptimalAt_iff_height_eq_zero`).

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open SimpleGraph LatticeVertex Matrix

variable {p : ℕ} [Fact p.Prime] {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {D : ℤ_[p]}
  {t : LocusType} {w : ℕ}

/-- The **locus** of the matrix `τ` at the level `w`: the set of the vertices of the
lattice tree at which the height of `τ` is `w`.  When the discriminant of `τ` is
`p^(2w) D` with `D` fundamental at `p`, this is the set of the vertices whose maximal
order contains the maximal order of `ℚ_p[τ]`. -/
def heightLocus (τ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (w : ℕ) : Set (LatticeVertex p) :=
  {v | height τ v = (w : ℤ)}

@[simp]
theorem mem_heightLocus {v : LatticeVertex p} : v ∈ heightLocus τ w ↔ height τ v = (w : ℤ) :=
  Iff.rfl

/-- The potential lemma applied to the height of a matrix of discriminant `p^(2w) D`,
`D` fundamental at `p` of type `t`: both conclusions at once. -/
theorem isLocus_heightLocus_and_height_eq
    (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D) (hD : IsFundamentalAt p D t) :
    IsLocus (latticeTree p) t (heightLocus τ w) ∧
      ∀ v, height τ v = (w : ℤ) - ((latticeTree p).distTo (heightLocus τ w) v : ℤ) :=
  isLocus_setOf_eq_and_eq_sub_distTo latticeTree_isTree (height τ) w t (height_le hd hD)
    (fun v hv => exists_adj_height_eq_add_one hd hD v hv)
    (fun v hv => exists_setOf_adj_height_eq hd hD v hv)

/-- **The locus of a matrix** (`proofs/thm-tree-dictionary.md`, Theorem 2).  For a matrix
of discriminant `p^(2w) D`, with `D` fundamental at `p` of type `t`, the set of the
vertices of height `w` is a locus of type `t` of the lattice tree: a single vertex, the
two ends of an edge, or a line. -/
theorem isLocus_heightLocus (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) : IsLocus (latticeTree p) t (heightLocus τ w) :=
  (isLocus_heightLocus_and_height_eq hd hD).1

/-- **The height is a distance** (`proofs/thm-tree-dictionary.md`, Theorem 2).  For a
matrix of discriminant `p^(2w) D`, with `D` fundamental at `p`, the height at a vertex is
`w` minus the distance from the vertex to the locus. -/
theorem height_eq_sub_distTo (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) (v : LatticeVertex p) :
    height τ v = (w : ℤ) - ((latticeTree p).distTo (heightLocus τ w) v : ℤ) :=
  (isLocus_heightLocus_and_height_eq hd hD).2 v

/-- The height vanishes exactly at distance `w` from the locus. -/
theorem height_eq_zero_iff_distTo_eq (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) (v : LatticeVertex p) :
    height τ v = 0 ↔ (latticeTree p).distTo (heightLocus τ w) v = w := by
  rw [height_eq_sub_distTo hd hD v]
  omega

/-- **The dictionary for one matrix** (`proofs/thm-tree-dictionary.md`, Theorem 2).  Let
`τ ∈ M₂(ℤ_p)` have discriminant `p^(2w) D`, with `D` fundamental at `p` of type `t`.
Then the set of the vertices of height `w` is a locus of type `t`, and `τ` is optimally
embedded at a vertex `v` — it preserves the lattice of `v`, and no `(τ - s)/p` does — if
and only if `v` is at distance `w` from that locus. -/
theorem hasLocus_heightLocus (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) : HasLocus τ t w (heightLocus τ w) where
  isLocus := isLocus_heightLocus hd hD
  isOptimalAt_iff v := by
    rw [isOptimalAt_iff_height_eq_zero (exists_not_isScalarMod_of_isFundamentalAt hd hD) v,
      height_eq_zero_iff_distTo_eq hd hD v]

end QuadraticOrder
