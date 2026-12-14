import QuadraticOrder.Extensions.LatticeTree.Basic
import QuadraticOrder.Extensions.Tree.TreeCount

/-!
# Theorem B in the lattice tree: spheres around the root, and a line

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem B of `proofs/q-3-0-1.md` applied in a concrete tree: the class of trees whose
vertices all have `p + 1` neighbours is not empty, and the closed form `localFactor`
gives the right number on an example counted independently.

**Human-readable companion.** `proofs/infra-lattice-tree.md`, statement (4).

**This file defines** (in the namespace `QuadraticOrder`):

* `LatticeVertex.axis : ℤ → LatticeVertex p` — the line `…, inf 1 0, inf 0 0, root,
  fin 1 0, fin 2 0, …`

**and proves:**

* `ncard_setOf_dist_root_eq_localFactor` — by Theorem B, the number of vertices at
  distance `w` from the root is `localFactor p .vertex w .vertex w (4 * w)`
* `localFactor_vertex_vertex_self`, `sphere_zero_succ` — this value is `sphere p 0 w`,
  which is `p ^ (n + 1) + p ^ n` for `w = n + 1`
* `ncard_setOf_dist_root` — so there are `(p + 1) * p ^ n` vertices at distance `n + 1`
* `localFactor_vertex_vertex_eq_ncard_level` — the same number is the count of the
  vertices of level `n + 1` made in `LatticeTree/Basic.lean`, without Theorem B
* `LatticeVertex.axis_injective`, `LatticeVertex.adj_axis`, `isLocus_range_axis` — the
  axis is a line of the lattice tree

**Proof strategy.** As in the companion.  The loci `A₁ = A₂ = {root}` are in the position
prescribed by `μ = 4 w` for `w₁ = w₂ = w` (the case `n = 0` of `InPosition`: one common
vertex), and `distTo {root} v = dist v root`.  The agreement with the count of the
levels is an identity between two closed forms.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N5) proved.
-/

namespace QuadraticOrder

open SimpleGraph LatticeVertex

variable {p : ℕ}

/-! ### Spheres around the root -/

/-- The closed form of Theorem B for the same vertex twice, with `w₁ = w₂ = w` and
`μ = 4 w`, is `sphere p 0 w`. -/
theorem localFactor_vertex_vertex_self (p w : ℕ) :
    localFactor p .vertex w .vertex w (4 * w) = sphere p 0 w := by
  simp only [localFactor, reduceCtorEq, ↓reduceIte, add_zero]
  rw [if_neg (by omega)]

/-- `sphere p 0 (n + 1) = (p + 1) p^n = p^(n+1) + p^n`. -/
theorem sphere_zero_succ (p n : ℕ) : sphere p 0 (n + 1) = p ^ (n + 1) + p ^ n := by
  simp only [sphere, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
  ring

/-- **Statement (4) of `proofs/infra-lattice-tree.md`.**  Theorem B in the lattice tree,
for the two loci `{root}`: the number of vertices at distance `w` from the root is
`localFactor p .vertex w .vertex w (4 * w)`.  In particular the hypotheses of Theorem B
are satisfied by a tree. -/
theorem ncard_setOf_dist_root_eq_localFactor [NeZero p] (w : ℕ) :
    {v : LatticeVertex p | (latticeTree p).dist root v = w}.ncard =
      localFactor p .vertex w .vertex w (4 * w) := by
  -- the position prescribed by `μ = 4 w`: `n = 0`, one common vertex
  have hpos : InPosition (latticeTree p) .vertex {root} w .vertex {root} w (4 * w) := by
    unfold InPosition
    rw [if_neg (by omega), if_pos (by omega)]
    exact ⟨root, Set.inter_self _⟩
  -- Theorem B, and `distTo {root} v = dist v root`
  rw [← ncard_setOf_distTo_eq_localFactor latticeTree_isTree ncard_neighborSet_latticeTree
    (IsLocus.vertex root) (IsLocus.vertex root) hpos]
  congr 1
  ext v
  simp [distTo_singleton, dist_comm]

/-- **Statement (4) of `proofs/infra-lattice-tree.md`.**  In the lattice tree there are
`(p + 1) p^n` vertices at distance `n + 1` from the root (by Theorem B). -/
theorem ncard_setOf_dist_root [NeZero p] (n : ℕ) :
    {v : LatticeVertex p | (latticeTree p).dist root v = n + 1}.ncard = (p + 1) * p ^ n := by
  rw [ncard_setOf_dist_root_eq_localFactor, localFactor_vertex_vertex_self, sphere_zero_succ]
  ring

/-- **Statement (4) of `proofs/infra-lattice-tree.md`, the comparison.**  The value of the
closed form of Theorem B is the number of vertices of level `n + 1`, counted directly as
`#ℙ¹(ℤ/p^(n+1)) = p^(n+1) + p^n`.  Theorem B is not used. -/
theorem localFactor_vertex_vertex_eq_ncard_level [NeZero p] (n : ℕ) :
    localFactor p .vertex (n + 1) .vertex (n + 1) (4 * (n + 1)) =
      {v : LatticeVertex p | v.level = n + 1}.ncard := by
  rw [localFactor_vertex_vertex_self, sphere_zero_succ, ncard_setOf_level_eq]

namespace LatticeVertex

/-! ### A line -/

/-- The **axis** of the lattice tree: `fin i 0` at `i ≥ 0` (the root at `0`) and
`inf (i - 1) 0` at `-i`, `i ≥ 1`.  Its lattices are `p^i ℤ_p ⊕ ℤ_p` and
`ℤ_p ⊕ p^i ℤ_p`: the standard apartment. -/
def axis : ℤ → LatticeVertex p
  | Int.ofNat n => fin n 0
  | Int.negSucc n => inf n 0

/-- The axis is injective. -/
theorem axis_injective : Function.Injective (axis (p := p)) := by
  rintro (n | n) (m | m) h
  · simp only [axis, fin.injEq] at h
    rw [h.1]
  · simp [axis] at h
  · simp [axis] at h
  · simp only [axis, inf.injEq] at h
    rw [h.1]

/-- Consecutive points of the axis are adjacent. -/
theorem adj_axis (i : ℤ) : (latticeTree p).Adj (axis i) (axis (i + 1)) := by
  rw [latticeTree_adj_iff]
  rcases i with n | _ | n
  · -- `fin n 0` is the parent of `fin (n + 1) 0`
    refine Or.inr ⟨Nat.succ_ne_zero n, ?_⟩
    change fin n (zmodPowReduce p n 0) = fin n 0
    rw [map_zero]
  · -- the root is the parent of `inf 0 0`
    exact Or.inl ⟨Nat.succ_ne_zero 0, rfl⟩
  · -- `inf n 0` is the parent of `inf (n + 1) 0`
    refine Or.inl ⟨Nat.succ_ne_zero _, ?_⟩
    change inf n (zmodPowReduce p n 0) = inf n 0
    rw [map_zero]

end LatticeVertex

/-- **Statement (4) of `proofs/infra-lattice-tree.md`.**  The axis is a line of the
lattice tree: a locus of type `line`. -/
theorem isLocus_range_axis : IsLocus (latticeTree p) .line (Set.range (axis (p := p))) :=
  .line axis axis_injective adj_axis

end QuadraticOrder
