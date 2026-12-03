import ForMathlib.Combinatorics.SimpleGraph.Tree.Glue

/-!
# Two convex sets of a tree joined by a bridge

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The geometry of case (I) of Theorem B of `proofs/q-3-0-1.md`: two disjoint loci and the
path joining them.

**Human-readable companion.** `proofs/thm-tree-count.md`, Part 2: equation (B) and the
paragraphs "The skeleton", "Distances", "Degrees".

**This file defines** (in the namespace `QuadraticOrder`):

* `IsBridge G X₁ a₁ X₂ a₂` — `X₁`, `X₂` are convex, `a₁ ∈ X₁`, `a₂ ∈ X₂`, `a₁ ≠ a₂`, and
  `dist b₁ b₂ = dist b₁ a₁ + dist a₁ a₂ + dist a₂ b₂` for `b₁ ∈ X₁`, `b₂ ∈ X₂`

**and proves**, for the skeleton `X₁ ∪ [a₁, a₂] ∪ X₂`:

* `IsBridge.of_forall_le`, `IsBridge.symm` — two convex sets at a positive least
  distance are joined by a bridge; a bridge can be read from either end
* `IsBridge.skeleton_comm`, `IsBridge.isConvex_left_union`, `IsBridge.isConvex_skeleton`
  — the skeleton is symmetric and convex
* `IsBridge.dist_eq_of_mem_left`, `IsBridge.distTo_right_of_mem_left`,
  `IsBridge.distTo_left_of_mem_segment` — the distances from a point of `X₁` to `X₂` and
  from a point of the bridge to `X₁`
* `IsBridge.eq_of_mem_left_of_mem_segment`, `IsBridge.notMem_right_of_mem_left` — `X₁`
  meets the bridge in `a₁` only, and does not meet `X₂`
* `IsBridge.neighborSet_inter_skeleton_of_mem_left`,
  `IsBridge.ncard_neighborSet_inter_skeleton_left`,
  `IsBridge.ncard_neighborSet_inter_skeleton_of_mem_segment` — neighbours in the
  skeleton: those in `X₁` for a point of `X₁` other than `a₁`; one more at `a₁`; two for
  an inner point of the bridge

**Proof strategy.** As in the companion.  Every statement is about the first set and the
bridge; the statements about the second set are obtained through `IsBridge.symm`.
Distances come from equation (B) and the triangle inequality, through the gate equation.
Numbers of neighbours come from statements (12) and (14) of the companion
(`SimpleGraph.IsTree.neighborSet_inter_union_of_notMem`,
`SimpleGraph.ncard_neighborSet_inter_union`,
`SimpleGraph.IsTree.ncard_neighborSet_inter_segment`).

**Status.** WP-N (N4) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Two convex sets `X₁`, `X₂` joined by a **bridge** from `a₁ ∈ X₁` to `a₂ ∈ X₂`
(equation (B) of `proofs/thm-tree-count.md`): `a₁ ≠ a₂`, and every shortest way from a
point of `X₁` to a point of `X₂` passes through `a₁` and `a₂`. -/
structure IsBridge (G : SimpleGraph V) (X₁ : Set V) (a₁ : V) (X₂ : Set V) (a₂ : V) :
    Prop where
  /-- The first set is convex. -/
  isConvex_left : G.IsConvex X₁
  /-- The second set is convex. -/
  isConvex_right : G.IsConvex X₂
  /-- The first end of the bridge lies in the first set. -/
  mem_left : a₁ ∈ X₁
  /-- The second end of the bridge lies in the second set. -/
  mem_right : a₂ ∈ X₂
  /-- The bridge has positive length. -/
  dist_ne_zero : G.dist a₁ a₂ ≠ 0
  /-- Equation (B): distances between the two sets are measured through the bridge. -/
  dist_eq : ∀ b₁ ∈ X₁, ∀ b₂ ∈ X₂,
    G.dist b₁ b₂ = G.dist b₁ a₁ + G.dist a₁ a₂ + G.dist a₂ b₂

namespace IsBridge

variable {X₁ X₂ : Set V} {a₁ a₂ : V}

/-- **Statement (13) of `proofs/thm-tree-count.md`.**  Two convex sets of a tree at a
positive distance, realized by `a₁` and `a₂`, are joined by a bridge from `a₁` to
`a₂`. -/
theorem of_forall_le (hG : G.IsTree) (h₁ : G.IsConvex X₁) (h₂ : G.IsConvex X₂)
    (ha₁ : a₁ ∈ X₁) (ha₂ : a₂ ∈ X₂) (hpos : G.dist a₁ a₂ ≠ 0)
    (hmin : ∀ b₁ ∈ X₁, ∀ b₂ ∈ X₂, G.dist a₁ a₂ ≤ G.dist b₁ b₂) : IsBridge G X₁ a₁ X₂ a₂ :=
  ⟨h₁, h₂, ha₁, ha₂, hpos, fun _ hb₁ _ hb₂ =>
    hG.dist_eq_of_isConvex_of_forall_le h₁ h₂ ha₁ ha₂ hpos hmin hb₁ hb₂⟩

/-- A bridge can be read from either end. -/
theorem symm (h : IsBridge G X₁ a₁ X₂ a₂) : IsBridge G X₂ a₂ X₁ a₁ := by
  refine ⟨h.isConvex_right, h.isConvex_left, h.mem_right, h.mem_left, ?_, ?_⟩
  · rw [dist_comm]
    exact h.dist_ne_zero
  · intro b₂ hb₂ b₁ hb₁
    have := h.dist_eq b₁ hb₁ b₂ hb₂
    rw [dist_comm (u := b₂) (v := b₁), dist_comm (u := b₂) (v := a₂),
      dist_comm (u := a₂) (v := a₁), dist_comm (u := a₁) (v := b₁)]
    omega

/-- The skeleton `X₁ ∪ [a₁, a₂] ∪ X₂` does not depend on the end from which the bridge is
read. -/
theorem skeleton_comm (G : SimpleGraph V) (X₁ X₂ : Set V) (a₁ a₂ : V) :
    X₂ ∪ G.segment a₂ a₁ ∪ X₁ = X₁ ∪ G.segment a₁ a₂ ∪ X₂ := by
  rw [segment_comm a₂ a₁, Set.union_comm (X₂ ∪ _) X₁, Set.union_comm X₂, Set.union_assoc]

/-- The first set together with the bridge is convex. -/
theorem isConvex_left_union (h : IsBridge G X₁ a₁ X₂ a₂) (hG : G.IsTree) :
    G.IsConvex (X₁ ∪ G.segment a₁ a₂) :=
  hG.isConvex_union h.isConvex_left (hG.isConvex_segment a₁ a₂)
    ⟨a₁, h.mem_left, G.left_mem_segment a₁ a₂⟩

/-- **Part 2 of `proofs/thm-tree-count.md`, the skeleton.**  The union of the two sets
and the bridge is convex. -/
theorem isConvex_skeleton (h : IsBridge G X₁ a₁ X₂ a₂) (hG : G.IsTree) :
    G.IsConvex (X₁ ∪ G.segment a₁ a₂ ∪ X₂) :=
  hG.isConvex_union (h.isConvex_left_union hG) h.isConvex_right
    ⟨a₂, Or.inr (G.right_mem_segment a₁ a₂), h.mem_right⟩

/-- Equation (B) at `b₂ = a₂`: a point of the first set is farther from `a₂` than from
`a₁` by the length of the bridge. -/
theorem dist_eq_of_mem_left (h : IsBridge G X₁ a₁ X₂ a₂) {c : V} (hc : c ∈ X₁) :
    G.dist c a₂ = G.dist c a₁ + G.dist a₁ a₂ := by
  simpa using h.dist_eq c hc a₂ h.mem_right

/-- **Part 2 of `proofs/thm-tree-count.md`, distances.**  A point `c` of the first set is
at distance `dist c a₁ + dist a₁ a₂` from the second set. -/
theorem distTo_right_of_mem_left (h : IsBridge G X₁ a₁ X₂ a₂) {c : V} (hc : c ∈ X₁) :
    G.distTo X₂ c = G.dist c a₁ + G.dist a₁ a₂ := by
  -- `a₂` satisfies the gate equation of `c` in `X₂`
  have hgate : ∀ s ∈ X₂, G.dist c s = G.dist c a₂ + G.dist a₂ s := fun s hs => by
    rw [h.dist_eq c hc s hs, h.dist_eq_of_mem_left hc]
  rw [distTo_eq_dist_of_gate h.mem_right hgate, h.dist_eq_of_mem_left hc]

/-- **Part 2 of `proofs/thm-tree-count.md`, distances.**  A point `c` of the bridge is at
distance `dist a₁ c` from the first set. -/
theorem distTo_left_of_mem_segment (h : IsBridge G X₁ a₁ X₂ a₂) (hG : G.IsTree) {c : V}
    (hc : c ∈ G.segment a₁ a₂) : G.distTo X₁ c = G.dist a₁ c := by
  have hconn := hG.isConnected
  rw [mem_segment] at hc
  -- `a₁` satisfies the gate equation of `c` in `X₁`, by the triangle inequality twice
  have hgate : ∀ s ∈ X₁, G.dist c s = G.dist c a₁ + G.dist a₁ s := fun s hs => by
    have h1 := h.dist_eq_of_mem_left hs
    have h2 := hconn.dist_triangle (u := s) (v := c) (w := a₂)
    have h3 := hconn.dist_triangle (u := c) (v := a₁) (w := s)
    rw [dist_comm (u := c) (v := s), dist_comm (u := c) (v := a₁),
      dist_comm (u := a₁) (v := s)] at h3 ⊢
    omega
  rw [distTo_eq_dist_of_gate h.mem_left hgate, dist_comm]

/-- **Part 2 of `proofs/thm-tree-count.md`, the skeleton.**  The first set meets the
bridge in `a₁` only. -/
theorem eq_of_mem_left_of_mem_segment (h : IsBridge G X₁ a₁ X₂ a₂) (hG : G.IsTree) {c : V}
    (hc : c ∈ X₁) (hc' : c ∈ G.segment a₁ a₂) : c = a₁ := by
  have h1 := h.dist_eq_of_mem_left hc
  rw [mem_segment, dist_comm (u := a₁) (v := c)] at hc'
  exact hG.isConnected.dist_eq_zero_iff.mp (by omega)

/-- **Part 2 of `proofs/thm-tree-count.md`, the skeleton.**  The two sets are
disjoint. -/
theorem notMem_right_of_mem_left (h : IsBridge G X₁ a₁ X₂ a₂) {c : V} (hc : c ∈ X₁) :
    c ∉ X₂ := fun hc' => by
  have := h.dist_eq c hc c hc'
  rw [dist_self] at this
  exact h.dist_ne_zero (by omega)

/-- **Part 2 of `proofs/thm-tree-count.md`, degrees.**  A point of the first set other
than `a₁` has the same neighbours in the skeleton as in the first set. -/
theorem neighborSet_inter_skeleton_of_mem_left (h : IsBridge G X₁ a₁ X₂ a₂) (hG : G.IsTree)
    {c : V} (hc : c ∈ X₁) (hne : c ≠ a₁) :
    G.neighborSet c ∩ (X₁ ∪ G.segment a₁ a₂ ∪ X₂) = G.neighborSet c ∩ X₁ := by
  rw [Set.union_assoc]
  -- (12) for `X₁` and the bridge together with `X₂`, which `c` does not meet
  refine hG.neighborSet_inter_union_of_notMem h.isConvex_left
    (hG.isConvex_union (hG.isConvex_segment a₁ a₂) h.isConvex_right
      ⟨a₂, G.right_mem_segment a₁ a₂, h.mem_right⟩)
    ⟨a₁, h.mem_left, Or.inl (G.left_mem_segment a₁ a₂)⟩ hc ?_
  rintro (hc' | hc')
  · exact hne (h.eq_of_mem_left_of_mem_segment hG hc hc')
  · exact h.notMem_right_of_mem_left hc hc'

/-- **Part 2 of `proofs/thm-tree-count.md`, degrees.**  The end `a₁` of the bridge has
one more neighbour in the skeleton than in the first set: the first step of the
bridge. -/
theorem ncard_neighborSet_inter_skeleton_left (h : IsBridge G X₁ a₁ X₂ a₂) (hG : G.IsTree)
    (hfin : (G.neighborSet a₁).Finite) :
    (G.neighborSet a₁ ∩ (X₁ ∪ G.segment a₁ a₂ ∪ X₂)).ncard =
      (G.neighborSet a₁ ∩ X₁).ncard + 1 := by
  classical
  -- (12): `a₁ ∉ X₂`, so only `X₁` and the bridge matter
  rw [hG.neighborSet_inter_union_of_notMem (h.isConvex_left_union hG) h.isConvex_right
    ⟨a₂, Or.inr (G.right_mem_segment a₁ a₂), h.mem_right⟩ (Or.inl h.mem_left)
    (h.notMem_right_of_mem_left h.mem_left)]
  -- inclusion–exclusion; `X₁` and the bridge share only `a₁`, which is not a neighbour
  have h1 := ncard_neighborSet_inter_union hfin X₁ (G.segment a₁ a₂)
  have h2 : G.neighborSet a₁ ∩ (X₁ ∩ G.segment a₁ a₂) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc => ?_
    have hadj : G.Adj a₁ c := hc.1
    exact hadj.ne (h.eq_of_mem_left_of_mem_segment hG hc.2.1 hc.2.2).symm
  have hne : a₁ ≠ a₂ := fun e => h.dist_ne_zero (e ▸ dist_self)
  -- (14): `a₁` has one neighbour in the bridge
  rw [h2, Set.ncard_empty, hG.ncard_neighborSet_inter_segment (G.left_mem_segment a₁ a₂),
    if_pos rfl, if_neg hne] at h1
  omega

/-- **Part 2 of `proofs/thm-tree-count.md`, degrees.**  A point of the bridge other than
its two ends has two neighbours in the skeleton. -/
theorem ncard_neighborSet_inter_skeleton_of_mem_segment (h : IsBridge G X₁ a₁ X₂ a₂)
    (hG : G.IsTree) {c : V} (hc : c ∈ G.segment a₁ a₂) (h1 : c ≠ a₁) (h2 : c ≠ a₂) :
    (G.neighborSet c ∩ (X₁ ∪ G.segment a₁ a₂ ∪ X₂)).ncard = 2 := by
  classical
  have hc₁ : c ∉ X₁ := fun hc₁ => h1 (h.eq_of_mem_left_of_mem_segment hG hc₁ hc)
  have hc₂ : c ∉ X₂ := fun hc₂ =>
    h2 (h.symm.eq_of_mem_left_of_mem_segment hG hc₂ (segment_comm a₁ a₂ ▸ hc))
  -- (12) twice, then (14)
  rw [hG.neighborSet_inter_union_of_notMem (h.isConvex_left_union hG) h.isConvex_right
      ⟨a₂, Or.inr (G.right_mem_segment a₁ a₂), h.mem_right⟩ (Or.inr hc) hc₂,
    Set.union_comm X₁,
    hG.neighborSet_inter_union_of_notMem (hG.isConvex_segment a₁ a₂) h.isConvex_left
      ⟨a₁, G.left_mem_segment a₁ a₂, h.mem_left⟩ hc hc₁,
    hG.ncard_neighborSet_inter_segment hc, if_neg h1, if_neg h2]

end IsBridge

end QuadraticOrder
