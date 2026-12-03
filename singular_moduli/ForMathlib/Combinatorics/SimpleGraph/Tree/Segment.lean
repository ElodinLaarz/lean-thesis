import ForMathlib.Combinatorics.SimpleGraph.Tree.Convex

/-!
# Segments of a tree

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: when
the two loci of Definition 1 of `proofs/q-3-0-1.md` are apart, the convex set that
carries the count of Theorem B is their union with the segment joining them.

**Human-readable companion.** `proofs/infra-tree.md`, statement (6), the segment.

**This file defines** (in the namespace `SimpleGraph`):

* `segment G a b` — the set of vertices `x` with `dist a x + dist x b = dist a b`

**and proves:**

* `mem_segment`, `left_mem_segment`, `right_mem_segment`, `segment_comm`,
  `Connected.segment_self` — membership, the two ends, symmetry, `[a, a] = {a}`
* `IsTree.segment_eq_insert` — `[a, b] = {a} ∪ [a', b]` for the neighbour `a'` of `a`
  towards `b`
* `IsTree.isConvex_segment`, `IsTree.finite_segment`, `IsTree.ncard_segment` — (6): a
  segment of a tree is convex and finite, with `dist a b + 1` points
* `IsTree.segment_subset_of_isConvex` — (4) restated: a convex set contains the segment
  between two of its points

**Proof strategy.** As in the companion: induction on `dist a b`, peeling the end `a`.
The decomposition `[a, b] = {a} ∪ [a', b]` uses betweenness
(`Connected.dist_add_one_eq_of_dist_add_dist_eq`) and the uniqueness of the neighbour
towards `b`; convexity of `{a, a'} ∪ [a', b]` is `IsTree.isConvex_union`.  The
cardinality, which the companion does not state, falls out of the same induction
because `a ∉ [a', b]`.

**Status.** WP-N (N1) proved.  General graph theory.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The **segment** between `a` and `b`: the vertices `x` lying between them,
`dist a x + dist x b = dist a b`.  In a tree these are the vertices of the path from `a`
to `b`. -/
def segment (G : SimpleGraph V) (a b : V) : Set V :=
  {x | G.dist a x + G.dist x b = G.dist a b}

/-- Membership in a segment, unfolded. -/
theorem mem_segment {a b x : V} :
    x ∈ G.segment a b ↔ G.dist a x + G.dist x b = G.dist a b := Iff.rfl

/-- **Statement (6) of `proofs/infra-tree.md`.**  A segment contains its first end. -/
theorem left_mem_segment (a b : V) : a ∈ G.segment a b := by simp [segment]

/-- **Statement (6) of `proofs/infra-tree.md`.**  A segment contains its second end. -/
theorem right_mem_segment (a b : V) : b ∈ G.segment a b := by simp [segment]

/-- The segment does not depend on the order of its ends. -/
theorem segment_comm (a b : V) : G.segment a b = G.segment b a := by
  ext x
  simp only [mem_segment]
  rw [dist_comm (u := a) (v := x), dist_comm (u := x) (v := b), dist_comm (u := a) (v := b),
    add_comm]

/-- In a connected graph the segment from `a` to `a` is `{a}`. -/
theorem Connected.segment_self (hG : G.Connected) (a : V) : G.segment a a = {a} := by
  ext x
  simp only [mem_segment, dist_self, Set.mem_singleton_iff]
  constructor
  · intro h
    exact (hG.dist_eq_zero_iff.mp (by omega : G.dist a x = 0)).symm
  · rintro rfl
    simp

/-- In a tree, if `a'` is the neighbour of `a` towards `b`, the segment from `a` to `b`
is `a` together with the segment from `a'` to `b`. -/
theorem IsTree.segment_eq_insert (hG : G.IsTree) {a a' b : V} (haa' : G.Adj a a')
    (h : G.dist a' b + 1 = G.dist a b) : G.segment a b = insert a (G.segment a' b) := by
  have hconn := hG.isConnected
  have h1 : G.dist a a' = 1 := dist_eq_one_iff_adj.mpr haa'
  ext x
  simp only [mem_segment, Set.mem_insert_iff]
  constructor
  · intro hx
    by_cases hax : x = a
    · exact Or.inl hax
    · -- the neighbour `w` of `a` towards `x` is the neighbour towards `b`, so `w = a'`
      right
      obtain ⟨w, haw, hw⟩ := hconn.exists_adj_dist_add_one_eq (Ne.symm hax)
      have hwb := hconn.dist_add_one_eq_of_dist_add_dist_eq hx haw hw
      obtain rfl := hG.eq_of_adj_of_dist_add_one_eq haw haa' hwb h
      omega
  · rintro (rfl | hx)
    · simp
    · -- `dist a x + dist x b ≤ 1 + dist a' x + dist x b = dist a b`, and `≥` is triangle
      have h2 := hconn.dist_triangle (u := a) (v := a') (w := x)
      have h3 := hconn.dist_triangle (u := a) (v := x) (w := b)
      omega

/-- Statement (6) for the segment, with its cardinality, by induction on `dist a b`. -/
private theorem IsTree.segment_aux (hG : G.IsTree) (n : ℕ) : ∀ a b : V, G.dist a b = n →
    G.IsConvex (G.segment a b) ∧ (G.segment a b).Finite ∧ (G.segment a b).ncard = n + 1 := by
  have hconn := hG.isConnected
  induction n with
  | zero =>
    -- `[a, a] = {a}`
    intro a b hab
    obtain rfl := hconn.dist_eq_zero_iff.mp hab
    rw [hconn.segment_self]
    exact ⟨isConvex_singleton a, Set.finite_singleton a, Set.ncard_singleton a⟩
  | succ n ih =>
    intro a b hab
    -- `a'` is the neighbour of `a` towards `b`, and `[a, b] = {a} ∪ [a', b]`
    have hne : a ≠ b := by rintro rfl; simp at hab
    obtain ⟨a', haa', ha'⟩ := hconn.exists_adj_dist_add_one_eq hne
    obtain ⟨hconv, hfin, hcard⟩ := ih a' b (by omega)
    have heq := hG.segment_eq_insert haa' ha'
    have hnot : a ∉ G.segment a' b := by
      intro h
      rw [mem_segment, dist_comm (u := a') (v := a), dist_eq_one_iff_adj.mpr haa'] at h
      omega
    refine ⟨?_, ?_, ?_⟩
    · -- `[a, b] = {a, a'} ∪ [a', b]`: two convex sets sharing `a'`
      have : G.segment a b = {a, a'} ∪ G.segment a' b := by
        rw [heq, Set.insert_union, Set.singleton_union,
          Set.insert_eq_of_mem (G.left_mem_segment a' b)]
      rw [this]
      exact hG.isConvex_union (isConvex_pair haa') hconv
        ⟨a', by simp, G.left_mem_segment a' b⟩
    · rw [heq]
      exact hfin.insert a
    · rw [heq, Set.ncard_insert_of_notMem hnot hfin, hcard]

/-- **Statement (6) of `proofs/infra-tree.md`.**  A segment of a tree is convex. -/
theorem IsTree.isConvex_segment (hG : G.IsTree) (a b : V) : G.IsConvex (G.segment a b) :=
  (hG.segment_aux _ a b rfl).1

/-- **Statement (6) of `proofs/infra-tree.md`.**  A segment of a tree is finite. -/
theorem IsTree.finite_segment (hG : G.IsTree) (a b : V) : (G.segment a b).Finite :=
  (hG.segment_aux _ a b rfl).2.1

/-- The segment between two vertices of a tree at distance `n` has `n + 1` points. -/
theorem IsTree.ncard_segment (hG : G.IsTree) (a b : V) :
    (G.segment a b).ncard = G.dist a b + 1 :=
  (hG.segment_aux _ a b rfl).2.2

/-- **Statement (4) of `proofs/infra-tree.md`**, restated: a convex set of a tree
contains the segment between any two of its points. -/
theorem IsTree.segment_subset_of_isConvex (hG : G.IsTree) {S : Set V} (hS : G.IsConvex S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : G.segment a b ⊆ S :=
  fun _ hx => hG.mem_of_isConvex_of_dist_add_dist_eq hS ha hb hx

end SimpleGraph
