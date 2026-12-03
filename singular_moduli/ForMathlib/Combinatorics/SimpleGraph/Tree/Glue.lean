import ForMathlib.Combinatorics.SimpleGraph.Tree.Segment

/-!
# Gluing convex sets of a tree: intersections, unions, bridges

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: in
Theorem B of `proofs/q-3-0-1.md` the convex set that carries the count is glued from the
two loci and, when they are apart, the segment joining them; this file computes
distances and numbers of neighbours in such a union.

**Human-readable companion.** `proofs/thm-tree-count.md`, Part 0, statements (10)–(14).

**This file proves** (in the namespace `SimpleGraph`):

* `IsTree.isConvex_inter` — (10): the intersection of two convex sets is convex
* `IsTree.exists_gate_mem_inter`, `IsTree.distTo_eq_distTo_inter` — (11): for convex
  `X`, `Y` with a common point, the gate in `Y` of a point of `X` lies in `X ∩ Y`, and
  its distance to `Y` is its distance to `X ∩ Y`
* `IsTree.mem_of_adj_of_notMem`, `IsTree.neighborSet_inter_union_of_notMem`,
  `ncard_neighborSet_inter_union` — (12): a point of `X` outside `Y` has the same
  neighbours in `X ∪ Y` as in `X`; inclusion–exclusion for the neighbours in `X ∪ Y`
* `IsTree.dist_eq_of_isConvex_of_forall_le` — (13), the bridge: if `a₁ ∈ X₁`, `a₂ ∈ X₂`
  realize the least distance between two convex sets and that distance is positive, then
  `dist b₁ b₂ = dist b₁ a₁ + dist a₁ a₂ + dist a₂ b₂` for all `b₁ ∈ X₁`, `b₂ ∈ X₂`
* `IsTree.segment_eq_pair`, `IsTree.exists_setOf_mem_segment_dist_eq`,
  `IsTree.adj_iff_of_mem_segment`, `IsTree.ncard_neighborSet_inter_segment` — (14): the
  segment between the ends of an edge is the edge; two points of a segment are adjacent
  exactly when their distances from an end differ by one; a point `c` of `[a, b]` has
  `[c ≠ a] + [c ≠ b]` neighbours in the segment

**Proof strategy.** As in the companion.  (11) is betweenness applied to the gate
equation at a common point.  (13) is the side lemma for `X₁` and the edge from `a₁`
towards `a₂`, the fact that `a₂` is the gate of `a₁` in `X₂`, and separation.  (14)
splits the neighbours of `c` in the segment into the point one step nearer to `a` and
the point one step farther, each unique by `IsTree.existsUnique_mem_segment_dist_eq`.

**Status.** WP-N (N3) proved.  General graph theory; consumed by
`QuadraticOrder/Extensions/Tree/`.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Intersections -/

/-- In a tree, the intersection of two convex sets is convex. -/
theorem IsTree.isConvex_inter (hG : G.IsTree) {X Y : Set V} (hX : G.IsConvex X)
    (hY : G.IsConvex Y) : G.IsConvex (X ∩ Y) := by
  rintro c ⟨hcX, hcY⟩ t ⟨htX, htY⟩ hct
  -- the neighbour of `c` towards `t` lies in `X` and in `Y`
  obtain ⟨c', hc', hcc', h⟩ := hX c hcX t htX hct
  exact ⟨c', ⟨hc', hG.mem_of_isConvex_of_adj hY hcY htY hcc' h⟩, hcc', h⟩

/-- In a tree, let `X`, `Y` be convex sets with a common point.  The gate in `Y` of a
point `c` of `X` lies in `X ∩ Y`. -/
theorem IsTree.exists_gate_mem_inter (hG : G.IsTree) {X Y : Set V} (hX : G.IsConvex X)
    (hY : G.IsConvex Y) (h : (X ∩ Y).Nonempty) {c : V} (hc : c ∈ X) :
    ∃ g ∈ X ∩ Y, ∀ s ∈ Y, G.dist c s = G.dist c g + G.dist g s := by
  obtain ⟨x₀, hx₀X, hx₀Y⟩ := h
  obtain ⟨g, hg, hgate⟩ := hG.exists_gate hY ⟨x₀, hx₀Y⟩ c
  -- the gate is between `c` and `x₀`, two points of the convex set `X`
  exact ⟨g, ⟨hG.mem_of_isConvex_of_dist_add_dist_eq hX hc hx₀X (hgate x₀ hx₀Y).symm, hg⟩,
    hgate⟩

/-- In a tree, let `X`, `Y` be convex sets with a common point.  For a point `c` of `X`,
the distance to `Y` is the distance to `X ∩ Y`. -/
theorem IsTree.distTo_eq_distTo_inter (hG : G.IsTree) {X Y : Set V} (hX : G.IsConvex X)
    (hY : G.IsConvex Y) (h : (X ∩ Y).Nonempty) {c : V} (hc : c ∈ X) :
    G.distTo Y c = G.distTo (X ∩ Y) c := by
  obtain ⟨g, hg, hgate⟩ := hG.exists_gate_mem_inter hX hY h hc
  rw [distTo_eq_dist_of_gate hg.2 hgate,
    distTo_eq_dist_of_gate hg fun s hs => hgate s hs.2]

/-! ### Neighbours in a union -/

/-- In a tree, let `X`, `Y` be convex sets with a common point.  A neighbour in `Y` of a
point `c` of `X` outside `Y` lies in `X`. -/
theorem IsTree.mem_of_adj_of_notMem (hG : G.IsTree) {X Y : Set V} (hX : G.IsConvex X)
    (hY : G.IsConvex Y) (h : (X ∩ Y).Nonempty) {c c' : V} (hc : c ∈ X) (hcY : c ∉ Y)
    (hc' : c' ∈ Y) (hcc' : G.Adj c c') : c' ∈ X := by
  -- the gate `g` of `c` in `Y` lies in `X`, and `1 = dist c c' = dist c g + dist g c'`
  obtain ⟨g, hg, hgate⟩ := hG.exists_gate_mem_inter hX hY h hc
  have h1 := hgate c' hc'
  rw [dist_eq_one_iff_adj.mpr hcc'] at h1
  have h2 : G.dist c g ≠ 0 := fun h0 =>
    hcY (hG.isConnected.dist_eq_zero_iff.mp h0 ▸ hg.2)
  -- so `g = c'`
  obtain rfl : g = c' := hG.isConnected.dist_eq_zero_iff.mp (by omega)
  exact hg.1

/-- In a tree, let `X`, `Y` be convex sets with a common point.  A point of `X` outside
`Y` has the same neighbours in `X ∪ Y` as in `X`. -/
theorem IsTree.neighborSet_inter_union_of_notMem (hG : G.IsTree) {X Y : Set V}
    (hX : G.IsConvex X) (hY : G.IsConvex Y) (h : (X ∩ Y).Nonempty) {c : V} (hc : c ∈ X)
    (hcY : c ∉ Y) : G.neighborSet c ∩ (X ∪ Y) = G.neighborSet c ∩ X := by
  ext c'
  simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_union]
  constructor
  · rintro ⟨hcc', hc' | hc'⟩
    · exact ⟨hcc', hc'⟩
    · exact ⟨hcc', hG.mem_of_adj_of_notMem hX hY h hc hcY hc' hcc'⟩
  · exact fun ⟨hcc', hc'⟩ => ⟨hcc', Or.inl hc'⟩

/-- Inclusion–exclusion for the neighbours of a vertex in a union of two sets. -/
theorem ncard_neighborSet_inter_union {c : V} (hfin : (G.neighborSet c).Finite)
    (X Y : Set V) :
    (G.neighborSet c ∩ (X ∪ Y)).ncard + (G.neighborSet c ∩ (X ∩ Y)).ncard =
      (G.neighborSet c ∩ X).ncard + (G.neighborSet c ∩ Y).ncard := by
  rw [Set.inter_union_distrib_left, Set.inter_inter_distrib_left]
  exact Set.ncard_union_add_ncard_inter _ _ (hfin.subset Set.inter_subset_left)
    (hfin.subset Set.inter_subset_left)

/-! ### The bridge between two convex sets -/

/-- In a tree, let `a₁ ∈ X₁` and `a₂ ∈ X₂` be points of two convex sets at the least
distance between the two sets, and let that distance be positive.  Then every shortest
way from `X₁` to `X₂` passes through `a₁` and `a₂`. -/
theorem IsTree.dist_eq_of_isConvex_of_forall_le (hG : G.IsTree) {X₁ X₂ : Set V}
    (h₁ : G.IsConvex X₁) (h₂ : G.IsConvex X₂) {a₁ a₂ : V} (ha₁ : a₁ ∈ X₁) (ha₂ : a₂ ∈ X₂)
    (hpos : G.dist a₁ a₂ ≠ 0) (hmin : ∀ b₁ ∈ X₁, ∀ b₂ ∈ X₂, G.dist a₁ a₂ ≤ G.dist b₁ b₂)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ X₁) (hb₂ : b₂ ∈ X₂) :
    G.dist b₁ b₂ = G.dist b₁ a₁ + G.dist a₁ a₂ + G.dist a₂ b₂ := by
  have hconn := hG.isConnected
  -- `u` is the neighbour of `a₁` towards `a₂`; it is nearer to `X₂`, hence outside `X₁`
  have hne : a₁ ≠ a₂ := fun h => hpos (h ▸ dist_self)
  obtain ⟨u, ha₁u, hu⟩ := hconn.exists_adj_dist_add_one_eq hne
  have huX : u ∉ X₁ := fun huX => by
    have := hmin u huX a₂ ha₂
    omega
  -- `a₂` is the gate of `a₁` in `X₂`
  obtain ⟨g, hg, hgate⟩ := hG.exists_gate h₂ ⟨a₂, ha₂⟩ a₁
  obtain rfl : a₂ = g := by
    have h3 := hgate a₂ ha₂
    have h4 := hmin a₁ ha₁ g hg
    exact (hconn.dist_eq_zero_iff.mp (by omega)).symm
  -- so `b₂` is on the side of `u` of the edge `a₁ ~ u`
  have h5 := hgate b₂ hb₂
  have h6 := hconn.dist_triangle (u := u) (v := a₂) (w := b₂)
  have h7 := hG.dist_eq_add_one_or_of_adj ha₁u b₂
  have h8 : G.dist b₂ a₁ = G.dist b₂ u + 1 := by
    rw [dist_comm (u := b₂) (v := a₁), dist_comm (u := b₂) (v := u)]
    omega
  -- and `b₁` is on the side of `a₁`, by the side lemma; separation concludes
  have h9 := hG.dist_eq_dist_add_one_of_isConvex h₁ ha₁ huX ha₁u hb₁
  have h10 := hG.dist_eq_of_adj_of_sides ha₁u h8 h9
  rw [dist_comm (u := b₁) (v := b₂), dist_comm (u := b₁) (v := a₁), h10]
  rw [dist_comm (u := b₂) (v := u), dist_comm (u := a₂) (v := b₂)] at *
  omega

/-! ### Neighbours in a segment -/

/-- In a tree, the segment between the two ends of an edge is the edge. -/
theorem IsTree.segment_eq_pair (hG : G.IsTree) {a b : V} (h : G.Adj a b) :
    G.segment a b = {a, b} := by
  rw [hG.segment_eq_insert h (by simp [dist_eq_one_iff_adj.mpr h]),
    hG.isConnected.segment_self]

/-- In a tree, the points of the segment from `a` to `b` at a given distance `k ≤ dist a b`
from `a` form a one-point set. -/
theorem IsTree.exists_setOf_mem_segment_dist_eq (hG : G.IsTree) {a b : V} {k : ℕ}
    (hk : k ≤ G.dist a b) : ∃ x, {y | y ∈ G.segment a b ∧ G.dist a y = k} = {x} := by
  obtain ⟨x, hx, huniq⟩ := hG.existsUnique_mem_segment_dist_eq hk
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, huniq⟩⟩

/-- In a tree, two points `c`, `x` of the segment from `a` to `b` are adjacent exactly
when their distances from `a` differ by one. -/
theorem IsTree.adj_iff_of_mem_segment (hG : G.IsTree) {a b c x : V}
    (hc : c ∈ G.segment a b) (hx : x ∈ G.segment a b) :
    G.Adj c x ↔ G.dist a x + 1 = G.dist a c ∨ G.dist a x = G.dist a c + 1 := by
  constructor
  · intro h
    have := hG.dist_eq_add_one_or_of_adj h a
    rw [dist_comm (u := c) (v := a), dist_comm (u := x) (v := a)] at this
    omega
  · rintro (h | h)
    · have := hG.dist_add_dist_eq_of_mem_segment hx hc (by omega)
      rw [← dist_eq_one_iff_adj, dist_comm]
      omega
    · have := hG.dist_add_dist_eq_of_mem_segment hc hx (by omega)
      rw [← dist_eq_one_iff_adj]
      omega

/-- In a tree, a point `c` of the segment from `a` to `b` has one neighbour in the
segment towards each end different from `c`: two if `c` is an inner point, one if `c` is
an end and `a ≠ b`, none if `a = b`. -/
theorem IsTree.ncard_neighborSet_inter_segment (hG : G.IsTree) {a b c : V}
    (hc : c ∈ G.segment a b) [Decidable (c = a)] [Decidable (c = b)] :
    (G.neighborSet c ∩ G.segment a b).ncard =
      (if c = a then 0 else 1) + (if c = b then 0 else 1) := by
  have hconn := hG.isConnected
  have hc' := hc
  rw [mem_segment] at hc'
  -- the neighbours of `c` in the segment are its points one step nearer to `a` or to `b`
  have hEq : G.neighborSet c ∩ G.segment a b =
      {x | x ∈ G.segment a b ∧ G.dist a x + 1 = G.dist a c} ∪
        {x | x ∈ G.segment a b ∧ G.dist a x = G.dist a c + 1} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hcx, hx⟩
      rcases (hG.adj_iff_of_mem_segment hc hx).mp hcx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨(hG.adj_iff_of_mem_segment hc hx).mpr (Or.inl h), hx⟩
      · exact ⟨(hG.adj_iff_of_mem_segment hc hx).mpr (Or.inr h), hx⟩
  -- towards `a`: none if `c = a`, one otherwise
  have h1 : {x | x ∈ G.segment a b ∧ G.dist a x + 1 = G.dist a c}.ncard =
      if c = a then 0 else 1 := by
    split_ifs with hca
    · subst hca
      simp
    · have hpos : G.dist a c ≠ 0 := fun h0 => hca (hconn.dist_eq_zero_iff.mp h0).symm
      obtain ⟨x, hx⟩ := hG.exists_setOf_mem_segment_dist_eq (a := a) (b := b)
        (k := G.dist a c - 1) (by omega)
      have : {x | x ∈ G.segment a b ∧ G.dist a x + 1 = G.dist a c} = {x} := by
        rw [← hx]
        ext y
        simp only [Set.mem_setOf_eq]
        exact and_congr_right fun _ => by omega
      rw [this, Set.ncard_singleton]
  -- towards `b`: none if `c = b`, one otherwise
  have h2 : {x | x ∈ G.segment a b ∧ G.dist a x = G.dist a c + 1}.ncard =
      if c = b then 0 else 1 := by
    split_ifs with hcb
    · subst hcb
      have : {x | x ∈ G.segment a c ∧ G.dist a x = G.dist a c + 1} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y hy => ?_
        have h3 := hy.1
        have h4 := hy.2
        rw [mem_segment] at h3
        omega
      rw [this, Set.ncard_empty]
    · have hpos : G.dist c b ≠ 0 := fun h0 => hcb (hconn.dist_eq_zero_iff.mp h0)
      obtain ⟨x, hx⟩ := hG.exists_setOf_mem_segment_dist_eq (a := a) (b := b)
        (k := G.dist a c + 1) (by omega)
      rw [hx, Set.ncard_singleton]
  have hfin := hG.finite_segment a b
  rw [hEq, Set.ncard_union_eq ?_ (hfin.subset fun x hx => hx.1) (hfin.subset fun x hx => hx.1),
    h1, h2]
  exact Set.disjoint_left.mpr fun x hx hx' => by
    have := hx.2
    have := hx'.2
    omega

end SimpleGraph
