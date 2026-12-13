import ForMathlib.Combinatorics.SimpleGraph.Tree.Metric
import Mathlib.Data.Set.Card

/-!
# Convex sets of a tree, gates, and the distance to a set

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: the
loci of Definition 1 of `proofs/q-3-0-1.md` (a vertex, an edge, a line) and the unions
of two loci with the path joining them are convex sets of the tree, and the count of
Theorem B is organized by the nearest point of such a set.

**Human-readable companion.** `proofs/infra-tree.md`: the definition of a convex set,
the side lemma, statements (3), (4), (5) and the first two examples of (6).

**This file defines** (in the namespace `SimpleGraph`):

* `IsConvex G S` — for `c ≠ t` in `S`, some neighbour of `c` one step nearer to `t`
  lies in `S` (in a tree: the neighbour of `c` towards `t` lies in `S`)
* `distTo G A v` — the distance from `v` to the set `A`, an infimum in `ℕ`

**and proves:**

* `distTo_le`, `exists_mem_dist_eq_distTo`, `distTo_eq_zero_of_mem`,
  `Connected.distTo_eq_zero_iff`, `distTo_singleton`, `distTo_eq_add_distTo` — the
  distance to a set is attained, and is compatible with a shift of all distances
* `IsTree.mem_of_isConvex_of_adj` — convexity in a tree, with the uniqueness built in:
  every neighbour of `c ∈ S` one step nearer to some `t ∈ S` lies in `S`
* `IsTree.dist_eq_dist_add_one_of_isConvex` — the side lemma: seen from a neighbour
  `u ∉ S` of `c ∈ S`, every point of the convex set `S` is behind `c`
* `IsTree.exists_gate`, `Connected.eq_of_gate`, `IsTree.existsUnique_gate` — (3): every
  vertex `v` has exactly one gate in a nonempty convex set `S`, a point `c ∈ S` with
  `dist v s = dist v c + dist c s` for all `s ∈ S`
* `distTo_eq_dist_of_gate`, `distTo_eq_dist_add_distTo_of_gate` — (3), consequences:
  `distTo S v = dist v c` and `distTo A v = dist v c + distTo A c` for `A ⊆ S`
* `IsTree.mem_of_isConvex_of_dist_add_dist_eq` — (4): a convex set contains every
  vertex between two of its points
* `IsTree.isConvex_union` — (5): the union of two convex sets with a common point
* `isConvex_empty`, `isConvex_singleton`, `isConvex_pair`, `Connected.isConvex_univ` —
  (6): a vertex, the two ends of an edge

**Proof strategy.** As in the companion.  The gate is a point of `S` nearest to `v`;
if `v ∉ S`, its neighbour `u` towards `v` is outside `S`, the side lemma puts `S` on
the `c`-side of the edge `c ~ u`, and separation (`IsTree.dist_eq_of_adj_of_sides`)
gives the gate equation.  The union is by cases on whether `c` is the gate of `t` in
the first set.  The gate is never a function: statements quantify over a vertex `c`
with the gate equation, which is what the count needs.

**Convention.** `distTo G A v` is `0` when `A` is empty (`sInf ∅ = 0` in `ℕ`);
statements about it assume `A.Nonempty` where that matters.

TODO(upstream): `SimpleGraph.IsConvex` and gates in trees — Mathlib has no notion of a
geodesically convex set of vertices on the pin.

**Status.** WP-N (N1) proved.  General graph theory.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Definitions -/

/-- A set `S` of vertices is **convex** if, for any two distinct points `c`, `t` of `S`,
some neighbour of `c` that is one step nearer to `t` lies in `S`.  In a tree that
neighbour is unique (`IsTree.eq_of_adj_of_dist_add_one_eq`), so this says that the
neighbour of `c` towards `t` stays in `S`. -/
def IsConvex (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ c ∈ S, ∀ t ∈ S, c ≠ t → ∃ c' ∈ S, G.Adj c c' ∧ G.dist c' t + 1 = G.dist c t

/-- The distance from the vertex `v` to the set `A`: the least `dist v a`, `a ∈ A`.  It
is `0` when `A` is empty. -/
noncomputable def distTo (G : SimpleGraph V) (A : Set V) (v : V) : ℕ :=
  sInf ((fun a => G.dist v a) '' A)

/-! ### The distance to a set -/

/-- The distance to a set is at most the distance to any of its points. -/
theorem distTo_le {A : Set V} {a : V} (ha : a ∈ A) (v : V) : G.distTo A v ≤ G.dist v a :=
  Nat.sInf_le ⟨a, ha, rfl⟩

/-- The distance to a nonempty set is attained at one of its points. -/
theorem exists_mem_dist_eq_distTo {A : Set V} (hA : A.Nonempty) (v : V) :
    ∃ a ∈ A, G.dist v a = G.distTo A v :=
  Nat.sInf_mem (hA.image fun a => G.dist v a)

/-- A point of `A` is at distance `0` from `A`. -/
theorem distTo_eq_zero_of_mem {A : Set V} {v : V} (hv : v ∈ A) : G.distTo A v = 0 := by
  have h := distTo_le (G := G) hv v
  rwa [dist_self, Nat.le_zero] at h

/-- In a connected graph, the vertices at distance `0` from a nonempty set are its
points. -/
theorem Connected.distTo_eq_zero_iff (hG : G.Connected) {A : Set V} (hA : A.Nonempty)
    {v : V} : G.distTo A v = 0 ↔ v ∈ A := by
  refine ⟨fun h => ?_, distTo_eq_zero_of_mem⟩
  obtain ⟨a, ha, hav⟩ := G.exists_mem_dist_eq_distTo hA v
  rw [h, hG.dist_eq_zero_iff] at hav
  exact hav ▸ ha

/-- The distance to a one-point set is the distance to the point. -/
theorem distTo_singleton (a v : V) : G.distTo {a} v = G.dist v a := by
  simp [distTo]

/-- If every distance from `v` to a point of the nonempty set `A` is the distance from
`c` plus a constant `k`, then so is the distance to `A`. -/
theorem distTo_eq_add_distTo {A : Set V} (hA : A.Nonempty) {v c : V} {k : ℕ}
    (h : ∀ a ∈ A, G.dist v a = k + G.dist c a) : G.distTo A v = k + G.distTo A c := by
  apply le_antisymm
  · -- a point of `A` nearest to `c`
    obtain ⟨a, ha, hac⟩ := G.exists_mem_dist_eq_distTo hA c
    calc G.distTo A v ≤ G.dist v a := distTo_le ha v
      _ = k + G.distTo A c := by rw [h a ha, hac]
  · -- a point of `A` nearest to `v`
    obtain ⟨a, ha, hav⟩ := G.exists_mem_dist_eq_distTo hA v
    rw [← hav, h a ha]
    exact Nat.add_le_add_left (distTo_le ha c) k

/-- **Statement (3) of `proofs/infra-tree.md`, second consequence.**  If `c` satisfies
the gate equation of `v` in `S`, then for every nonempty `A ⊆ S` the distance from `v`
to `A` is `dist v c` plus the distance from `c` to `A`. -/
theorem distTo_eq_dist_add_distTo_of_gate {S A : Set V} (hAS : A ⊆ S) (hA : A.Nonempty)
    {v c : V} (h : ∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) :
    G.distTo A v = G.dist v c + G.distTo A c :=
  distTo_eq_add_distTo hA fun a ha => h a (hAS ha)

/-- **Statement (3) of `proofs/infra-tree.md`, first consequence.**  The distance from
`v` to `S` is the distance from `v` to its gate. -/
theorem distTo_eq_dist_of_gate {S : Set V} {v c : V} (hc : c ∈ S)
    (h : ∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) : G.distTo S v = G.dist v c := by
  rw [distTo_eq_dist_add_distTo_of_gate subset_rfl ⟨c, hc⟩ h, distTo_eq_zero_of_mem hc,
    add_zero]

/-! ### The side lemma and the gate (statement (3)) -/

/-- In a tree, convexity of `S` says that *the* neighbour of `c ∈ S` towards `t ∈ S` lies
in `S`: any neighbour `w` of `c` one step nearer to `t` is in `S`.  So the neighbours of
`c` in `S` are its neighbours towards the points of `S`. -/
theorem IsTree.mem_of_isConvex_of_adj (hG : G.IsTree) {S : Set V} (hS : G.IsConvex S)
    {c t w : V} (hc : c ∈ S) (ht : t ∈ S) (hcw : G.Adj c w)
    (h : G.dist w t + 1 = G.dist c t) : w ∈ S := by
  have hne : c ≠ t := by rintro rfl; simp at h
  -- convexity gives one such neighbour in `S`; by uniqueness it is `w`
  obtain ⟨c', hc', hcc', h'⟩ := hS c hc t ht hne
  exact hG.eq_of_adj_of_dist_add_one_eq hcw hcc' h h' ▸ hc'

/-- **Side lemma of `proofs/infra-tree.md`.**  Let `S` be a convex set of a tree, `c ∈ S`
and `u ∉ S` a neighbour of `c`.  Then every `s ∈ S` is on the side of `c` of the edge
`c ~ u`: `dist s u = dist s c + 1`. -/
theorem IsTree.dist_eq_dist_add_one_of_isConvex (hG : G.IsTree) {S : Set V}
    (hS : G.IsConvex S) {c u s : V} (hc : c ∈ S) (hu : u ∉ S) (hcu : G.Adj c u)
    (hs : s ∈ S) : G.dist s u = G.dist s c + 1 := by
  -- by (M) the alternative is `dist c s = dist u s + 1`
  rcases hG.dist_eq_add_one_or_of_adj hcu s with h | h
  · -- then `u` is the neighbour of `c` towards `s`, which lies in `S` by convexity
    exfalso
    have hne : c ≠ s := by rintro rfl; simp at h
    obtain ⟨c', hc', hcc', h'⟩ := hS c hc s hs hne
    exact hu (hG.eq_of_adj_of_dist_add_one_eq hcu hcc' h.symm h' ▸ hc')
  · rw [dist_comm (u := s) (v := u), dist_comm (u := s) (v := c)]
    exact h

/-- **Statement (3) of `proofs/infra-tree.md`, existence.**  In a tree, every vertex `v`
has a gate in a nonempty convex set `S`: a point `c ∈ S` through which all shortest ways
from `v` to `S` pass, `dist v s = dist v c + dist c s` for `s ∈ S`. -/
theorem IsTree.exists_gate (hG : G.IsTree) {S : Set V} (hS : G.IsConvex S)
    (hne : S.Nonempty) (v : V) :
    ∃ c ∈ S, ∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s := by
  have hconn := hG.isConnected
  -- choose `c ∈ S` with `dist v c` least
  obtain ⟨c, hc, hmin⟩ := G.exists_mem_dist_eq_distTo hne v
  refine ⟨c, hc, fun s hs => ?_⟩
  by_cases hcv : c = v
  · -- `v = c`: the equation is trivial
    subst hcv
    simp
  · -- `u`, the neighbour of `c` towards `v`, is nearer to `v`, hence outside `S`
    obtain ⟨u, hcu, hu⟩ := hconn.exists_adj_dist_add_one_eq hcv
    rw [dist_comm (u := u) (v := v), dist_comm (u := c) (v := v)] at hu
    have huS : u ∉ S := fun huS => by
      have := distTo_le (G := G) huS v
      omega
    -- `s` is on the `c`-side (side lemma), `v` on the `u`-side: separation applies
    have h1 := hG.dist_eq_dist_add_one_of_isConvex hS hc huS hcu hs
    have h2 := hG.dist_eq_of_adj_of_sides hcu (v := v) (t := s) hu.symm h1
    omega

/-- **Statement (3) of `proofs/infra-tree.md`, uniqueness.**  In a connected graph, two
points of `S` that both satisfy the gate equation of `v` coincide. -/
theorem Connected.eq_of_gate (hG : G.Connected) {S : Set V} {v c c' : V} (hc : c ∈ S)
    (hc' : c' ∈ S) (h : ∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s)
    (h' : ∀ s ∈ S, G.dist v s = G.dist v c' + G.dist c' s) : c = c' := by
  -- add the equation of `c` at `s = c'` and that of `c'` at `s = c`
  have h1 := h c' hc'
  have h2 := h' c hc
  rw [dist_comm (u := c') (v := c)] at h2
  exact hG.dist_eq_zero_iff.mp (by omega)

/-- **Statement (3) of `proofs/infra-tree.md` (the gate).**  In a tree, every vertex `v`
has exactly one gate in a nonempty convex set `S`. -/
theorem IsTree.existsUnique_gate (hG : G.IsTree) {S : Set V} (hS : G.IsConvex S)
    (hne : S.Nonempty) (v : V) :
    ∃! c, c ∈ S ∧ ∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s := by
  obtain ⟨c, hc, h⟩ := hG.exists_gate hS hne v
  exact ⟨c, ⟨hc, h⟩, fun c' ⟨hc', h'⟩ => hG.isConnected.eq_of_gate hc' hc h' h⟩

/-! ### Betweenness (statement (4)) and unions (statement (5)) -/

/-- **Statement (4) of `proofs/infra-tree.md`.**  A convex set of a tree that contains
`x` and `t` contains every vertex `y` between them, `dist x y + dist y t = dist x t`. -/
theorem IsTree.mem_of_isConvex_of_dist_add_dist_eq (hG : G.IsTree) {S : Set V}
    (hS : G.IsConvex S) {x y t : V} (hx : x ∈ S) (ht : t ∈ S)
    (h : G.dist x y + G.dist y t = G.dist x t) : y ∈ S := by
  have hconn := hG.isConnected
  -- induction on `dist x y`
  induction hn : G.dist x y generalizing x with
  | zero =>
    obtain rfl := hconn.dist_eq_zero_iff.mp hn
    exact hx
  | succ n ih =>
    have hxy : x ≠ y := by rintro rfl; simp at hn
    have hxt : x ≠ t := by
      rintro rfl
      rw [dist_self] at h
      omega
    -- the neighbour `w` of `x` towards `y` is the neighbour of `x` towards `t`
    obtain ⟨w, hxw, hw⟩ := hconn.exists_adj_dist_add_one_eq hxy
    have hwt := hconn.dist_add_one_eq_of_dist_add_dist_eq h hxw hw
    -- so `w ∈ S` by convexity; `y` is between `w` and `t`, one step nearer to `w`
    obtain ⟨c', hc', hxc', h'⟩ := hS x hx t ht hxt
    obtain rfl := hG.eq_of_adj_of_dist_add_one_eq hxw hxc' hwt h'
    exact ih hc' (by omega) (by omega)

/-- The case `c ∈ S₁`, `t ∈ S₂` of statement (5): by cases on whether `c` is the gate
`g` of `t` in `S₁`. -/
private theorem IsTree.isConvex_union_aux (hG : G.IsTree) {S₁ S₂ : Set V}
    (h₁ : G.IsConvex S₁) (h₂ : G.IsConvex S₂) {x₀ : V} (hx₁ : x₀ ∈ S₁) (hx₂ : x₀ ∈ S₂)
    {c t : V} (hc : c ∈ S₁) (ht : t ∈ S₂) (hct : c ≠ t) :
    ∃ c' ∈ S₁ ∪ S₂, G.Adj c c' ∧ G.dist c' t + 1 = G.dist c t := by
  have hconn := hG.isConnected
  obtain ⟨g, hg, hgate⟩ := hG.exists_gate h₁ ⟨x₀, hx₁⟩ t
  by_cases hcg : c = g
  · -- `c = g`: the gate equation at `x₀` puts `g` between `x₀` and `t`, so `g ∈ S₂`
    subst hcg
    have hb : G.dist x₀ c + G.dist c t = G.dist x₀ t := by
      have := hgate x₀ hx₁
      rw [dist_comm (u := x₀) (v := c), dist_comm (u := c) (v := t),
        dist_comm (u := x₀) (v := t)]
      omega
    have hc2 : c ∈ S₂ := hG.mem_of_isConvex_of_dist_add_dist_eq h₂ hx₂ ht hb
    obtain ⟨c', hc', h⟩ := h₂ c hc2 t ht hct
    exact ⟨c', Or.inr hc', h⟩
  · -- `c ≠ g`: the neighbour of `c` towards `g` is in `S₁`, and `g` is between `c`, `t`
    obtain ⟨c', hc', hcc', h⟩ := h₁ c hc g hg hcg
    have hb : G.dist c g + G.dist g t = G.dist c t := by
      have := hgate c hc
      rw [dist_comm (u := c) (v := g), dist_comm (u := g) (v := t),
        dist_comm (u := c) (v := t)]
      omega
    exact ⟨c', Or.inl hc', hcc', hconn.dist_add_one_eq_of_dist_add_dist_eq hb hcc' h⟩

/-- **Statement (5) of `proofs/infra-tree.md`.**  In a tree, the union of two convex
sets with a common point is convex. -/
theorem IsTree.isConvex_union (hG : G.IsTree) {S₁ S₂ : Set V} (h₁ : G.IsConvex S₁)
    (h₂ : G.IsConvex S₂) (h : (S₁ ∩ S₂).Nonempty) : G.IsConvex (S₁ ∪ S₂) := by
  obtain ⟨x₀, hx₁, hx₂⟩ := h
  rintro c (hc | hc) t (ht | ht) hct
  · -- both in `S₁`
    obtain ⟨c', hc', h⟩ := h₁ c hc t ht hct
    exact ⟨c', Or.inl hc', h⟩
  · exact hG.isConvex_union_aux h₁ h₂ hx₁ hx₂ hc ht hct
  · -- the symmetric case
    obtain ⟨c', hc', h⟩ := hG.isConvex_union_aux h₂ h₁ hx₂ hx₁ hc ht hct
    exact ⟨c', hc'.symm, h⟩
  · -- both in `S₂`
    obtain ⟨c', hc', h⟩ := h₂ c hc t ht hct
    exact ⟨c', Or.inr hc', h⟩

/-! ### Examples (statement (6)) -/

/-- The empty set is convex. -/
theorem isConvex_empty : G.IsConvex ∅ := fun _ hc => absurd hc (Set.notMem_empty _)

/-- **Statement (6) of `proofs/infra-tree.md`.**  A single vertex is convex. -/
theorem isConvex_singleton (a : V) : G.IsConvex {a} := by
  rintro c rfl t rfl hct
  exact absurd rfl hct

/-- **Statement (6) of `proofs/infra-tree.md`.**  The two ends of an edge form a convex
set. -/
theorem isConvex_pair {a b : V} (h : G.Adj a b) : G.IsConvex {a, b} := by
  have hab : G.dist a b = 1 := dist_eq_one_iff_adj.mpr h
  rintro c (rfl | rfl) t (rfl | rfl) hct
  · exact absurd rfl hct
  · exact ⟨t, by simp, h, by simp [hab]⟩
  · exact ⟨t, by simp, h.symm, by simp [dist_comm (u := c) (v := t), hab]⟩
  · exact absurd rfl hct

/-- In a connected graph the set of all vertices is convex. -/
theorem Connected.isConvex_univ (hG : G.Connected) : G.IsConvex Set.univ :=
  fun _ _ _ _ hct =>
    let ⟨w, hw, h⟩ := hG.exists_adj_dist_add_one_eq hct
    ⟨w, Set.mem_univ w, hw, h⟩

end SimpleGraph
