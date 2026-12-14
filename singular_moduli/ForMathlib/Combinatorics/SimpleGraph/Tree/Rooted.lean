import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A graph given by a parent map is a tree

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: the
way a concrete tree is produced for Theorem B of `proofs/q-3-0-1.md`.

**Human-readable companion.** `proofs/infra-lattice-tree.md`, statement (1).

**This file defines** (in the namespace `SimpleGraph`):

* `ofParent level parent h` — the graph on `V` in which `v ~ w` when `w` is the parent
  of `v` and `v` is not of level `0`, or the other way round
* `IsRooted G level parent root` — `G` is such a graph: the level drops by one under the
  parent map, `root` is the only vertex of level `0`, and adjacency is as above

**and proves**, for `h : G.IsRooted level parent root`:

* `isRooted_ofParent` — `ofParent level parent _` is rooted
* `IsRooted.level_eq_or_of_adj`, `IsRooted.eq_parent_of_adj_of_level_le` — fact (P):
  adjacent vertices have levels differing by one, and the lower one is the parent of the
  other
* `IsRooted.exists_walk_length_eq_level`, `IsRooted.connected`
* `IsRooted.level_le_add_length`, `IsRooted.dist_root` — (1)(b): `dist root v = level v`
* `IsRooted.isAcyclic`, `IsRooted.isTree` — (1)(a)
* `IsRooted.neighborSet_eq`, `IsRooted.ncard_neighborSet` — (1)(c): the neighbours of
  `v` are its parent (if `level v ≠ 0`) and its children, so there are
  `[level v ≠ 0] + #children` of them

**Proof strategy.** As in the companion.  The walk `v, parent v, parent (parent v), …`
gives connectedness and `dist root v ≤ level v`; the level changes by one along an edge,
which gives the other inequality.  For acyclicity a cycle is rotated
(`Walk.IsCycle.rotate`) to start at one of its vertices of greatest level; its second and
its last-but-one vertex are then both the parent of the first, against
`Walk.IsCycle.snd_ne_penultimate`.

TODO(upstream): `SimpleGraph.IsRooted.isTree` — a graph defined by a parent map on
levels is a tree; Mathlib has no construction of infinite trees from such data.

**Status.** WP-N (N5) proved.  General graph theory; consumed by
`QuadraticOrder/Extensions/LatticeTree/`.
-/

namespace SimpleGraph

variable {V : Type*}

/-! ### The graph of a parent map -/

/-- The **graph of a parent map**: `v` and `w` are adjacent when `v` is not of level `0`
and `w` is its parent, or the other way round.  The hypothesis that the level drops by
one under the parent map makes the relation irreflexive. -/
def ofParent (level : V → ℕ) (parent : V → V)
    (h : ∀ v, level v ≠ 0 → level (parent v) + 1 = level v) : SimpleGraph V where
  Adj v w := (level v ≠ 0 ∧ parent v = w) ∨ (level w ≠ 0 ∧ parent w = v)
  symm _ _ := Or.symm
  loopless := ⟨fun v hv => by
    -- a vertex is not its own parent: the levels differ
    have key : level v ≠ 0 ∧ parent v = v := hv.elim id id
    have := h v key.1
    rw [key.2] at this
    omega⟩

/-- `G.IsRooted level parent root`: the graph `G` is **given by the parent map** `parent`
(statement (1) of `proofs/infra-lattice-tree.md`).  The level drops by one under
`parent` on the vertices of positive level, `root` is the only vertex of level `0`, and
two vertices are adjacent exactly when one of them has positive level and the other is
its parent.  The value of `parent` on the root plays no role. -/
structure IsRooted (G : SimpleGraph V) (level : V → ℕ) (parent : V → V) (root : V) :
    Prop where
  /-- The root has level `0`. -/
  level_root : level root = 0
  /-- The root is the only vertex of level `0`. -/
  eq_root : ∀ v, level v = 0 → v = root
  /-- The level drops by one under the parent map. -/
  level_parent : ∀ v, level v ≠ 0 → level (parent v) + 1 = level v
  /-- Adjacency: one of the two vertices is the parent of the other. -/
  adj_iff : ∀ v w, G.Adj v w ↔ (level v ≠ 0 ∧ parent v = w) ∨ (level w ≠ 0 ∧ parent w = v)

/-- The graph `ofParent level parent h` is given by the parent map `parent`, as soon as
`root` is the only vertex of level `0`. -/
theorem isRooted_ofParent {level : V → ℕ} {parent : V → V} {root : V}
    (h : ∀ v, level v ≠ 0 → level (parent v) + 1 = level v) (hroot : level root = 0)
    (huniq : ∀ v, level v = 0 → v = root) :
    (ofParent level parent h).IsRooted level parent root :=
  ⟨hroot, huniq, h, fun _ _ => Iff.rfl⟩

namespace IsRooted

variable {G : SimpleGraph V} {level : V → ℕ} {parent : V → V} {root : V}

/-! ### Fact (P): levels along an edge -/

/-- A vertex of positive level is adjacent to its parent. -/
theorem adj_parent (h : G.IsRooted level parent root) {v : V} (hv : level v ≠ 0) :
    G.Adj v (parent v) :=
  (h.adj_iff _ _).mpr (Or.inl ⟨hv, rfl⟩)

/-- **Fact (P) of `proofs/infra-lattice-tree.md`, first half.**  The levels of two
adjacent vertices differ by exactly one. -/
theorem level_eq_or_of_adj (h : G.IsRooted level parent root) {v w : V} (hvw : G.Adj v w) :
    level v = level w + 1 ∨ level w = level v + 1 := by
  rcases (h.adj_iff v w).mp hvw with ⟨hv, rfl⟩ | ⟨hw, rfl⟩
  · exact Or.inl (h.level_parent v hv).symm
  · exact Or.inr (h.level_parent w hw).symm

/-- **Fact (P) of `proofs/infra-lattice-tree.md`.**  A neighbour of `v` whose level is
not greater than that of `v` is the parent of `v`. -/
theorem eq_parent_of_adj_of_level_le (h : G.IsRooted level parent root) {v w : V}
    (hvw : G.Adj v w) (hle : level w ≤ level v) : w = parent v := by
  rcases (h.adj_iff v w).mp hvw with ⟨-, rfl⟩ | ⟨hw, rfl⟩
  · rfl
  · -- `v` is the parent of `w`: then `level w = level v + 1`
    have := h.level_parent w hw
    omega

/-! ### (1)(a), (1)(b): connectedness, the distance to the root, acyclicity -/

/-- From every vertex `v` there is a walk of length `level v` to the root: the walk
`v, parent v, parent (parent v), …`. -/
theorem exists_walk_length_eq_level (h : G.IsRooted level parent root) (v : V) :
    ∃ q : G.Walk v root, q.length = level v := by
  -- induction on the level
  suffices H : ∀ n v, level v = n → ∃ q : G.Walk v root, q.length = n from H _ v rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    obtain rfl := h.eq_root v hv
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hv0 : level v ≠ 0 := by omega
    obtain ⟨q, hq⟩ := ih (parent v) (by have := h.level_parent v hv0; omega)
    exact ⟨.cons (h.adj_parent hv0) q, by rw [Walk.length_cons, hq]⟩

/-- A graph given by a parent map is connected. -/
theorem connected (h : G.IsRooted level parent root) : G.Connected :=
  (connected_iff_exists_forall_reachable G).mpr
    ⟨root, fun v => ((h.exists_walk_length_eq_level v).choose.reachable).symm⟩

/-- Along a walk the level grows by at most one at each step. -/
theorem level_le_add_length (h : G.IsRooted level parent root) {u v : V} (q : G.Walk u v) :
    level v ≤ level u + q.length := by
  induction q with
  | nil => simp
  | cons hadj q ih =>
    have := h.level_eq_or_of_adj hadj
    rw [Walk.length_cons]
    omega

/-- **Statement (1)(b) of `proofs/infra-lattice-tree.md`.**  In a graph given by a parent
map, the distance from the root to a vertex is the level of the vertex. -/
theorem dist_root (h : G.IsRooted level parent root) (v : V) : G.dist root v = level v := by
  apply le_antisymm
  · -- the walk through the ancestors of `v`
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_level v
    rw [dist_comm, ← hq]
    exact dist_le q
  · -- a shortest walk from the root climbs at most one level at each step
    obtain ⟨q, hq⟩ := h.connected.exists_walk_length_eq_dist root v
    have := h.level_le_add_length q
    rw [h.level_root] at this
    omega

/-- A graph given by a parent map has no cycle: at a vertex of greatest level of a
cycle, both neighbours on the cycle would be the parent of that vertex. -/
theorem isAcyclic (h : G.IsRooted level parent root) : G.IsAcyclic := by
  classical
  intro v c hc
  -- a vertex `x` of the cycle of greatest level
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image {y | y ∈ c.support} level
    (List.finite_toSet c.support) ⟨v, c.start_mem_support⟩
  -- rotate the cycle so that it starts at `x`; its vertices are those of `c`
  have hc' := hc.rotate hx
  have hnil := hc'.not_nil
  have hmem : ∀ i, (c.rotate hx).getVert i ∈ c.support := fun i =>
    (c.mem_support_rotate_iff hx).mp ((c.rotate hx).getVert_mem_support i)
  -- by (P) the second and the last-but-one vertex are both the parent of `x`
  have h1 := h.eq_parent_of_adj_of_level_le ((c.rotate hx).adj_snd hnil) (hmax _ (hmem 1))
  have h2 := h.eq_parent_of_adj_of_level_le ((c.rotate hx).adj_penultimate hnil).symm
    (hmax _ (hmem _))
  -- in a cycle these two vertices are distinct
  exact hc'.snd_ne_penultimate (h1.trans h2.symm)

/-- **Statement (1)(a) of `proofs/infra-lattice-tree.md`.**  A graph given by a parent
map is a tree. -/
theorem isTree (h : G.IsRooted level parent root) : G.IsTree :=
  ⟨h.connected, h.isAcyclic⟩

/-! ### (1)(c): the neighbours of a vertex -/

/-- **Statement (1)(c) of `proofs/infra-lattice-tree.md`.**  The neighbours of `v` are
its parent, if `v` has positive level, and its children. -/
theorem neighborSet_eq (h : G.IsRooted level parent root) (v : V) :
    G.neighborSet v =
      {w | level v ≠ 0 ∧ parent v = w} ∪ {w | level w ≠ 0 ∧ parent w = v} := by
  ext w
  exact h.adj_iff v w

/-- **Statement (1)(c) of `proofs/infra-lattice-tree.md`, the count.**  A vertex with
finitely many children has one neighbour more than it has children, except the root,
which has as many. -/
theorem ncard_neighborSet (h : G.IsRooted level parent root) {v : V}
    (hfin : {w | level w ≠ 0 ∧ parent w = v}.Finite) :
    (G.neighborSet v).ncard =
      (if level v = 0 then 0 else 1) + {w | level w ≠ 0 ∧ parent w = v}.ncard := by
  rw [h.neighborSet_eq]
  -- the parent is not a child: the levels are `level v - 1` and `level v + 1`
  have hdisj :
      Disjoint {w | level v ≠ 0 ∧ parent v = w} {w | level w ≠ 0 ∧ parent w = v} := by
    rw [Set.disjoint_left]
    rintro w ⟨hv, rfl⟩ ⟨hw, hw'⟩
    have h1 := h.level_parent v hv
    have h2 := h.level_parent _ hw
    rw [hw'] at h2
    omega
  have hfin' : {w | level v ≠ 0 ∧ parent v = w}.Finite :=
    (Set.finite_singleton (parent v)).subset fun w hw => hw.2.symm
  rw [Set.ncard_union_eq hdisj hfin' hfin]
  congr 1
  -- the first set is empty for the root and `{parent v}` otherwise
  split_ifs with hv
  · have : {w | level v ≠ 0 ∧ parent v = w} = ∅ := by
      ext w
      simp [hv]
    rw [this, Set.ncard_empty]
  · have : {w | level v ≠ 0 ∧ parent v = w} = {parent v} := by
      ext w
      simp [hv, eq_comm]
    rw [this, Set.ncard_singleton]

end IsRooted

end SimpleGraph
