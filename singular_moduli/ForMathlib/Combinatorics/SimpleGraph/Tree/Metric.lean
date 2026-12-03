import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The metric of a tree: the neighbour towards a vertex, and separation by an edge

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: the
count of Theorem B of `proofs/q-3-0-1.md` takes place in a regular tree.

**Human-readable companion.** `proofs/infra-tree.md`: fact (M), statements (1), (2) and
the first paragraph of the proof of (4).

**This file proves** (all in the namespace `SimpleGraph`):

* `Connected.exists_adj_dist_add_one_eq` — (1), existence: in a connected graph a vertex
  `v ≠ u` has a neighbour `w` with `dist w u + 1 = dist v u`
* `IsTree.eq_of_adj_of_dist_add_one_eq` — (1), uniqueness: in a tree there is only one
  such neighbour, "the neighbour of `v` towards `u`"
* `IsTree.dist_eq_add_one_or_of_adj` — fact (M) with the moving vertex on the left: for
  adjacent `x`, `y`, the distances from `x` and from `y` to any `z` differ by exactly one
* `Connected.dist_add_one_eq_of_dist_add_dist_eq` — (4), first paragraph: if `y` is
  between `x` and `t`, a neighbour of `x` towards `y` is a neighbour of `x` towards `t`
* `IsTree.dist_eq_of_adj_of_sides` — (2), separation: for an edge `c ~ u`, a vertex `v`
  on the side of `u` and a vertex `t` on the side of `c`,
  `dist v t = dist v u + 1 + dist c t`

**Proof strategy.** Everything is done through the function `SimpleGraph.dist`, not
through walks.  Walks appear twice only: the second vertex of a shortest walk gives the
existence in (1), and Mathlib's uniqueness of paths in an acyclic graph
(`IsAcyclic.path_unique`) gives the uniqueness.  Separation is the double induction of
the companion — on `dist v u`, then on `dist c t` — in which every step is fact (M)
(`IsTree.dist_eq_dist_add_one_of_adj` in Mathlib), the triangle inequality, and (1).

**Convention.** "`w` is the neighbour of `v` towards `u`" is always spelled
`G.Adj v w` together with `G.dist w u + 1 = G.dist v u`: the vertex that moves is the
first argument of `dist`, the target the second.

TODO(upstream): `SimpleGraph.Connected.exists_adj_dist_add_one_eq` and
`SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq` — the next vertex on a geodesic and
its uniqueness in a tree; Mathlib has `IsTree.dist_eq_dist_add_one_of_adj` but no
statement about neighbours.
TODO(upstream): `SimpleGraph.IsTree.dist_eq_of_adj_of_sides` — removing an edge of a
tree separates it, in metric form.

**Status.** WP-N (N1) proved.  General graph theory; consumed by `Tree/Convex.lean`,
`Tree/Segment.lean`, `Tree/Regular.lean` and `QuadraticOrder/Extensions/Tree/`.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Statement (1): the neighbour towards a vertex -/

/-- **Statement (1) of `proofs/infra-tree.md`, existence.**  In a connected graph, a
vertex `v` different from `u` has a neighbour that is one step nearer to `u`: the second
vertex of a shortest walk from `v` to `u`. -/
theorem Connected.exists_adj_dist_add_one_eq (hG : G.Connected) {v u : V} (h : v ≠ u) :
    ∃ w, G.Adj v w ∧ G.dist w u + 1 = G.dist v u := by
  -- a walk `v = x₀, x₁, …, xₙ = u` with `n = dist v u`; take `w = x₁`
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v u
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne h
  refine ⟨p.snd, p.adj_snd hnil, ?_⟩
  -- the rest of the walk shows `dist w u ≤ n - 1`
  have h1 : G.dist p.snd u ≤ p.tail.length := dist_le p.tail
  have h2 : p.tail.length + 1 = p.length := Walk.length_tail_add_one hnil
  -- and `dist v u ≤ 1 + dist w u` is the triangle inequality
  have h3 := hG.dist_triangle (u := v) (v := p.snd) (w := u)
  have h4 : G.dist v p.snd = 1 := dist_eq_one_iff_adj.mpr (p.adj_snd hnil)
  omega

/-- **Statement (1) of `proofs/infra-tree.md`, uniqueness.**  In a tree, two neighbours
of `v` that are both one step nearer to `u` than `v` coincide: each of them is the
second vertex of the unique path from `v` to `u`. -/
theorem IsTree.eq_of_adj_of_dist_add_one_eq (hG : G.IsTree) {u v w w' : V}
    (hw : G.Adj v w) (hw' : G.Adj v w') (h : G.dist w u + 1 = G.dist v u)
    (h' : G.dist w' u + 1 = G.dist v u) : w = w' := by
  -- shortest walks `Q` from `w` and `Q'` from `w'` to `u`
  obtain ⟨q, hq⟩ := hG.isConnected.exists_walk_length_eq_dist w u
  obtain ⟨q', hq'⟩ := hG.isConnected.exists_walk_length_eq_dist w' u
  -- the edge `v w` followed by `Q` has length `dist v u`, so it is a path; same for `w'`
  have hp : (Walk.cons hw q).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_cons, hq, h])
  have hp' : (Walk.cons hw' q').IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_cons, hq', h'])
  -- a tree has one path from `v` to `u`; compare second vertices
  have key := congrArg (fun r : G.Path v u => r.1.snd)
    (hG.IsAcyclic.path_unique ⟨_, hp⟩ ⟨_, hp'⟩)
  simpa using key

/-! ### Fact (M) and betweenness -/

/-- **Fact (M) of `proofs/infra-tree.md`**, with the moving vertex as first argument of
`dist`: in a tree, the distances from two adjacent vertices `x`, `y` to a third vertex
`z` differ by exactly one.  This is Mathlib's `IsTree.dist_eq_dist_add_one_of_adj` with
the arguments of `dist` swapped. -/
theorem IsTree.dist_eq_add_one_or_of_adj (hG : G.IsTree) {x y : V} (h : G.Adj x y) (z : V) :
    G.dist x z = G.dist y z + 1 ∨ G.dist y z = G.dist x z + 1 := by
  rw [dist_comm (u := x) (v := z), dist_comm (u := y) (v := z)]
  exact hG.dist_eq_dist_add_one_of_adj z h

/-- **Statement (4) of `proofs/infra-tree.md`, first paragraph.**  In a connected graph,
if `y` lies between `x` and `t` (`dist x y + dist y t = dist x t`), then a neighbour `w`
of `x` that is one step nearer to `y` is also one step nearer to `t`. -/
theorem Connected.dist_add_one_eq_of_dist_add_dist_eq (hG : G.Connected) {x y t w : V}
    (hxyt : G.dist x y + G.dist y t = G.dist x t) (hw : G.Adj x w)
    (h : G.dist w y + 1 = G.dist x y) : G.dist w t + 1 = G.dist x t := by
  -- `dist w t ≤ dist w y + dist y t = dist x t - 1` and `dist x t ≤ 1 + dist w t`
  have h1 := hG.dist_triangle (u := w) (v := y) (w := t)
  have h2 := hG.dist_triangle (u := x) (v := w) (w := t)
  have h3 : G.dist x w = 1 := dist_eq_one_iff_adj.mpr hw
  omega

/-! ### Statement (2): separation by an edge -/

/-- **Statement (2) of `proofs/infra-tree.md` (separation).**  Let `c ~ u` be an edge of
a tree.  If `v` is on the side of `u` (`dist v c = dist v u + 1`) and `t` is on the side
of `c` (`dist t u = dist t c + 1`), then every shortest way from `v` to `t` crosses the
edge: `dist v t = dist v u + 1 + dist c t`. -/
theorem IsTree.dist_eq_of_adj_of_sides (hG : G.IsTree) {c u v t : V} (hcu : G.Adj c u)
    (hv : G.dist v c = G.dist v u + 1) (ht : G.dist t u = G.dist t c + 1) :
    G.dist v t = G.dist v u + 1 + G.dist c t := by
  have hconn := hG.isConnected
  have hcu1 : G.dist c u = 1 := dist_eq_one_iff_adj.mpr hcu
  -- outer induction on `k = dist v u`, for all `v` on the `u`-side and `t` on the `c`-side
  suffices H : ∀ k v, G.dist v u = k → G.dist v c = k + 1 →
      ∀ t, G.dist t u = G.dist t c + 1 → G.dist v t = k + 1 + G.dist c t from
    H _ v rfl hv t ht
  intro k
  induction k with
  | zero =>
    -- `k = 0`: `v = u`, and the claim is the hypothesis on `t`
    intro v hvu _ t ht
    obtain rfl : v = u := hconn.dist_eq_zero_iff.mp hvu
    rw [dist_comm (u := v) (v := t), ht, dist_comm (u := t) (v := c)]
    omega
  | succ k ih =>
    intro v hvu hvc
    -- `v'` is the neighbour of `v` towards `u`; it is on the `u`-side, at distance `k`
    have hne : v ≠ u := by rintro rfl; simp at hvu
    obtain ⟨v', hvv', hv'u⟩ := hconn.exists_adj_dist_add_one_eq hne
    have hv'c : G.dist v' c = k + 1 := by
      have h1 := hG.dist_eq_add_one_or_of_adj hvv' c
      have h2 := hconn.dist_triangle (u := v') (v := u) (w := c)
      rw [dist_comm (u := u) (v := c)] at h2
      omega
    -- the outer hypothesis `(*)` for `v'`
    have ih' := ih v' (by omega) hv'c
    -- inner induction on `j = dist c t`
    suffices H : ∀ j t, G.dist c t = j → G.dist t u = G.dist t c + 1 →
        G.dist v t = k + 1 + 1 + j from fun t ht => H _ t rfl ht
    intro j
    induction j with
    | zero =>
      -- `j = 0`: `t = c`, and `dist v c = k + 2` because `v` is on the `u`-side
      intro t hct _
      obtain rfl : c = t := hconn.dist_eq_zero_iff.mp hct
      omega
    | succ j ihj =>
      intro t hct ht
      -- `t'` is the neighbour of `t` towards `c`; it is on the `c`-side, at distance `j`
      have hne' : t ≠ c := by rintro rfl; simp at hct
      obtain ⟨t', htt', ht'c⟩ := hconn.exists_adj_dist_add_one_eq hne'
      have hct' : G.dist c t' = j := by
        rw [dist_comm (u := c) (v := t')]
        rw [dist_comm (u := c) (v := t)] at hct
        omega
      have ht'u : G.dist t' u = G.dist t' c + 1 := by
        have h1 := hG.dist_eq_add_one_or_of_adj htt' u
        have h2 := hconn.dist_triangle (u := t') (v := c) (w := u)
        omega
      -- inner hypothesis for `t'`, and `(*)` for `t'` and for `t`
      have hvt' : G.dist v t' = k + 1 + 1 + j := ihj t' hct' ht'u
      have hv't' : G.dist v' t' = k + 1 + j := by rw [ih' t' ht'u, hct']
      have hv't : G.dist v' t = k + 1 + (j + 1) := by rw [ih' t ht, hct]
      -- by (M), `dist v t` is `k + j + 3` or `k + j + 1`
      have h1 := hG.dist_eq_add_one_or_of_adj htt' v
      rw [dist_comm (u := t) (v := v), dist_comm (u := t') (v := v)] at h1
      rcases h1 with h1 | h1
      · omega
      · -- suppose `dist v t = k + j + 1`; let `q` be the neighbour of `v` towards `t`
        exfalso
        have hvt : G.dist v t = k + j + 1 := by omega
        have hne'' : v ≠ t := by rintro rfl; simp at hvt
        obtain ⟨q, hvq, hqt⟩ := hconn.exists_adj_dist_add_one_eq hne''
        -- (M) for `t ~ t'` and for `v ~ q` forces `dist q t' = k + j + 1`
        have h2 := hG.dist_eq_add_one_or_of_adj htt' q
        have h3 := hG.dist_eq_add_one_or_of_adj hvq t'
        rw [dist_comm (u := t) (v := q), dist_comm (u := t') (v := q)] at h2
        have hqt' : G.dist q t' + 1 = G.dist v t' := by omega
        -- so `q` and `v'` are both the neighbour of `v` towards `t'`: `q = v'`
        have hq : q = v' := hG.eq_of_adj_of_dist_add_one_eq hvq hvv' hqt' (by omega)
        subst hq
        -- but `dist v' t = k + j + 2` and `dist q t = k + j`
        omega

end SimpleGraph
