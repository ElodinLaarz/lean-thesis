import ForMathlib.Combinatorics.SimpleGraph.Tree.Convex
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting in a regular tree: branches and the fibres of the gate map

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: the
two counts behind the function `sphere` of `QuadraticOrder/Extensions/LocalFactor.lean`,
in any tree in which every vertex has `p + 1` neighbours.

**Human-readable companion.** `proofs/infra-tree.md`, statements (7) and (8).

**This file proves** (in the namespace `SimpleGraph`, except the first):

* `Set.Finite.ncard_biUnion_of_ncard_eq` — a disjoint union, over a finite set `t`, of
  sets with `n` elements each has `t.ncard * n` elements
* `IsTree.ncard_setOf_adj_dist_eq_add_one` — (7), the count of neighbours: a vertex
  `v ≠ c` with `p + 1` neighbours has exactly `p` neighbours one step farther from `c`
* `IsTree.finite_branch`, `IsTree.ncard_branch` — (7): for an edge `c ~ u`, the set
  `{v | dist v u = k ∧ dist v c = k + 1}` is finite with `p ^ k` elements
* `Connected.gateFibre_zero` — (8) at height `0`: the only vertex at distance `0` from
  `c` is `c`
* `IsTree.finite_gateFibre`, `IsTree.ncard_gateFibre_succ` — (8): for a convex set `S`
  and `c ∈ S` with `k` neighbours in `S`, the vertices with gate `c` at distance `h + 1`
  from `c` form a finite set with `(p + 1 - k) * p ^ h` elements

**Proof strategy.** As in the companion.  The level `k + 1` of a branch is the disjoint
union, over the vertices `v'` of level `k`, of the neighbours of `v'` one step farther
from `c`; the fibre of the gate map at height `h + 1` is the disjoint union, over the
neighbours `u ∉ S` of `c`, of the levels `h` of the branches at `c ~ u`.  Disjointness
is in both cases the uniqueness of the neighbour towards a vertex, and the fibre uses
the side lemma and separation.  The form of (8) with `sphere`, for every height, is
`QuadraticOrder.ncard_gateFibre`.

**Regularity** is the hypothesis `∀ v, (G.neighborSet v).ncard = p + 1`; it implies that
neighbour sets are finite, since `Set.ncard` of an infinite set is `0`.  No hypothesis
on `p` is needed: for `p = 0` the statements hold with `0 ^ 0 = 1`.

TODO(upstream): `Set.Finite.ncard_biUnion_of_ncard_eq` — the constant-fibre form of
`Set.Finite.ncard_biUnion`.

**Status.** WP-N (N2) proved.  General graph theory.
-/

/-- A disjoint union, indexed by a finite set `t`, of finite sets with `n` elements each
has `t.ncard * n` elements. -/
theorem Set.Finite.ncard_biUnion_of_ncard_eq {ι α : Type*} {t : Set ι} (ht : t.Finite)
    {s : ι → Set α} {n : ℕ} (hs : ∀ i ∈ t, (s i).Finite) (hn : ∀ i ∈ t, (s i).ncard = n)
    (h : t.PairwiseDisjoint s) : (⋃ i ∈ t, s i).ncard = t.ncard * n := by
  rw [ht.ncard_biUnion hs h, finsum_mem_congr rfl hn, finsum_mem_eq_finite_toFinset_sum _ ht,
    Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card t ht]

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-! ### Statement (7): branches -/

/-- **Statement (7) of `proofs/infra-tree.md`, the count of neighbours.**  In a tree, a
vertex `v ≠ c` with `p + 1` neighbours has exactly `p` neighbours that are one step
farther from `c`: all but its neighbour towards `c`. -/
theorem IsTree.ncard_setOf_adj_dist_eq_add_one (hG : G.IsTree) {v c : V}
    (hv : (G.neighborSet v).ncard = p + 1) (hvc : v ≠ c) :
    {w | G.Adj v w ∧ G.dist w c = G.dist v c + 1}.ncard = p := by
  -- `w₀` is the neighbour of `v` towards `c`
  obtain ⟨w₀, hvw₀, hw₀⟩ := hG.isConnected.exists_adj_dist_add_one_eq hvc
  have hfin : (G.neighborSet v).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hTfin : {w | G.Adj v w ∧ G.dist w c = G.dist v c + 1}.Finite :=
    hfin.subset fun w hw => hw.1
  have hnot : w₀ ∉ {w | G.Adj v w ∧ G.dist w c = G.dist v c + 1} := fun h => by
    have := h.2
    omega
  -- by (M) and uniqueness, the neighbours of `v` are `w₀` and the set to be counted
  have heq : G.neighborSet v =
      insert w₀ {w | G.Adj v w ∧ G.dist w c = G.dist v c + 1} := by
    ext w
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_setOf_eq]
    constructor
    · intro hvw
      rcases hG.dist_eq_add_one_or_of_adj hvw c with h | h
      · exact Or.inl (hG.eq_of_adj_of_dist_add_one_eq hvw hvw₀ h.symm hw₀)
      · exact Or.inr ⟨hvw, h⟩
    · rintro (rfl | h)
      · exact hvw₀
      · exact h.1
  rw [heq, Set.ncard_insert_of_notMem hnot hTfin] at hv
  omega

/-- Statement (7): finiteness and cardinality of a level of a branch, by induction on
the level. -/
private theorem IsTree.branch_aux (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) {c u : V} (hcu : G.Adj c u) (k : ℕ) :
    {v | G.dist v u = k ∧ G.dist v c = k + 1}.Finite ∧
      {v | G.dist v u = k ∧ G.dist v c = k + 1}.ncard = p ^ k := by
  have hconn := hG.isConnected
  have hcu1 : G.dist c u = 1 := dist_eq_one_iff_adj.mpr hcu
  induction k with
  | zero =>
    -- `B₀ = {u}`
    have h0 : {v | G.dist v u = 0 ∧ G.dist v c = 0 + 1} = {u} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hconn.dist_eq_zero_iff]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, by rw [dist_comm, hcu1]⟩
    rw [h0]
    simp
  | succ k ih =>
    obtain ⟨hfin, hcard⟩ := ih
    -- `B_{k+1}` is the union over `v' ∈ B_k` of the neighbours of `v'` farther from `c`
    have hEq : {v | G.dist v u = k + 1 ∧ G.dist v c = k + 1 + 1} =
        ⋃ v' ∈ {v | G.dist v u = k ∧ G.dist v c = k + 1},
          {v | G.Adj v' v ∧ G.dist v c = G.dist v' c + 1} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · -- `v ∈ B_{k+1}`: its neighbour `v'` towards `u` is in `B_k`
        rintro ⟨hvu, hvc⟩
        have hne : v ≠ u := by rintro rfl; simp at hvu
        obtain ⟨v', hvv', hv'u⟩ := hconn.exists_adj_dist_add_one_eq hne
        have h1 := hG.dist_eq_add_one_or_of_adj hvv' c
        have h2 := hconn.dist_triangle (u := v') (v := u) (w := c)
        rw [dist_comm (u := u) (v := c)] at h2
        exact ⟨v', ⟨by omega, by omega⟩, hvv'.symm, by omega⟩
      · -- `v' ∈ B_k`, `v ~ v'` farther from `c`: then `dist v u = k + 1`
        rintro ⟨v', ⟨hv'u, hv'c⟩, hv'v, hvc⟩
        have h1 := hG.dist_eq_add_one_or_of_adj hv'v u
        have h2 := hconn.dist_triangle (u := v) (v := u) (w := c)
        rw [dist_comm (u := u) (v := c)] at h2
        exact ⟨by omega, by omega⟩
    -- each piece is finite with `p` elements, by the count of neighbours
    have hfib : ∀ v' ∈ {v | G.dist v u = k ∧ G.dist v c = k + 1},
        {v | G.Adj v' v ∧ G.dist v c = G.dist v' c + 1}.Finite := fun v' _ =>
      (Set.finite_of_ncard_ne_zero (s := G.neighborSet v') (by rw [hreg]; omega)).subset
        fun w hw => hw.1
    have hcardfib : ∀ v' ∈ {v | G.dist v u = k ∧ G.dist v c = k + 1},
        {v | G.Adj v' v ∧ G.dist v c = G.dist v' c + 1}.ncard = p := fun v' hv' =>
      hG.ncard_setOf_adj_dist_eq_add_one (hreg v') (by
        rintro rfl
        have := hv'.2
        simp at this)
    -- the pieces are disjoint: `v'` is the neighbour of `v` towards `c`
    have hdisj : {v | G.dist v u = k ∧ G.dist v c = k + 1}.PairwiseDisjoint
        fun v' => {v | G.Adj v' v ∧ G.dist v c = G.dist v' c + 1} := by
      intro v' hv' v'' hv'' hne
      refine Set.disjoint_left.mpr fun v h' h'' => hne ?_
      exact hG.eq_of_adj_of_dist_add_one_eq (u := c) h'.1.symm h''.1.symm h'.2.symm
        h''.2.symm
    rw [hEq]
    refine ⟨hfin.biUnion hfib, ?_⟩
    rw [hfin.ncard_biUnion_of_ncard_eq hfib hcardfib hdisj, hcard, pow_succ]

/-- **Statement (7) of `proofs/infra-tree.md`, finiteness.**  In a tree whose vertices
all have `p + 1` neighbours, each level of the branch at an edge `c ~ u` pointing away
from `c` is finite. -/
theorem IsTree.finite_branch (hG : G.IsTree) (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {c u : V} (hcu : G.Adj c u) (k : ℕ) :
    {v | G.dist v u = k ∧ G.dist v c = k + 1}.Finite :=
  (hG.branch_aux hreg hcu k).1

/-- **Statement (7) of `proofs/infra-tree.md` (branches).**  In a tree whose vertices all
have `p + 1` neighbours, the branch at an edge `c ~ u` pointing away from `c` has `p ^ k`
vertices at distance `k` from `u`. -/
theorem IsTree.ncard_branch (hG : G.IsTree) (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {c u : V} (hcu : G.Adj c u) (k : ℕ) :
    {v | G.dist v u = k ∧ G.dist v c = k + 1}.ncard = p ^ k :=
  (hG.branch_aux hreg hcu k).2

/-! ### Statement (8): the fibres of the gate map -/

/-- **Statement (8) of `proofs/infra-tree.md` at height `0`.**  The only vertex with gate
`c` at distance `0` from `c` is `c` itself. -/
theorem Connected.gateFibre_zero (hG : G.Connected) (S : Set V) (c : V) :
    {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = 0} = {c} := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · exact fun h => hG.dist_eq_zero_iff.mp h.2
  · rintro rfl
    simp

/-- Statement (8) at height `h + 1`: finiteness and cardinality. -/
private theorem IsTree.gateFibre_succ_aux (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) {S : Set V} (hS : G.IsConvex S) {c : V}
    (hc : c ∈ S) (h : ℕ) :
    {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = h + 1}.Finite ∧
      {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = h + 1}.ncard =
        (p + 1 - (G.neighborSet c ∩ S).ncard) * p ^ h := by
  have hconn := hG.isConnected
  -- `c` has `p + 1 - k` neighbours outside `S`
  have hNfin : (G.neighborSet c).Finite := Set.finite_of_ncard_ne_zero (by rw [hreg]; omega)
  have hUfin : (G.neighborSet c \ S).Finite := hNfin.diff
  have hU : (G.neighborSet c \ S).ncard = p + 1 - (G.neighborSet c ∩ S).ncard := by
    have := Set.ncard_inter_add_ncard_diff_eq_ncard (G.neighborSet c) S hNfin
    rw [hreg] at this
    omega
  -- the fibre is the union, over these neighbours `u`, of level `h` of the branch at `u`
  have hEq : {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = h + 1} =
      ⋃ u ∈ G.neighborSet c \ S, {v | G.dist v u = h ∧ G.dist v c = h + 1} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Set.mem_diff, mem_neighborSet]
    constructor
    · -- `u`, the neighbour of `c` towards `v`, is not in `S` by the gate equation
      rintro ⟨hgate, hvc⟩
      have hne : c ≠ v := by rintro rfl; simp at hvc
      obtain ⟨u, hcu, hu⟩ := hconn.exists_adj_dist_add_one_eq hne
      rw [dist_comm (u := u) (v := v), dist_comm (u := c) (v := v)] at hu
      refine ⟨u, ⟨hcu, fun huS => ?_⟩, by omega, hvc⟩
      have := hgate u huS
      omega
    · -- conversely: side lemma for `s ∈ S`, then separation at the edge `c ~ u`
      rintro ⟨u, ⟨hcu, huS⟩, hvu, hvc⟩
      refine ⟨fun s hs => ?_, hvc⟩
      have h1 := hG.dist_eq_dist_add_one_of_isConvex hS hc huS hcu hs
      have h2 := hG.dist_eq_of_adj_of_sides hcu (v := v) (t := s) (by omega) h1
      omega
  -- each piece is finite with `p ^ h` elements, by statement (7)
  have hfib : ∀ u ∈ G.neighborSet c \ S,
      {v | G.dist v u = h ∧ G.dist v c = h + 1}.Finite :=
    fun u hu => hG.finite_branch hreg hu.1 h
  have hcardfib : ∀ u ∈ G.neighborSet c \ S,
      {v | G.dist v u = h ∧ G.dist v c = h + 1}.ncard = p ^ h :=
    fun u hu => hG.ncard_branch hreg hu.1 h
  -- the pieces are disjoint: `u` is the neighbour of `c` towards `v`
  have hdisj : (G.neighborSet c \ S).PairwiseDisjoint
      fun u => {v | G.dist v u = h ∧ G.dist v c = h + 1} := by
    intro u hu u' hu' hne
    refine Set.disjoint_left.mpr fun v h' h'' => hne ?_
    refine hG.eq_of_adj_of_dist_add_one_eq (u := v) hu.1 hu'.1 ?_ ?_
    · rw [dist_comm (u := u) (v := v), dist_comm (u := c) (v := v), h'.1, h'.2]
    · rw [dist_comm (u := u') (v := v), dist_comm (u := c) (v := v), h''.1, h''.2]
  rw [hEq]
  exact ⟨hUfin.biUnion hfib, by rw [hUfin.ncard_biUnion_of_ncard_eq hfib hcardfib hdisj, hU]⟩

/-- **Statement (8) of `proofs/infra-tree.md`, finiteness.**  In a tree whose vertices
all have `p + 1` neighbours, the vertices with gate `c` in a convex set `S` and at a
given distance `h` from `c` form a finite set. -/
theorem IsTree.finite_gateFibre (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) {S : Set V} (hS : G.IsConvex S) {c : V}
    (hc : c ∈ S) (h : ℕ) :
    {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = h}.Finite := by
  cases h with
  | zero =>
    rw [hG.isConnected.gateFibre_zero]
    exact Set.finite_singleton c
  | succ h => exact (hG.gateFibre_succ_aux hreg hS hc h).1

/-- **Statement (8) of `proofs/infra-tree.md` at height `h + 1`.**  In a tree whose
vertices all have `p + 1` neighbours, let `S` be convex and `c ∈ S` have `k` neighbours
in `S`.  The vertices with gate `c` at distance `h + 1` from `c` number
`(p + 1 - k) * p ^ h`. -/
theorem IsTree.ncard_gateFibre_succ (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) {S : Set V} (hS : G.IsConvex S) {c : V}
    (hc : c ∈ S) (h : ℕ) :
    {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = h + 1}.ncard =
      (p + 1 - (G.neighborSet c ∩ S).ncard) * p ^ h :=
  (hG.gateFibre_succ_aux hreg hS hc h).2

end SimpleGraph
