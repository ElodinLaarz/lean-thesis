import QuadraticOrder.Extensions.Tree.LocusCriterion

/-!
# The potential lemma: a height function on a tree and its top level

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The step of `proofs/thm-tree-dictionary.md` that turns the behaviour of the height of a
matrix at one vertex and its neighbours into the locus of Theorem 2 there.

**Human-readable companion.** `proofs/infra-tree-potential.md`, statement (4).

**This file proves** (in the namespace `QuadraticOrder`), for a function `h : V → ℤ` on
the vertices of a graph `G` and `w : ℤ`, with `A = {v | h v = w}`, under the hypotheses
(a) `h v ≤ w` for all `v`, and (b) a vertex `v` with `h v < w` has a neighbour of height
`h v + 1`, all its other neighbours having height `h v - 1`:

* `le_add_dist_of_forall_adj_le` — Step 1, the general fact: a function that increases
  by at most one along every edge of a connected graph has `h u ≤ h v + dist v u`
* `le_add_one_of_adj_of_ascent` — Step 1: under (a), (b), `h u ≤ h v + 1` for `v ~ u`
* `exists_eq_and_dist_le_of_ascent` — Step 2: every `v` has a point `a ∈ A` with
  `dist v a ≤ w - h v`
* `eq_sub_distTo_of_ascent` — Step 2: `h v = w - distTo A v`
* `isConvex_setOf_eq_of_ascent` — Step 3: `A` is convex
* `isLocus_setOf_eq_and_eq_sub_distTo` — **the potential lemma**: if moreover (c) every
  vertex of height `w` has exactly `t.deg` neighbours of height `w`, the others having
  height `w - 1`, then `A` is a locus of type `t` of the tree `G` and
  `h v = w - distTo A v`

**Proof strategy.** As in the companion, Steps 1–4.  Step 2 is an induction on
`(w - h v).toNat`, ascending by (b).  Step 3 rests on the claim `(*)` of the companion
(`add_dist_le_of_ascent`): a geodesic that has stepped down once keeps stepping down,
proved by induction on the distance to the target.  Step 4 identifies the neighbours of
`v ∈ A` in `A` with the set `S` of hypothesis (c) and applies the criterion
`isLocus_of_isConvex_of_ncard_neighborSet_inter`.

**Divergence from thesis.** Not in the thesis.  Hypothesis (c) is stated with a finite
set `S` of `t.deg` neighbours of height `w` outside which the neighbours have height
`w - 1`, because `Set.ncard` of an infinite set is `0`.  Steps 1–3 need a connected
graph only and are stated so; the tree is used for the type `line` in Step 4.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Step 1: the height increases by at most one along an edge -/

/-- **Step 1 of statement (4) of `proofs/infra-tree-potential.md`**, the general fact.
In a connected graph, a function `h : V → ℤ` that increases by at most one along every
edge increases by at most `dist v u` from `v` to `u`. -/
theorem le_add_dist_of_forall_adj_le (hG : G.Connected) {h : V → ℤ}
    (hlip : ∀ v u, G.Adj v u → h u ≤ h v + 1) (v u : V) : h u ≤ h v + G.dist v u := by
  -- induction on `dist v u`, along a shortest way from `v` to `u`
  induction hn : G.dist v u generalizing v with
  | zero =>
    obtain rfl := hG.dist_eq_zero_iff.mp hn
    simp
  | succ n ih =>
    have hvu : v ≠ u := by
      rintro rfl
      simp at hn
    -- `v'` is the neighbour of `v` towards `u`
    obtain ⟨v', hvv', hv'⟩ := hG.exists_adj_dist_add_one_eq hvu
    have h1 := ih v' (by omega)
    have h2 := hlip v v' hvv'
    push_cast
    omega

/-- **Step 1 of statement (4) of `proofs/infra-tree-potential.md`.**  Under hypotheses
(a) and (b), the height of a neighbour `u` of `v` is at most `h v + 1`: it is
`h v ± 1` if `h v < w`, and at most `w = h v` otherwise. -/
theorem le_add_one_of_adj_of_ascent {h : V → ℤ} {w : ℤ} (hle : ∀ v, h v ≤ w)
    (hasc : ∀ v, h v < w → ∃ u, G.Adj v u ∧ h u = h v + 1 ∧
      ∀ u', G.Adj v u' → u' ≠ u → h u' = h v - 1) {v u : V} (hvu : G.Adj v u) :
    h u ≤ h v + 1 := by
  rcases (hle v).lt_or_eq with hv | hv
  · -- `h v < w`: by (b), `u` is the higher neighbour or is lower by one
    obtain ⟨u₀, -, hu₀, hrest⟩ := hasc v hv
    by_cases hu : u = u₀
    · rw [hu, hu₀]
    · rw [hrest u hvu hu]
      omega
  · -- `h v = w`: by (a)
    have := hle u
    omega

/-! ### Step 2: the height is `w` minus the distance to the top level -/

/-- **Step 2 of statement (4) of `proofs/infra-tree-potential.md`**, the ascent.  Under
hypotheses (a) and (b), every vertex `v` has a vertex `a` of height `w` at distance at
most `w - h v`: ascend from `v` by (b).  In particular the top level is nonempty as soon
as the graph has a vertex. -/
theorem exists_eq_and_dist_le_of_ascent (hG : G.Connected) {h : V → ℤ} {w : ℤ}
    (hle : ∀ v, h v ≤ w)
    (hasc : ∀ v, h v < w → ∃ u, G.Adj v u ∧ h u = h v + 1 ∧
      ∀ u', G.Adj v u' → u' ≠ u → h u' = h v - 1) (v : V) :
    ∃ a, h a = w ∧ (G.dist v a : ℤ) ≤ w - h v := by
  -- induction on `w - h v ≥ 0`
  induction hn : (w - h v).toNat generalizing v with
  | zero =>
    have := hle v
    exact ⟨v, by omega, by simp only [dist_self, Nat.cast_zero]; omega⟩
  | succ n ih =>
    -- step to the higher neighbour `u` of `v`
    obtain ⟨u, hvu, hu, -⟩ := hasc v (by omega)
    obtain ⟨a, ha, hd⟩ := ih u (by omega)
    refine ⟨a, ha, ?_⟩
    have h1 := hG.dist_triangle (u := v) (v := u) (w := a)
    have h2 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
    omega

/-- **Step 2 of statement (4) of `proofs/infra-tree-potential.md`.**  Under hypotheses
(a) and (b), the height of a vertex is `w` minus its distance to the top level
`{v | h v = w}`. -/
theorem eq_sub_distTo_of_ascent (hG : G.Connected) {h : V → ℤ} {w : ℤ}
    (hle : ∀ v, h v ≤ w)
    (hasc : ∀ v, h v < w → ∃ u, G.Adj v u ∧ h u = h v + 1 ∧
      ∀ u', G.Adj v u' → u' ≠ u → h u' = h v - 1) (v : V) :
    h v = w - (G.distTo {v | h v = w} v : ℤ) := by
  -- `distTo A v ≤ w - h v` by the ascent
  obtain ⟨a, ha, hd⟩ := exists_eq_and_dist_le_of_ascent hG hle hasc v
  have h1 : G.distTo {v | h v = w} v ≤ G.dist v a := distTo_le (A := {v | h v = w}) ha v
  -- `w ≤ h v + distTo A v` by Step 1, at a point `a'` of the top level nearest to `v`
  obtain ⟨a', ha', hd'⟩ := G.exists_mem_dist_eq_distTo (A := {v | h v = w}) ⟨a, ha⟩ v
  have h2 := le_add_dist_of_forall_adj_le hG
    (fun _ _ hvu => le_add_one_of_adj_of_ascent hle hasc hvu) v a'
  have h3 : h a' = w := ha'
  omega

/-! ### Step 3: the top level is convex -/

/-- The claim `(*)` in Step 3 of statement (4) of `proofs/infra-tree-potential.md`: a
geodesic that has stepped down once keeps stepping down.  If `y` has a neighbour `y'`
that is higher by one and farther from `b`, then `h b ≤ h y - dist y b`. -/
private theorem add_dist_le_of_ascent (hG : G.Connected) {h : V → ℤ} {w : ℤ}
    (hle : ∀ v, h v ≤ w)
    (hasc : ∀ v, h v < w → ∃ u, G.Adj v u ∧ h u = h v + 1 ∧
      ∀ u', G.Adj v u' → u' ≠ u → h u' = h v - 1) {b : V} (n : ℕ) :
    ∀ y y' : V, G.Adj y y' → h y' = h y + 1 → G.dist y' b = G.dist y b + 1 →
      G.dist y b = n → h b + n ≤ h y := by
  -- induction on `n = dist y b`
  induction n with
  | zero =>
    intro y y' _ _ _ hn
    obtain rfl := hG.dist_eq_zero_iff.mp hn
    simp
  | succ n ih =>
    intro y y' hyy' hy' hd hn
    have hyb : y ≠ b := by
      rintro rfl
      simp at hn
    -- `y₁` is the neighbour of `y` towards `b`
    obtain ⟨y₁, hyy₁, hy₁⟩ := hG.exists_adj_dist_add_one_eq hyb
    -- (b) at `y`, which is below the top because `y'` is higher
    have hyw : h y < w := by
      have := hle y'
      omega
    obtain ⟨u, -, -, hrest⟩ := hasc y hyw
    -- `y'` is the higher neighbour of `y`, and `y₁` is another neighbour: it is lower
    have hy'u : y' = u := by
      by_contra hne
      have := hrest y' hyy' hne
      omega
    have hy₁u : y₁ ≠ u := by
      rintro rfl
      rw [hy'u] at hd
      omega
    have hy₁ : h y₁ = h y - 1 := hrest y₁ hyy₁ hy₁u
    -- so the claim applies to `y₁` and its neighbour `y`
    have := ih y₁ y hyy₁.symm (by omega) (by omega) (by omega)
    push_cast
    omega

/-- **Step 3 of statement (4) of `proofs/infra-tree-potential.md`.**  Under hypotheses
(a) and (b), the top level `{v | h v = w}` is convex: every neighbour of a point `c` of
the top level that is one step nearer to another point `b` of the top level has height
`w`. -/
theorem isConvex_setOf_eq_of_ascent (hG : G.Connected) {h : V → ℤ} {w : ℤ}
    (hle : ∀ v, h v ≤ w)
    (hasc : ∀ v, h v < w → ∃ u, G.Adj v u ∧ h u = h v + 1 ∧
      ∀ u', G.Adj v u' → u' ≠ u → h u' = h v - 1) : G.IsConvex {v | h v = w} := by
  intro c hc b hb hcb
  -- `c'` is a neighbour of `c` towards `b`
  obtain ⟨c', hcc', hc'⟩ := hG.exists_adj_dist_add_one_eq hcb
  refine ⟨c', ?_, hcc', hc'⟩
  have hcw : h c = w := hc
  have hbw : h b = w := hb
  -- suppose `h c' < w`
  by_contra hne
  have hlt : h c' < w := lt_of_le_of_ne (hle c') hne
  -- by (b) at `c'`, its neighbour `c` is higher by one
  obtain ⟨u, -, hu, hrest⟩ := hasc c' hlt
  have hcu : h c = h c' + 1 := by
    by_cases e : c = u
    · rw [e, hu]
    · have := hrest c hcc'.symm e
      omega
  -- so the heights decrease from `c'` on: `h b ≤ h c' - dist c' b < w`
  have := add_dist_le_of_ascent hG hle hasc (G.dist c' b) c' c hcc'.symm hcu (by omega) rfl
  omega

/-! ### Step 4 and the potential lemma -/

/-- **The potential lemma (statement (4) of `proofs/infra-tree-potential.md`).**  Let
`h : V → ℤ` be a function on the vertices of a tree and `w : ℤ`, such that
(a) `h v ≤ w` for every vertex `v`;
(b) every vertex `v` with `h v < w` has a neighbour of height `h v + 1`, and all its
other neighbours have height `h v - 1`;
(c) every vertex `v` with `h v = w` has exactly `t.deg` neighbours of height `w` (the
finite set `S`), and all its other neighbours have height `w - 1`.
Then the top level `{v | h v = w}` is a locus of type `t`, and the height of every
vertex is `w` minus its distance to the top level. -/
theorem isLocus_setOf_eq_and_eq_sub_distTo (hG : G.IsTree) (h : V → ℤ) (w : ℤ)
    (t : LocusType) (hle : ∀ v, h v ≤ w)
    (hasc : ∀ v, h v < w → ∃ u, G.Adj v u ∧ h u = h v + 1 ∧
      ∀ u', G.Adj v u' → u' ≠ u → h u' = h v - 1)
    (htop : ∀ v, h v = w → ∃ S : Set V, S.Finite ∧ S.ncard = t.deg ∧
      (∀ u ∈ S, G.Adj v u ∧ h u = w) ∧ ∀ u', G.Adj v u' → u' ∉ S → h u' = w - 1) :
    IsLocus G t {v | h v = w} ∧ ∀ v, h v = w - (G.distTo {v | h v = w} v : ℤ) := by
  have hconn := hG.isConnected
  -- the second assertion is Step 2
  refine ⟨?_, eq_sub_distTo_of_ascent hconn hle hasc⟩
  -- Step 4: the neighbours of a point `v` of the top level in the top level are the
  -- set `S` of (c)
  have hnb : ∀ v, h v = w → ∃ S : Set V, S.Finite ∧ S.ncard = t.deg ∧
      G.neighborSet v ∩ {v | h v = w} = S := by
    intro v hv
    obtain ⟨S, hfin, hcard, hS, hrest⟩ := htop v hv
    refine ⟨S, hfin, hcard, Set.Subset.antisymm ?_ fun u hu => hS u hu⟩
    rintro u ⟨hvu, hu⟩
    by_contra huS
    have h1 := hrest u hvu huS
    have h2 : h u = w := hu
    omega
  -- the top level is nonempty (Step 2) and convex (Step 3): apply the criterion (3)
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨a, ha, -⟩ := exists_eq_and_dist_le_of_ascent hconn hle hasc v₀
  refine isLocus_of_isConvex_of_ncard_neighborSet_inter hG
    (isConvex_setOf_eq_of_ascent hconn hle hasc) ⟨a, ha⟩ (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨S, hfin, -, hS⟩ := hnb c hc
    rw [hS]
    exact hfin
  · obtain ⟨S, -, hcard, hS⟩ := hnb c hc
    rw [hS]
    exact hcard

end QuadraticOrder
