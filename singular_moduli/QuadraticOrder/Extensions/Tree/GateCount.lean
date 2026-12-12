import ForMathlib.Combinatorics.SimpleGraph.Tree.Regular
import QuadraticOrder.Extensions.LocalFactor

/-!
# The counting formula in a regular tree

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
This is the counting engine behind Theorem B of `proofs/q-3-0-1.md`: the number of
vertices of the `(p+1)`-regular tree at prescribed distances from two sets, as a finite
sum of values of `sphere` over the points of a convex set containing both.

**Human-readable companion.** `proofs/infra-tree.md`, statements (8) and (9).

**This file proves** (in the namespace `QuadraticOrder`):

* `ncard_gateFibre` — (8): for a convex set `S` of a tree whose vertices all have
  `p + 1` neighbours and a point `c ∈ S` with `k` neighbours in `S`, the vertices with
  gate `c` at distance `h` from `c` number `sphere p k h`
* `finite_setOf_distTo_eq` — (9), finiteness of the set counted
* `ncard_setOf_distTo_eq_sum` — (9), the counting formula: for nonempty `A₁, A₂ ⊆ S`,
  the number of vertices at distance `w₁` from `A₁` and `w₂` from `A₂` is the sum, over
  the points `c` of `S` with `distTo A₁ c ≤ w₁`, `distTo A₂ c ≤ w₂` and
  `w₁ - distTo A₁ c = w₂ - distTo A₂ c`, of `sphere p k(c) (w₁ - distTo A₁ c)`

**Proof strategy.** (8) is `SimpleGraph.Connected.gateFibre_zero` and
`SimpleGraph.IsTree.ncard_gateFibre_succ` read through the definition of `sphere`.  For
(9), as in the companion: a vertex `v` with gate `c` has
`distTo Aᵢ v = dist v c + distTo Aᵢ c`, so `v` is counted exactly when `c` satisfies the
three conditions and `dist v c = w₁ - distTo A₁ c`; the set counted is the disjoint
union of these fibres of the gate map, and (8) counts each.

**Divergence from thesis.** Not in the thesis.  The sum runs over a `Finset C ⊆ S` that
contains every point satisfying the three conditions, not over the set of those points:
the summand vanishes elsewhere, and the caller need not describe that set exactly.  The
gate of a vertex is never a function; the fibres are sets cut out by the gate equation.

**Status.** WP-N (N2) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-- **Statement (8) of `proofs/infra-tree.md` (fibres of the gate map).**  In a tree
whose vertices all have `p + 1` neighbours, let `S` be convex and let `c ∈ S` have `k`
neighbours in `S`.  The vertices `v` whose gate in `S` is `c` (the gate equation
`dist v s = dist v c + dist c s` for `s ∈ S`) and with `dist v c = h` number
`sphere p k h`: one for `h = 0`, and `(p + 1 - k) * p ^ (h - 1)` for `h ≥ 1`.  Finiteness
of the set is `SimpleGraph.IsTree.finite_gateFibre`. -/
theorem ncard_gateFibre (hG : G.IsTree) (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {S : Set V} (hS : G.IsConvex S) {c : V} (hc : c ∈ S) (h : ℕ) :
    {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧ G.dist v c = h}.ncard =
      sphere p (G.neighborSet c ∩ S).ncard h := by
  cases h with
  | zero =>
    -- `h = 0`: the fibre is `{c}`
    rw [hG.isConnected.gateFibre_zero]
    simp [sphere]
  | succ h =>
    -- `h ≥ 1`: the branches at the `p + 1 - k` neighbours of `c` outside `S`
    rw [hG.ncard_gateFibre_succ hreg hS hc h]
    simp [sphere]

/-- Statement (9): finiteness of the set counted and the counting formula, proved
together from the decomposition into fibres of the gate map. -/
private theorem setOf_distTo_aux (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {S A₁ A₂ : Set V} (hS : G.IsConvex S) (h₁ : A₁ ⊆ S) (h₂ : A₂ ⊆ S)
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) {w₁ w₂ : ℕ} (C : Finset V) (hCS : ↑C ⊆ S)
    (hC : ∀ c ∈ S, G.distTo A₁ c ≤ w₁ → G.distTo A₂ c ≤ w₂ →
      w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c → c ∈ C) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.Finite ∧
      {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
        ∑ c ∈ C, if G.distTo A₁ c ≤ w₁ ∧ G.distTo A₂ c ≤ w₂ ∧
            w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c
          then sphere p (G.neighborSet c ∩ S).ncard (w₁ - G.distTo A₁ c) else 0 := by
  -- `F c`: the fibre of the gate map over `c` at height `w₁ - distTo A₁ c` if `c` is
  -- contributing, and the empty set otherwise
  let F : V → Set V := fun c =>
    if G.distTo A₁ c ≤ w₁ ∧ G.distTo A₂ c ≤ w₂ ∧ w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c
    then {v | (∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s) ∧
      G.dist v c = w₁ - G.distTo A₁ c}
    else ∅
  -- a vertex of `F c` satisfies the gate equation of `c`
  have hF : ∀ c v, v ∈ F c → ∀ s ∈ S, G.dist v s = G.dist v c + G.dist c s := by
    intro c v hv
    simp only [F] at hv
    split_ifs at hv
    · exact hv.1
    · exact absurd hv (Set.notMem_empty v)
  -- the set counted is the union of the `F c`, `c ∈ C`
  have hEq : {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂} = ⋃ c ∈ (C : Set V), F c := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Finset.mem_coe]
    constructor
    · -- `v` has a gate `c`, and `distTo Aᵢ v = dist v c + distTo Aᵢ c`: `c` contributes
      rintro ⟨hv₁, hv₂⟩
      obtain ⟨c, hc, hgate⟩ := hG.exists_gate hS (hne₁.mono h₁) v
      have e₁ := distTo_eq_dist_add_distTo_of_gate h₁ hne₁ hgate
      have e₂ := distTo_eq_dist_add_distTo_of_gate h₂ hne₂ hgate
      have hcond : G.distTo A₁ c ≤ w₁ ∧ G.distTo A₂ c ≤ w₂ ∧
          w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c := by omega
      refine ⟨c, hC c hc hcond.1 hcond.2.1 hcond.2.2, ?_⟩
      simp only [F, if_pos hcond]
      exact ⟨hgate, by omega⟩
    · -- conversely, the same two equations give the two distances of `v`
      rintro ⟨c, hc, hv⟩
      have hgate := hF c v hv
      have e₁ := distTo_eq_dist_add_distTo_of_gate h₁ hne₁ hgate
      have e₂ := distTo_eq_dist_add_distTo_of_gate h₂ hne₂ hgate
      simp only [F] at hv
      split_ifs at hv with hcond
      · have := hv.2
        omega
      · exact absurd hv (Set.notMem_empty v)
  -- each `F c` is finite, by statement (8)
  have hfin : ∀ c ∈ (C : Set V), (F c).Finite := by
    intro c hc
    simp only [F]
    split_ifs
    · exact hG.finite_gateFibre hreg hS (hCS hc) _
    · exact Set.finite_empty
  -- the `F c` are disjoint: the gate is unique
  have hdisj : (C : Set V).PairwiseDisjoint F := by
    intro c hc c' hc' hne
    refine Set.disjoint_left.mpr fun v h' h'' => hne ?_
    exact hG.isConnected.eq_of_gate (hCS hc) (hCS hc') (hF c v h') (hF c' v h'')
  -- a finite union of finite sets; count the union, then each fibre by statement (8)
  rw [hEq]
  refine ⟨C.finite_toSet.biUnion hfin, ?_⟩
  rw [C.finite_toSet.ncard_biUnion hfin hdisj, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [F]
  split_ifs with hcond
  · exact ncard_gateFibre hG hreg hS (hCS hc) _
  · exact Set.ncard_empty V

/-- **Statement (9) of `proofs/infra-tree.md`, finiteness.**  Under the hypotheses of the
counting formula `ncard_setOf_distTo_eq_sum` — in particular, a finite set `C ⊆ S` that
contains every contributing point — the set of vertices at distance `w₁` from `A₁` and
`w₂` from `A₂` is finite.  (So a value `0` of the formula means that the set is empty.) -/
theorem finite_setOf_distTo_eq (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {S A₁ A₂ : Set V} (hS : G.IsConvex S) (h₁ : A₁ ⊆ S) (h₂ : A₂ ⊆ S)
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) {w₁ w₂ : ℕ} (C : Finset V) (hCS : ↑C ⊆ S)
    (hC : ∀ c ∈ S, G.distTo A₁ c ≤ w₁ → G.distTo A₂ c ≤ w₂ →
      w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c → c ∈ C) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.Finite :=
  (setOf_distTo_aux hG hreg hS h₁ h₂ hne₁ hne₂ C hCS hC).1

/-- **Statement (9) of `proofs/infra-tree.md` (the counting formula).**  Let `G` be a
tree whose vertices all have `p + 1` neighbours, `S` a convex set and `A₁, A₂ ⊆ S`
nonempty.  Call `c ∈ S` contributing if `distTo A₁ c ≤ w₁`, `distTo A₂ c ≤ w₂` and
`w₁ - distTo A₁ c = w₂ - distTo A₂ c`.  If the finite set `C ⊆ S` contains every
contributing point, the number of vertices at distance `w₁` from `A₁` and `w₂` from `A₂`
is the sum over the contributing `c ∈ C` of `sphere p k(c) (w₁ - distTo A₁ c)`, where
`k(c)` is the number of neighbours of `c` in `S`. -/
theorem ncard_setOf_distTo_eq_sum (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {S A₁ A₂ : Set V} (hS : G.IsConvex S) (h₁ : A₁ ⊆ S) (h₂ : A₂ ⊆ S)
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) {w₁ w₂ : ℕ} (C : Finset V) (hCS : ↑C ⊆ S)
    (hC : ∀ c ∈ S, G.distTo A₁ c ≤ w₁ → G.distTo A₂ c ≤ w₂ →
      w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c → c ∈ C) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      ∑ c ∈ C, if G.distTo A₁ c ≤ w₁ ∧ G.distTo A₂ c ≤ w₂ ∧
          w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c
        then sphere p (G.neighborSet c ∩ S).ncard (w₁ - G.distTo A₁ c) else 0 :=
  (setOf_distTo_aux hG hreg hS h₁ h₂ hne₁ hne₂ C hCS hC).2

end QuadraticOrder
