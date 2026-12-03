import ForMathlib.Combinatorics.SimpleGraph.Tree.Glue
import QuadraticOrder.Extensions.Tree.GateCount

/-!
# The counting formula over the set of contributing points

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Two forms of the counting formula behind Theorem B of `proofs/q-3-0-1.md` that are
convenient once the contributing points of the skeleton are known exactly, and the
description of the contributing points when the skeleton is the union of two convex sets
with a common point.

**Human-readable companion.** `proofs/infra-tree.md`, statement (9), and
`proofs/thm-tree-count.md`, Part 3, first paragraph.

**This file proves** (in the namespace `QuadraticOrder`):

* `ncard_setOf_distTo_eq_sum_toFinset` — (9) with the sum taken over the finite set `T`
  of contributing points
* `ncard_setOf_distTo_eq_ncard_mul` — (9) when all contributing points have the same
  number `k` of neighbours in the skeleton and the same height `h`: the count is
  `T.ncard * sphere p k h`
* `mem_union_and_contributing_iff` — for convex `X₁`, `X₂` with a common point, the
  contributing points of `X₁ ∪ X₂` are the `c ∈ X₁` with `w₁ + d(c, X₁ ∩ X₂) = w₂` and
  the `c ∈ X₂` with `w₂ + d(c, X₁ ∩ X₂) = w₁`

**Proof strategy.** The first two are `ncard_setOf_distTo_eq_sum` with `C = T`: every
summand is then in the `then` branch.  The third is statement (11) of the companion
(`SimpleGraph.IsTree.distTo_eq_distTo_inter`): on `X₁` the distance to `X₁` is `0` and
the distance to `X₂` is the distance to `X₁ ∩ X₂`.

**Status.** WP-N (N4) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-! ### The counting formula over the set of contributing points -/

/-- **The counting formula (9) of `proofs/infra-tree.md`, over the exact set of
contributing points.**  In the setting of `ncard_setOf_distTo_eq_sum`, if `T` is the set
of contributing points of `S` and `T` is finite, the number of vertices at distance `w₁`
from `A₁` and `w₂` from `A₂` is the sum over `c ∈ T` of
`sphere p k(c) (w₁ - distTo A₁ c)`. -/
theorem ncard_setOf_distTo_eq_sum_toFinset (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {S A₁ A₂ : Set V} (hS : G.IsConvex S) (h₁ : A₁ ⊆ S) (h₂ : A₂ ⊆ S)
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) {w₁ w₂ : ℕ} {T : Set V} (hT : T.Finite)
    (hmem : ∀ c, c ∈ T ↔ c ∈ S ∧ G.distTo A₁ c ≤ w₁ ∧ G.distTo A₂ c ≤ w₂ ∧
      w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      ∑ c ∈ hT.toFinset, sphere p (G.neighborSet c ∩ S).ncard (w₁ - G.distTo A₁ c) := by
  rw [ncard_setOf_distTo_eq_sum hG hreg hS h₁ h₂ hne₁ hne₂ hT.toFinset
    (fun c hc => ((hmem c).mp (hT.mem_toFinset.mp hc)).1)
    (fun c hc h1 h2 h3 => hT.mem_toFinset.mpr ((hmem c).mpr ⟨hc, h1, h2, h3⟩))]
  exact Finset.sum_congr rfl fun c hc => if_pos ((hmem c).mp (hT.mem_toFinset.mp hc)).2

/-- **The counting formula (9) of `proofs/infra-tree.md` when all contributing points
look alike.**  If the set `T` of contributing points of `S` is finite and all its points
have `k` neighbours in `S` and height `h = w₁ - distTo A₁ c`, the number of vertices at
distance `w₁` from `A₁` and `w₂` from `A₂` is `T.ncard * sphere p k h`. -/
theorem ncard_setOf_distTo_eq_ncard_mul (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1)
    {S A₁ A₂ : Set V} (hS : G.IsConvex S) (h₁ : A₁ ⊆ S) (h₂ : A₂ ⊆ S)
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) {w₁ w₂ : ℕ} {T : Set V} (hT : T.Finite)
    (hmem : ∀ c, c ∈ T ↔ c ∈ S ∧ G.distTo A₁ c ≤ w₁ ∧ G.distTo A₂ c ≤ w₂ ∧
      w₁ - G.distTo A₁ c = w₂ - G.distTo A₂ c)
    {k h : ℕ} (hk : ∀ c ∈ T, (G.neighborSet c ∩ S).ncard = k)
    (hh : ∀ c ∈ T, w₁ - G.distTo A₁ c = h) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard = T.ncard * sphere p k h := by
  rw [ncard_setOf_distTo_eq_sum_toFinset hG hreg hS h₁ h₂ hne₁ hne₂ hT hmem,
    Finset.sum_congr rfl fun c hc => by
      rw [hk c (hT.mem_toFinset.mp hc), hh c (hT.mem_toFinset.mp hc)],
    Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card T hT]

/-! ### Two convex sets with a common point -/

/-- **Part 3 of `proofs/thm-tree-count.md`, the contributing points.**  Let `X₁`, `X₂`
be convex sets of a tree with a common point.  A point `c` of `X₁ ∪ X₂` is contributing
for the distances `w₁` to `X₁` and `w₂` to `X₂` exactly when `c ∈ X₁` and
`w₁ + d(c, X₁ ∩ X₂) = w₂`, or `c ∈ X₂` and `w₂ + d(c, X₁ ∩ X₂) = w₁`. -/
theorem mem_union_and_contributing_iff (hG : G.IsTree) {X₁ X₂ : Set V}
    (h₁ : G.IsConvex X₁) (h₂ : G.IsConvex X₂) (h : (X₁ ∩ X₂).Nonempty) (w₁ w₂ : ℕ) (c : V) :
    (c ∈ X₁ ∪ X₂ ∧ G.distTo X₁ c ≤ w₁ ∧ G.distTo X₂ c ≤ w₂ ∧
        w₁ - G.distTo X₁ c = w₂ - G.distTo X₂ c) ↔
      (c ∈ X₁ ∧ w₁ + G.distTo (X₁ ∩ X₂) c = w₂) ∨
        (c ∈ X₂ ∧ w₂ + G.distTo (X₁ ∩ X₂) c = w₁) := by
  -- on `X₁`: `d(c, X₁) = 0` and `d(c, X₂) = d(c, X₁ ∩ X₂)`; symmetrically on `X₂`
  have e₁ : c ∈ X₁ → G.distTo X₁ c = 0 ∧ G.distTo X₂ c = G.distTo (X₁ ∩ X₂) c := fun hc =>
    ⟨distTo_eq_zero_of_mem hc, hG.distTo_eq_distTo_inter h₁ h₂ h hc⟩
  have e₂ : c ∈ X₂ → G.distTo X₂ c = 0 ∧ G.distTo X₁ c = G.distTo (X₁ ∩ X₂) c := fun hc =>
    ⟨distTo_eq_zero_of_mem hc, by
      rw [hG.distTo_eq_distTo_inter h₂ h₁ (Set.inter_comm X₁ X₂ ▸ h) hc, Set.inter_comm]⟩
  constructor
  · rintro ⟨hc | hc, hc₁, hc₂, heq⟩
    · obtain ⟨e, e'⟩ := e₁ hc
      exact Or.inl ⟨hc, by omega⟩
    · obtain ⟨e, e'⟩ := e₂ hc
      exact Or.inr ⟨hc, by omega⟩
  · rintro (⟨hc, heq⟩ | ⟨hc, heq⟩)
    · obtain ⟨e, e'⟩ := e₁ hc
      exact ⟨Or.inl hc, by omega, by omega, by omega⟩
    · obtain ⟨e, e'⟩ := e₂ hc
      exact ⟨Or.inr hc, by omega, by omega, by omega⟩

end QuadraticOrder
