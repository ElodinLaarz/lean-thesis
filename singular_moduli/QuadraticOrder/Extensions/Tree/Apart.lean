import QuadraticOrder.Extensions.Tree.Bridge
import QuadraticOrder.Extensions.Tree.LocusProfile
import QuadraticOrder.Extensions.Tree.Skeleton

/-!
# The count for two loci that are apart (Theorem B, case (I))

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The count of Theorem B of `proofs/q-3-0-1.md` when the two loci are disjoint: case (I)
there.

**Human-readable companion.** `proofs/thm-tree-count.md`, Theorem 1 and Part 2, "The
contributing points".

**This file defines** (in the namespace `QuadraticOrder`):

* `apartCount p t₁ w₁ t₂ w₂ D` — the closed form of Theorem 1: the count for loci of
  types `t₁`, `t₂` at distance `D ≥ 1`

**and proves:**

* `ncard_setOf_distTo_of_forall_dist_le` — Theorem 1: in a tree whose vertices all have
  `p + 1` neighbours, for loci `A₁`, `A₂` and points `a₁ ∈ A₁`, `a₂ ∈ A₂` at the least
  distance `D ≠ 0` between them, the number of vertices at distance `w₁` from `A₁` and
  `w₂` from `A₂` is `apartCount p t₁ w₁ t₂ w₂ D`

**Proof strategy.** As in the companion.  The skeleton is `A₁ ∪ [a₁, a₂] ∪ A₂`, whose
geometry is in `Tree/Bridge.lean`.  Three cases, each with a set of contributing points
that look alike (`ncard_setOf_distTo_eq_ncard_mul`): for `w₁ + D ≤ w₂` the points of
`A₁` at distance `w₂ - w₁ - D` from `a₁` — the point `a₁` itself, with one more
neighbour, or the `t₁.profile` points of `IsLocus.setOf_dist_eq`; for `w₂ + D ≤ w₁` the
same with the loci exchanged; otherwise at most one inner point of the bridge.

**Status.** WP-N (N4) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-- **Theorem 1 of `proofs/thm-tree-count.md`, the closed form.**  The number of vertices
at distance `w₁` from a locus of type `t₁` and `w₂` from a locus of type `t₂`, when the
two loci are disjoint, at distance `D ≥ 1`. -/
def apartCount (p : ℕ) (t₁ : LocusType) (w₁ : ℕ) (t₂ : LocusType) (w₂ D : ℕ) : ℕ :=
  if w₁ + D ≤ w₂ then
    if w₁ + D = w₂ then sphere p (t₁.deg + 1) w₁
    else t₁.profile (w₂ - w₁ - D) * sphere p t₁.deg w₁
  else if w₂ + D ≤ w₁ then
    if w₂ + D = w₁ then sphere p (t₂.deg + 1) w₂
    else t₂.profile (w₁ - w₂ - D) * sphere p t₂.deg w₂
  else if D ≤ w₁ + w₂ ∧ (w₁ + w₂ - D) % 2 = 0 then sphere p 2 ((w₁ + w₂ - D) / 2)
  else 0


variable {t₁ t₂ : LocusType} {A₁ A₂ X₁ X₂ : Set V} {a₁ a₂ : V}

/-- Theorem 1 of `proofs/thm-tree-count.md`, the case `w₁ + D ≤ w₂`: the contributing
points are the points of `A₁` at distance `w₂ - w₁ - D` from `a₁`.  The second set only
needs to be convex. -/
private theorem ncard_setOf_distTo_of_bridge_le (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h : IsBridge G A₁ a₁ X₂ a₂) {w₁ w₂ : ℕ} (hw : w₁ + G.dist a₁ a₂ ≤ w₂) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo X₂ v = w₂}.ncard =
      if w₁ + G.dist a₁ a₂ = w₂ then sphere p (t₁.deg + 1) w₁
      else t₁.profile (w₂ - w₁ - G.dist a₁ a₂) * sphere p t₁.deg w₁ := by
  have hconn := hG.isConnected
  have hD := h.dist_ne_zero
  -- the contributing points of the skeleton
  have hmem : ∀ c, c ∈ {c | c ∈ A₁ ∧ G.dist c a₁ = w₂ - w₁ - G.dist a₁ a₂} ↔
      c ∈ A₁ ∪ G.segment a₁ a₂ ∪ X₂ ∧ G.distTo A₁ c ≤ w₁ ∧ G.distTo X₂ c ≤ w₂ ∧
        w₁ - G.distTo A₁ c = w₂ - G.distTo X₂ c := by
    intro c
    constructor
    · rintro ⟨hc, hd⟩
      have e1 := distTo_eq_zero_of_mem (G := G) hc
      have e2 := h.distTo_right_of_mem_left hc
      exact ⟨Or.inl (Or.inl hc), by omega, by omega, by omega⟩
    · rintro ⟨(hc | hc) | hc, hc₁, hc₂, heq⟩
      · -- a point of `A₁`
        have e1 := distTo_eq_zero_of_mem (G := G) hc
        have e2 := h.distTo_right_of_mem_left hc
        exact ⟨hc, by omega⟩
      · -- a point of the bridge at distance `j` from `a₁`: `w₂ - w₁ = D - 2j` forces `j = 0`
        have e1 := h.distTo_left_of_mem_segment hG hc
        have e2 := h.symm.distTo_left_of_mem_segment hG (segment_comm a₁ a₂ ▸ hc)
        rw [mem_segment] at hc
        rw [dist_comm (u := a₂) (v := c)] at e2
        obtain rfl : a₁ = c := hconn.dist_eq_zero_iff.mp (by omega)
        exact ⟨h.mem_left, by rw [dist_self]; omega⟩
      · -- a point of `X₂` would need `w₁ ≥ w₂ + D`
        have e1 := distTo_eq_zero_of_mem (G := G) hc
        have e2 := h.symm.distTo_right_of_mem_left hc
        rw [dist_comm (u := a₂) (v := a₁)] at e2
        omega
  have hS := h.isConvex_skeleton hG
  have hsub₁ : A₁ ⊆ A₁ ∪ G.segment a₁ a₂ ∪ X₂ := fun c hc => Or.inl (Or.inl hc)
  have hsub₂ : X₂ ⊆ A₁ ∪ G.segment a₁ a₂ ∪ X₂ := fun c hc => Or.inr hc
  split_ifs with hk
  · -- `w₂ = w₁ + D`: the point `a₁` alone, with `t₁.deg + 1` neighbours in the skeleton
    have hT : {c | c ∈ A₁ ∧ G.dist c a₁ = w₂ - w₁ - G.dist a₁ a₂} = {a₁} := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, hd⟩
        exact hconn.dist_eq_zero_iff.mp (by omega)
      · rintro rfl
        exact ⟨h.mem_left, by rw [dist_self]; omega⟩
    rw [hT] at hmem
    rw [ncard_setOf_distTo_eq_ncard_mul hG hreg hS hsub₁ hsub₂ ⟨a₁, h.mem_left⟩
      ⟨a₂, h.mem_right⟩ (Set.finite_singleton a₁) hmem (k := t₁.deg + 1) (h := w₁) ?_ ?_,
      Set.ncard_singleton, one_mul]
    · rintro c rfl
      rw [h.ncard_neighborSet_inter_skeleton_left hG
        (Set.finite_of_ncard_ne_zero (by rw [hreg]; omega)),
        h₁.ncard_neighborSet_inter hG h.mem_left]
    · rintro c rfl
      rw [distTo_eq_zero_of_mem h.mem_left, Nat.sub_zero]
  · -- `w₂ > w₁ + D`: the `t₁.profile k` points of `A₁` at distance `k ≥ 1` from `a₁`: (L5)
    obtain ⟨hTfin, hTcard⟩ := h₁.setOf_dist_eq hG h.mem_left
      (k := w₂ - w₁ - G.dist a₁ a₂) (by omega)
    rw [← hTcard]
    refine ncard_setOf_distTo_eq_ncard_mul hG hreg hS hsub₁ hsub₂ ⟨a₁, h.mem_left⟩
      ⟨a₂, h.mem_right⟩ hTfin hmem (fun c hc => ?_) (fun c hc => ?_)
    · have hne : c ≠ a₁ := by
        rintro rfl
        have := hc.2
        rw [dist_self] at this
        omega
      rw [h.neighborSet_inter_skeleton_of_mem_left hG hc.1 hne]
      exact h₁.ncard_neighborSet_inter hG hc.1
    · rw [distTo_eq_zero_of_mem hc.1, Nat.sub_zero]

/-- Theorem 1 of `proofs/thm-tree-count.md`, the case `|w₁ - w₂| < D`: at most one point
contributes, an inner point of the bridge. -/
private theorem ncard_setOf_distTo_of_bridge_inner (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h : IsBridge G X₁ a₁ X₂ a₂)
    {w₁ w₂ : ℕ} (hw₁ : w₂ < w₁ + G.dist a₁ a₂) (hw₂ : w₁ < w₂ + G.dist a₁ a₂) :
    {v | G.distTo X₁ v = w₁ ∧ G.distTo X₂ v = w₂}.ncard =
      if G.dist a₁ a₂ ≤ w₁ + w₂ ∧ (w₁ + w₂ - G.dist a₁ a₂) % 2 = 0
      then sphere p 2 ((w₁ + w₂ - G.dist a₁ a₂) / 2) else 0 := by
  -- the contributing points: the point of the bridge at distance `j` from `a₁`, where
  -- `2j = w₁ + D - w₂`, provided `D ≤ w₁ + w₂`
  have hmem : ∀ c, c ∈ {c | c ∈ G.segment a₁ a₂ ∧
        2 * G.dist a₁ c + w₂ = w₁ + G.dist a₁ a₂ ∧ G.dist a₁ a₂ ≤ w₁ + w₂} ↔
      c ∈ X₁ ∪ G.segment a₁ a₂ ∪ X₂ ∧ G.distTo X₁ c ≤ w₁ ∧ G.distTo X₂ c ≤ w₂ ∧
        w₁ - G.distTo X₁ c = w₂ - G.distTo X₂ c := by
    intro c
    constructor
    · rintro ⟨hc, hd, hle⟩
      have e1 := h.distTo_left_of_mem_segment hG hc
      have e2 := h.symm.distTo_left_of_mem_segment hG (segment_comm a₁ a₂ ▸ hc)
      have hc' := hc
      rw [mem_segment] at hc'
      rw [dist_comm (u := a₂) (v := c)] at e2
      exact ⟨Or.inl (Or.inr hc), by omega, by omega, by omega⟩
    · rintro ⟨(hc | hc) | hc, hc₁, hc₂, heq⟩
      · -- a point of `X₁` would need `w₂ ≥ w₁ + D`
        have e1 := distTo_eq_zero_of_mem (G := G) hc
        have e2 := h.distTo_right_of_mem_left hc
        omega
      · have e1 := h.distTo_left_of_mem_segment hG hc
        have e2 := h.symm.distTo_left_of_mem_segment hG (segment_comm a₁ a₂ ▸ hc)
        have hc' := hc
        rw [mem_segment] at hc'
        rw [dist_comm (u := a₂) (v := c)] at e2
        exact ⟨hc, by omega, by omega⟩
      · -- a point of `X₂` would need `w₁ ≥ w₂ + D`
        have e1 := distTo_eq_zero_of_mem (G := G) hc
        have e2 := h.symm.distTo_right_of_mem_left hc
        rw [dist_comm (u := a₂) (v := a₁)] at e2
        omega
  have hTfin : {c | c ∈ G.segment a₁ a₂ ∧
      2 * G.dist a₁ c + w₂ = w₁ + G.dist a₁ a₂ ∧ G.dist a₁ a₂ ≤ w₁ + w₂}.Finite :=
    (hG.finite_segment a₁ a₂).subset fun c hc => hc.1
  rw [ncard_setOf_distTo_eq_ncard_mul hG hreg (h.isConvex_skeleton hG)
    (fun c hc => Or.inl (Or.inl hc)) (fun c hc => Or.inr hc) ⟨a₁, h.mem_left⟩
    ⟨a₂, h.mem_right⟩ hTfin hmem (k := 2) (h := (w₁ + w₂ - G.dist a₁ a₂) / 2) ?_ ?_]
  · -- the number of contributing points is `1` or `0`
    split_ifs with hcond
    · obtain ⟨x, hx⟩ := hG.exists_setOf_mem_segment_dist_eq (a := a₁) (b := a₂)
        (k := (w₁ + G.dist a₁ a₂ - w₂) / 2) (by omega)
      have hT : {c | c ∈ G.segment a₁ a₂ ∧
          2 * G.dist a₁ c + w₂ = w₁ + G.dist a₁ a₂ ∧ G.dist a₁ a₂ ≤ w₁ + w₂} = {x} := by
        rw [← hx]
        ext c
        simp only [Set.mem_setOf_eq]
        exact and_congr_right fun _ => by omega
      rw [hT, Set.ncard_singleton, one_mul]
    · have hT : {c | c ∈ G.segment a₁ a₂ ∧
          2 * G.dist a₁ c + w₂ = w₁ + G.dist a₁ a₂ ∧ G.dist a₁ a₂ ≤ w₁ + w₂} = ∅ :=
        Set.eq_empty_of_forall_notMem fun c hc => hcond ⟨hc.2.2, by have := hc.2.1; omega⟩
      rw [hT, Set.ncard_empty, zero_mul]
  · -- such a point is not an end of the bridge, so it has two neighbours in the skeleton
    intro c hc
    refine h.ncard_neighborSet_inter_skeleton_of_mem_segment hG hc.1 ?_ ?_
    · rintro rfl
      have := hc.2.1
      rw [dist_self] at this
      omega
    · rintro rfl
      have := hc.2.1
      omega
  · -- its height is `w₁ - j = (w₁ + w₂ - D) / 2`
    intro c hc
    rw [h.distTo_left_of_mem_segment hG hc.1]
    have := hc.2.1
    have := hc.2.2
    omega

/-- **Theorem 1 of `proofs/thm-tree-count.md` (loci apart).**  In a tree whose vertices
all have `p + 1` neighbours, let `A₁`, `A₂` be loci of types `t₁`, `t₂` and `a₁ ∈ A₁`,
`a₂ ∈ A₂` points at the least distance `D = dist a₁ a₂` between the two loci, with
`D ≠ 0`.  The number of vertices at distance `w₁` from `A₁` and `w₂` from `A₂` is
`apartCount p t₁ w₁ t₂ w₂ D`. -/
theorem ncard_setOf_distTo_of_forall_dist_le (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : IsLocus G t₂ A₂) (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₂) (hpos : G.dist a₁ a₂ ≠ 0)
    (hmin : ∀ b₁ ∈ A₁, ∀ b₂ ∈ A₂, G.dist a₁ a₂ ≤ G.dist b₁ b₂) (w₁ w₂ : ℕ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      apartCount p t₁ w₁ t₂ w₂ (G.dist a₁ a₂) := by
  -- (13): the two loci are joined by a bridge
  have h := IsBridge.of_forall_le hG (h₁.isConvex hG) (h₂.isConvex hG) ha₁ ha₂ hpos hmin
  unfold apartCount
  by_cases hle₁ : w₁ + G.dist a₁ a₂ ≤ w₂
  · rw [if_pos hle₁]
    exact ncard_setOf_distTo_of_bridge_le hG hreg h₁ h hle₁
  rw [if_neg hle₁]
  by_cases hle₂ : w₂ + G.dist a₁ a₂ ≤ w₁
  · -- exchange the two loci
    rw [if_pos hle₂]
    have := ncard_setOf_distTo_of_bridge_le hG hreg h₂ h.symm (w₁ := w₂) (w₂ := w₁)
      (by rwa [dist_comm])
    rw [dist_comm (u := a₂) (v := a₁)] at this
    rw [← this]
    congr 1
    ext v
    exact and_comm
  · rw [if_neg hle₂]
    exact ncard_setOf_distTo_of_bridge_inner hG hreg h (by omega) (by omega)

end QuadraticOrder
