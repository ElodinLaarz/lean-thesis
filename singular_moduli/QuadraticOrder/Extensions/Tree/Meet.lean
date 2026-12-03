import QuadraticOrder.Extensions.Tree.LocusProfile
import QuadraticOrder.Extensions.Tree.Skeleton

/-!
# The count for two loci that meet (Theorem B, positions with `n ≥ 0`)

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The count of Theorem B of `proofs/q-3-0-1.md` when the two loci have a common point:
cases (II) and (III) there.

**Human-readable companion.** `proofs/thm-tree-count.md`, Theorem 2 and Part 3.

**This file defines** (in the namespace `QuadraticOrder`):

* `meetCount p t₁ w₁ t₂ w₂ m` — the closed form of Theorem 2: the count for loci of types
  `t₁`, `t₂` with `m + 1` common points

**and proves:**

* `ncard_setOf_distTo_of_inter_finite` — Theorem 2: in a tree whose vertices all have
  `p + 1` neighbours, for loci `A₁`, `A₂` with `A₁ ∩ A₂` finite and nonempty, the number
  of vertices at distance `w₁` from `A₁` and `w₂` from `A₂` is
  `meetCount p t₁ w₁ t₂ w₂ ((A₁ ∩ A₂).ncard - 1)`

**Proof strategy.** As in the companion, Part 3.  The skeleton is `A₁ ∪ A₂`, and its
contributing points are given by `mem_union_and_contributing_iff`.  For `w₁ < w₂` they
are the points of `A₁` at distance `w₂ - w₁` from `A₁ ∩ A₂`, counted by the side profile
(`IsLocus.setOf_distTo_eq`); they lie outside `A₂`, so they have `t₁.deg` neighbours in
the skeleton, and the count is a product (`ncard_setOf_distTo_eq_ncard_mul`).  The case
`w₂ < w₁` is the same statement with the loci exchanged.  For `w₁ = w₂` they are the
points of `A₁ ∩ A₂`, a segment `[x, y]` (`IsLocus.exists_segment_eq`); a point `c` of it
has `t₁.deg + t₂.deg - deg_I(c)` neighbours in the skeleton by inclusion–exclusion, and
`deg_I(c)` is `1` at the two ends and `2` elsewhere
(`SimpleGraph.IsTree.ncard_neighborSet_inter_segment`).

**Divergence from thesis.** Not in the thesis.  The companion document
`proofs/q-3-0-1.md` treats the positions one by one; here the same vertex twice, the same
edge twice, an edge on a line and two lines sharing `n` edges are the cases
`m = 0, 1, 1, n` of one statement.

**Status.** WP-N (N4) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-- **Theorem 2 of `proofs/thm-tree-count.md`, the closed form.**  The number of vertices
at distance `w₁` from a locus of type `t₁` and `w₂` from a locus of type `t₂`, when the
two loci have exactly `m + 1` common points. -/
def meetCount (p : ℕ) (t₁ : LocusType) (w₁ : ℕ) (t₂ : LocusType) (w₂ m : ℕ) : ℕ :=
  if w₁ = w₂ then
    if m = 0 then sphere p (t₁.deg + t₂.deg) w₁
    else 2 * sphere p (t₁.deg + t₂.deg - 1) w₁ + (m - 1) * sphere p (t₁.deg + t₂.deg - 2) w₁
  else if w₁ < w₂ then sideProfile t₁ m (w₂ - w₁) * sphere p t₁.deg w₁
  else sideProfile t₂ m (w₁ - w₂) * sphere p t₂.deg w₂

/-- A sum over a finite set in which two distinct points `x`, `y` have the value `a` and
all others the value `b`. -/
private theorem sum_eq_of_two_ends {F : Finset V} {x y : V} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) (f : V → ℕ) {a b : ℕ} (hfx : f x = a) (hfy : f y = a)
    (hf : ∀ c ∈ F, c ≠ x → c ≠ y → f c = b) :
    ∑ c ∈ F, f c = 2 * a + (F.card - 1 - 1) * b := by
  classical
  have hy' : y ∈ F.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hrest : ∑ c ∈ (F.erase x).erase y, f c = ((F.erase x).erase y).card * b := by
    rw [Finset.sum_congr rfl fun c hc => hf c
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc),
      Finset.sum_const, smul_eq_mul]
  rw [← Finset.add_sum_erase F f hx, ← Finset.add_sum_erase (F.erase x) f hy', hrest,
    Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hfx, hfy]
  omega

variable {t₁ t₂ : LocusType} {A₁ A₂ : Set V}

/-- Theorem 2 of `proofs/thm-tree-count.md`, the case `w₁ < w₂`: the contributing points
are the points of `A₁` at distance `w₂ - w₁` from `A₁ ∩ A₂`.  The second set only needs
to be convex. -/
private theorem ncard_setOf_distTo_of_meet_lt (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : G.IsConvex A₂) (hfin : (A₁ ∩ A₂).Finite) (hne : (A₁ ∩ A₂).Nonempty) {w₁ w₂ : ℕ}
    (hw : w₁ < w₂) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      sideProfile t₁ ((A₁ ∩ A₂).ncard - 1) (w₂ - w₁) * sphere p t₁.deg w₁ := by
  have hc₁ := h₁.isConvex hG
  -- (L5): the points of `A₁` at distance `w₂ - w₁ ≥ 1` from `A₁ ∩ A₂`
  obtain ⟨hTfin, hTcard⟩ := h₁.setOf_distTo_eq hG (hG.isConvex_inter hc₁ h₂) hfin hne
    Set.inter_subset_left (k := w₂ - w₁) (by omega)
  rw [← hTcard]
  refine ncard_setOf_distTo_eq_ncard_mul hG hreg (hG.isConvex_union hc₁ h₂ hne)
    Set.subset_union_left Set.subset_union_right h₁.nonempty ⟨_, hne.some_mem.2⟩ hTfin
    (fun c => ?_) (fun c hc => ?_) (fun c hc => ?_)
  · -- they are the contributing points
    rw [mem_union_and_contributing_iff hG hc₁ h₂ hne]
    constructor
    · exact fun ⟨hc, hd⟩ => Or.inl ⟨hc, by omega⟩
    · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
      · exact ⟨hc, by omega⟩
      · omega
  · -- they are outside `A₂`, so their neighbours in `A₁ ∪ A₂` are those in `A₁`: (12), (L3)
    have hcA₂ : c ∉ A₂ := fun hcA₂ => by
      have := distTo_eq_zero_of_mem (G := G) (A := A₁ ∩ A₂) ⟨hc.1, hcA₂⟩
      have := hc.2
      omega
    rw [hG.neighborSet_inter_union_of_notMem hc₁ h₂ hne hc.1 hcA₂]
    exact h₁.ncard_neighborSet_inter hG hc.1
  · -- their height is `w₁`
    rw [distTo_eq_zero_of_mem hc.1, Nat.sub_zero]

/-- Theorem 2 of `proofs/thm-tree-count.md`, the case `w₁ = w₂`: the contributing points
are the points of `A₁ ∩ A₂`, a segment. -/
private theorem ncard_setOf_distTo_of_meet_eq (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : IsLocus G t₂ A₂) (hfin : (A₁ ∩ A₂).Finite) (hne : (A₁ ∩ A₂).Nonempty) (w : ℕ) :
    {v | G.distTo A₁ v = w ∧ G.distTo A₂ v = w}.ncard =
      if (A₁ ∩ A₂).ncard - 1 = 0 then sphere p (t₁.deg + t₂.deg) w
      else 2 * sphere p (t₁.deg + t₂.deg - 1) w +
        ((A₁ ∩ A₂).ncard - 1 - 1) * sphere p (t₁.deg + t₂.deg - 2) w := by
  classical
  have hconn := hG.isConnected
  have hc₁ := h₁.isConvex hG
  have hc₂ := h₂.isConvex hG
  -- the contributing points are the points of `A₁ ∩ A₂`
  have hmem : ∀ c, c ∈ A₁ ∩ A₂ ↔ c ∈ A₁ ∪ A₂ ∧ G.distTo A₁ c ≤ w ∧ G.distTo A₂ c ≤ w ∧
      w - G.distTo A₁ c = w - G.distTo A₂ c := by
    intro c
    rw [mem_union_and_contributing_iff hG hc₁ hc₂ hne]
    constructor
    · intro hc
      exact Or.inl ⟨hc.1, by rw [distTo_eq_zero_of_mem hc, add_zero]⟩
    · rintro (⟨-, hd⟩ | ⟨-, hd⟩) <;>
        exact (hconn.distTo_eq_zero_iff hne).mp (by omega)
  rw [ncard_setOf_distTo_eq_sum_toFinset hG hreg (hG.isConvex_union hc₁ hc₂ hne)
    Set.subset_union_left Set.subset_union_right h₁.nonempty h₂.nonempty hfin hmem]
  -- `A₁ ∩ A₂` is a segment `[x, y]` with `m + 1` points, `m = dist x y`: (L4)
  obtain ⟨x, y, hxy⟩ := h₁.exists_segment_eq hG (hG.isConvex_inter hc₁ hc₂) hfin hne
    Set.inter_subset_left
  have hcard : (A₁ ∩ A₂).ncard = G.dist x y + 1 := by rw [hxy, hG.ncard_segment]
  have hx : x ∈ A₁ ∩ A₂ := hxy ▸ G.left_mem_segment x y
  have hy : y ∈ A₁ ∩ A₂ := hxy ▸ G.right_mem_segment x y
  -- the summand at `c`: height `w`, and `deg₁ + deg₂ - deg_I(c)` neighbours by (12), (L3)
  have hterm : ∀ c ∈ A₁ ∩ A₂,
      sphere p (G.neighborSet c ∩ (A₁ ∪ A₂)).ncard (w - G.distTo A₁ c) =
        sphere p (t₁.deg + t₂.deg -
          ((if c = x then 0 else 1) + (if c = y then 0 else 1))) w := by
    intro c hc
    have hNfin : (G.neighborSet c).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hreg]; omega)
    have h3 := ncard_neighborSet_inter_union hNfin A₁ A₂
    rw [h₁.ncard_neighborSet_inter hG hc.1, h₂.ncard_neighborSet_inter hG hc.2, hxy,
      hG.ncard_neighborSet_inter_segment (hxy ▸ hc)] at h3
    rw [distTo_eq_zero_of_mem hc.1, Nat.sub_zero]
    congr 1
    omega
  rw [Finset.sum_congr rfl fun c hc => hterm c (hfin.mem_toFinset.mp hc)]
  split_ifs with hm
  · -- `m = 0`: the segment is one point, with no neighbour in it
    obtain rfl : x = y := hconn.dist_eq_zero_iff.mp (by omega)
    have hI : hfin.toFinset = {x} := by
      ext c
      rw [hfin.mem_toFinset, hxy, hconn.segment_self, Finset.mem_singleton,
        Set.mem_singleton_iff]
    rw [hI, Finset.sum_singleton]
    simp
  · -- `m ≥ 1`: the two ends have one neighbour in the segment, the other points two: (14)
    have hne' : x ≠ y := fun e => hm (by rw [hcard, e, dist_self])
    rw [sum_eq_of_two_ends (hfin.mem_toFinset.mpr hx) (hfin.mem_toFinset.mpr hy) hne' _
      (a := sphere p (t₁.deg + t₂.deg - 1) w) (b := sphere p (t₁.deg + t₂.deg - 2) w)
      (by simp [hne']) (by simp [hne'.symm]) (fun c _ hcx hcy => by simp [hcx, hcy]),
      Set.ncard_eq_toFinset_card (A₁ ∩ A₂) hfin]

/-- **Theorem 2 of `proofs/thm-tree-count.md` (loci meeting).**  In a tree whose vertices
all have `p + 1` neighbours, let `A₁`, `A₂` be loci of types `t₁`, `t₂` whose
intersection is finite and nonempty, with `m + 1` points.  The number of vertices at
distance `w₁` from `A₁` and `w₂` from `A₂` is `meetCount p t₁ w₁ t₂ w₂ m`. -/
theorem ncard_setOf_distTo_of_inter_finite (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : IsLocus G t₂ A₂) (hfin : (A₁ ∩ A₂).Finite) (hne : (A₁ ∩ A₂).Nonempty)
    (w₁ w₂ : ℕ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      meetCount p t₁ w₁ t₂ w₂ ((A₁ ∩ A₂).ncard - 1) := by
  unfold meetCount
  by_cases heq : w₁ = w₂
  · subst heq
    rw [if_pos rfl]
    exact ncard_setOf_distTo_of_meet_eq hG hreg h₁ h₂ hfin hne w₁
  rw [if_neg heq]
  by_cases hlt : w₁ < w₂
  · rw [if_pos hlt]
    exact ncard_setOf_distTo_of_meet_lt hG hreg h₁ (h₂.isConvex hG) hfin hne hlt
  · -- `w₂ < w₁`: exchange the two loci
    rw [if_neg hlt]
    have hfin' : (A₂ ∩ A₁).Finite := Set.inter_comm A₁ A₂ ▸ hfin
    have hne' : (A₂ ∩ A₁).Nonempty := Set.inter_comm A₁ A₂ ▸ hne
    have := ncard_setOf_distTo_of_meet_lt hG hreg h₂ (h₁.isConvex hG) hfin' hne'
      (w₁ := w₂) (w₂ := w₁) (by omega)
    rw [Set.inter_comm A₂ A₁] at this
    rw [← this]
    congr 1
    ext v
    exact and_comm

end QuadraticOrder
