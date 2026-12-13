import QuadraticOrder.Extensions.Tree.CountArith

/-!
# Theorem B: the local factor is the count in every regular tree

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem B of `proofs/q-3-0-1.md`: the closed form `localFactor` is the count of
Definition 1, here in every tree whose vertices all have `p + 1` neighbours.

**Human-readable companion.** `proofs/thm-tree-count.md`, Theorem 3 and Part 4;
`proofs/q-3-0-1.md`, Definition 1, Theorem B and Part 2.

**This file proves** (in the namespace `QuadraticOrder`):

* `ncard_setOf_distTo_eq_localFactor` — **Theorem B**: for loci `A₁`, `A₂` of types
  `t₁`, `t₂` with `InPosition G t₁ A₁ w₁ t₂ A₂ w₂ μ`,
  `{v | distTo A₁ v = w₁ ∧ distTo A₂ v = w₂}.ncard = localFactor p t₁ w₁ t₂ w₂ μ`
* `ncard_setOf_distTo_eq_localFactor_of_apart` — case (I), `n < 0`: the loci are apart
* `IsLocus.deg_add_deg_le`, `ncard_setOf_distTo_eq_localFactor_of_inter_eq_singleton` —
  case (II), `n = 0`: one common vertex; such a position needs
  `t₁.deg + t₂.deg ≤ p + 1`
* `ncard_setOf_distTo_eq_localFactor_of_eq_vertex`,
  `ncard_setOf_distTo_eq_localFactor_of_eq_edge`,
  `ncard_setOf_distTo_eq_localFactor_of_edge_subset_line`,
  `ncard_setOf_distTo_eq_localFactor_of_line_supset_edge`,
  `ncard_setOf_distTo_eq_localFactor_of_line_line` — case (III), `n > 0`: the same
  vertex, the same edge, an edge on a line, two lines sharing `n` edges

**Proof strategy.** As in the companion, Part 4.  Case (I) is Theorem 1
(`ncard_setOf_distTo_of_forall_dist_le`) followed by `apartCount_eq_localFactor`.  Cases
(II) and (III) are Theorem 2 (`ncard_setOf_distTo_of_inter_finite`) with
`m = (A₁ ∩ A₂).ncard - 1` equal to `0`, `0`, `1`, `1`, `1`, `n`, followed by the
corresponding identity of `Tree/CountArith.lean`.  The theorem itself unfolds
`InPosition` and dispatches.

**Divergence from thesis.** Not in the thesis.  No hypothesis on `p` is needed: `p` is
any natural number, and the tree any tree with all degrees `p + 1`.  The value `0` of
`localFactor` for two lines with `n = 0` and `p = 2` is never compared with a count,
because two lines with one common vertex force `p + 1 ≥ 4` (`IsLocus.deg_add_deg_le`).
No input in a defined position was found at which `localFactor` differs from the count.

**Status.** WP-N (N4) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {p : ℕ} {t₁ t₂ : LocusType} {A₁ A₂ : Set V}
  {w₁ w₂ μ : ℕ}

/-! ### Case (I): the loci are apart -/

/-- **Theorem B of `proofs/q-3-0-1.md`, case (I)** (`n < 0`).  In a tree whose vertices all
have `p + 1` neighbours, let `A₁`, `A₂` be loci of types `t₁`, `t₂`, let `μ` be even with
`μ < 2 (w₁ + w₂)`, and let `a₁ ∈ A₁`, `a₂ ∈ A₂` be at distance `w₁ + w₂ - μ / 2`, the
least distance between the two loci.  Then the number of vertices at distance `w₁` from
`A₁` and `w₂` from `A₂` is `localFactor p t₁ w₁ t₂ w₂ μ`. -/
theorem ncard_setOf_distTo_eq_localFactor_of_apart (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : IsLocus G t₂ A₂) (hμ : Even μ) (hlt : μ < 2 * (w₁ + w₂)) {a₁ a₂ : V}
    (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₂) (hD : G.dist a₁ a₂ = w₁ + w₂ - μ / 2)
    (hmin : ∀ b₁ ∈ A₁, ∀ b₂ ∈ A₂, G.dist a₁ a₂ ≤ G.dist b₁ b₂) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard = localFactor p t₁ w₁ t₂ w₂ μ := by
  -- the distance is positive; Theorem 1, then the arithmetic of Part 4
  have hpos : G.dist a₁ a₂ ≠ 0 := by
    obtain ⟨ξ, rfl⟩ := hμ
    omega
  rw [ncard_setOf_distTo_of_forall_dist_le hG hreg h₁ h₂ ha₁ ha₂ hpos hmin, hD]
  exact apartCount_eq_localFactor hμ hlt

/-! ### Case (II): the loci have one common vertex -/

/-- **Remark 2 of `proofs/thm-tree-count.md`.**  If two loci of a tree whose vertices all
have `p + 1` neighbours have exactly one common point, their degrees add up to at most
`p + 1`: the neighbours of the common point in the two loci are distinct.  In particular
two lines cannot cross in a single vertex when `p = 2`. -/
theorem IsLocus.deg_add_deg_le (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : IsLocus G t₂ A₂) {x : V} (hx : A₁ ∩ A₂ = {x}) : t₁.deg + t₂.deg ≤ p + 1 := by
  have hx' : x ∈ A₁ ∩ A₂ := by
    rw [hx]
    exact Set.mem_singleton x
  have hNfin : (G.neighborSet x).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hreg]; omega)
  -- inclusion–exclusion; `x` is not its own neighbour
  have h3 := ncard_neighborSet_inter_union hNfin A₁ A₂
  have h4 : G.neighborSet x ∩ {x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc => ?_
    have hadj : G.Adj x c := hc.1
    exact hadj.ne (Set.mem_singleton_iff.mp hc.2).symm
  rw [h₁.ncard_neighborSet_inter hG hx'.1, h₂.ncard_neighborSet_inter hG hx'.2, hx, h4,
    Set.ncard_empty, add_zero] at h3
  rw [← h3, ← hreg x]
  exact Set.ncard_le_ncard Set.inter_subset_left hNfin

/-- **Theorem B of `proofs/q-3-0-1.md`, case (II)** (`n = 0`).  In a tree whose vertices
all have `p + 1` neighbours, let `A₁`, `A₂` be loci of types `t₁`, `t₂` with exactly one
common point.  Then the number of vertices at distance `w₁` from `A₁` and `w₂` from `A₂`
is `localFactor p t₁ w₁ t₂ w₂ (2 * (w₁ + w₂))`. -/
theorem ncard_setOf_distTo_eq_localFactor_of_inter_eq_singleton (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G t₁ A₁)
    (h₂ : IsLocus G t₂ A₂) {x : V} (hx : A₁ ∩ A₂ = {x}) (w₁ w₂ : ℕ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      localFactor p t₁ w₁ t₂ w₂ (2 * (w₁ + w₂)) := by
  -- Theorem 2 with `m = 0`
  rw [ncard_setOf_distTo_of_inter_finite hG hreg h₁ h₂
    (by rw [hx]; exact Set.finite_singleton x) (by rw [hx]; exact Set.singleton_nonempty x),
    hx, Set.ncard_singleton]
  -- two lines crossing in one vertex need `p + 1 ≥ 4`
  refine meetCount_zero_eq_localFactor fun ⟨e₁, e₂, hp⟩ => ?_
  have := h₁.deg_add_deg_le hG hreg h₂ hx
  rw [e₁, e₂] at this
  simp only [LocusType.deg] at this
  omega

/-! ### Case (III): the loci overlap -/

/-- **Theorem B of `proofs/q-3-0-1.md`, case (III), vertex/vertex**: the same vertex
twice. -/
theorem ncard_setOf_distTo_eq_localFactor_of_eq_vertex (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G .vertex A₁)
    (heq : A₁ = A₂) (hμ : 2 * (w₁ + w₂) ≤ μ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      localFactor p .vertex w₁ .vertex w₂ μ := by
  subst heq
  cases h₁ with
  | vertex a =>
    -- Theorem 2 with `m = 0`
    rw [ncard_setOf_distTo_of_inter_finite hG hreg (.vertex a) (.vertex a)
      (by rw [Set.inter_self]; exact Set.finite_singleton a)
      (by rw [Set.inter_self]; exact Set.singleton_nonempty a), Set.inter_self,
      Set.ncard_singleton]
    exact meetCount_vertex_vertex hμ

/-- **Theorem B of `proofs/q-3-0-1.md`, case (III), edge/edge**: the same edge twice,
`n ≥ 2`. -/
theorem ncard_setOf_distTo_eq_localFactor_of_eq_edge (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G .edge A₁)
    (heq : A₁ = A₂) (hμ : 2 * (w₁ + w₂) + 2 ≤ μ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      localFactor p .edge w₁ .edge w₂ μ := by
  subst heq
  cases h₁ with
  | @edge a b hab =>
    -- Theorem 2 with `m = 1`
    rw [ncard_setOf_distTo_of_inter_finite hG hreg (.edge hab) (.edge hab)
      (by rw [Set.inter_self]; exact Set.toFinite _)
      (by rw [Set.inter_self]; exact Set.insert_nonempty a _), Set.inter_self,
      Set.ncard_pair hab.ne]
    exact meetCount_edge_edge hμ

/-- **Theorem B of `proofs/q-3-0-1.md`, case (III), edge/line**: the edge lies on the
line. -/
theorem ncard_setOf_distTo_eq_localFactor_of_edge_subset_line (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G .edge A₁)
    (h₂ : IsLocus G .line A₂) (hsub : A₁ ⊆ A₂) (hμ : 2 * (w₁ + w₂) < μ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      localFactor p .edge w₁ .line w₂ μ := by
  have hI : A₁ ∩ A₂ = A₁ := Set.inter_eq_left.mpr hsub
  have hcard : A₁.Finite ∧ A₁.ncard = 2 := by
    cases h₁ with
    | @edge a b hab => exact ⟨Set.toFinite _, Set.ncard_pair hab.ne⟩
  -- Theorem 2 with `m = 1`
  rw [ncard_setOf_distTo_of_inter_finite hG hreg h₁ h₂ (by rw [hI]; exact hcard.1)
    (by rw [hI]; exact h₁.nonempty), hI, hcard.2]
  exact meetCount_edge_line hμ

/-- **Theorem B of `proofs/q-3-0-1.md`, case (III), line/edge**: the edge lies on the
line. -/
theorem ncard_setOf_distTo_eq_localFactor_of_line_supset_edge (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G .line A₁)
    (h₂ : IsLocus G .edge A₂) (hsub : A₂ ⊆ A₁) (hμ : 2 * (w₁ + w₂) < μ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      localFactor p .line w₁ .edge w₂ μ := by
  have hI : A₁ ∩ A₂ = A₂ := Set.inter_eq_right.mpr hsub
  have hcard : A₂.Finite ∧ A₂.ncard = 2 := by
    cases h₂ with
    | @edge a b hab => exact ⟨Set.toFinite _, Set.ncard_pair hab.ne⟩
  -- Theorem 2 with `m = 1`
  rw [ncard_setOf_distTo_of_inter_finite hG hreg h₁ h₂ (by rw [hI]; exact hcard.1)
    (by rw [hI]; exact h₂.nonempty), hI, hcard.2]
  exact meetCount_line_edge hμ

/-- **Theorem B of `proofs/q-3-0-1.md`, case (III), line/line**: two lines with exactly
`n + 1` common vertices, that is, sharing `n = μ - 2 (w₁ + w₂) ≥ 1` edges. -/
theorem ncard_setOf_distTo_eq_localFactor_of_line_line (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) (h₁ : IsLocus G .line A₁)
    (h₂ : IsLocus G .line A₂) (hn : (A₁ ∩ A₂).ncard = μ - 2 * (w₁ + w₂) + 1)
    (hμ : 2 * (w₁ + w₂) < μ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard =
      localFactor p .line w₁ .line w₂ μ := by
  -- Theorem 2 with `m = n`
  rw [ncard_setOf_distTo_of_inter_finite hG hreg h₁ h₂
    (Set.finite_of_ncard_ne_zero (by omega)) (Set.nonempty_of_ncard_ne_zero (by omega)),
    hn, Nat.add_sub_cancel]
  exact meetCount_line_line hμ

/-! ### Theorem B -/

/-- **Theorem B of `proofs/q-3-0-1.md` in an abstract tree** (Theorem 3 of
`proofs/thm-tree-count.md`).  In every tree whose vertices all have `p + 1` neighbours,
if `A₁`, `A₂` are loci of types `t₁`, `t₂` in the relative position prescribed by `μ`,
the number of vertices at distance `w₁` from `A₁` and `w₂` from `A₂` is
`localFactor p t₁ w₁ t₂ w₂ μ`.  There is no hypothesis on `p`. -/
theorem ncard_setOf_distTo_eq_localFactor (hG : G.IsTree)
    (hreg : ∀ v, (G.neighborSet v).ncard = p + 1) {t₁ t₂ : LocusType} {A₁ A₂ : Set V}
    (h₁ : IsLocus G t₁ A₁) (h₂ : IsLocus G t₂ A₂) {w₁ w₂ μ : ℕ}
    (hpos : InPosition G t₁ A₁ w₁ t₂ A₂ w₂ μ) :
    {v | G.distTo A₁ v = w₁ ∧ G.distTo A₂ v = w₂}.ncard = localFactor p t₁ w₁ t₂ w₂ μ := by
  unfold InPosition at hpos
  split_ifs at hpos with hlt heq
  · -- `n < 0`: the loci are apart
    obtain ⟨hμ, -, a₁, ha₁, a₂, ha₂, hD, hmin⟩ := hpos
    exact ncard_setOf_distTo_eq_localFactor_of_apart hG hreg h₁ h₂ hμ hlt ha₁ ha₂ hD hmin
  · -- `n = 0`: one common vertex
    obtain ⟨x, hx⟩ := hpos
    rw [heq]
    exact ncard_setOf_distTo_eq_localFactor_of_inter_eq_singleton hG hreg h₁ h₂ hx w₁ w₂
  · -- `n > 0`: by types
    have hgt : 2 * (w₁ + w₂) < μ := by omega
    cases t₁ <;> cases t₂
    · exact ncard_setOf_distTo_eq_localFactor_of_eq_vertex hG hreg h₁ hpos hgt.le
    · exact hpos.elim
    · exact hpos.elim
    · exact hpos.elim
    · exact ncard_setOf_distTo_eq_localFactor_of_eq_edge hG hreg h₁ hpos.1 hpos.2
    · exact ncard_setOf_distTo_eq_localFactor_of_edge_subset_line hG hreg h₁ h₂ hpos hgt
    · exact hpos.elim
    · exact ncard_setOf_distTo_eq_localFactor_of_line_supset_edge hG hreg h₁ h₂ hpos hgt
    · exact ncard_setOf_distTo_eq_localFactor_of_line_line hG hreg h₁ h₂ hpos hgt

end QuadraticOrder
