import ForMathlib.Combinatorics.SimpleGraph.Tree.Glue
import QuadraticOrder.Extensions.LocalFactor

/-!
# Loci in a tree and their relative position (Definition 1 of the answer to Question 3.0.1)

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Definition 1 of `proofs/q-3-0-1.md`, in an abstract tree: the loci (a vertex, an edge, a
line) and the relative position of two loci prescribed by `μ`.

**Human-readable companion.** `proofs/thm-tree-count.md`: the statement ("Loci",
"Position") and Part 1, (L1)–(L3).

**This file defines** (in the namespace `QuadraticOrder`):

* `IsLocus G t A` — `A` is a locus of type `t`: `{a}`; `{a, b}` with `a ~ b`; the image
  of an injective `γ : ℤ → V` with `γ i ~ γ (i + 1)`
* `LocusType.profile t k` — the number of points of a locus of type `t` at distance
  `k ≥ 1` from one of its points: `0`; `1` at `k = 1`; `2`
* `InPosition G t₁ A₁ w₁ t₂ A₂ w₂ μ` — the relative position prescribed by `μ`

**and proves:**

* `dist_line`, `adj_line_iff` — (L1): a line in a tree is a geodesic,
  `dist (γ i) (γ j) = |i - j|`; so `γ i ~ γ j` exactly when `j = i ± 1`
* `isConvex_range_line`, `neighborSet_inter_range_line` — (L2), (L3) for a line
* `IsLocus.nonempty`, `IsLocus.isConvex` — (L2): a locus is nonempty and convex
* `IsLocus.ncard_neighborSet_inter` — (L3): a point of a locus of type `t` has `t.deg`
  neighbours in the locus

**Proof strategy.** As in the companion.  (L1) is an induction on `k` for the statement
`dist (γ i) (γ (i + k)) = k`, carried for `k` and `k + 1` together: by fact (M) the
distance to `γ (i + k + 2)` is `k + 2` or `k`, and in the second case `γ (i + k + 2)` and
`γ (i + k)` would both be the neighbour of `γ (i + k + 1)` towards `γ i`
(`SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq`), against injectivity.  The rest is
read off from (L1).

**Divergence from thesis.** Not in the thesis.  In `InPosition`, the case `n < 0` names
a pair of points realizing the least distance instead of speaking of the distance
between two sets; disjointness is listed although it follows.  For two lines with
`n > 0` the condition is `(A₁ ∩ A₂).ncard = n + 1`; since `Set.ncard` of an infinite
set is `0`, two lines with infinitely many common points are in no position.

**Status.** WP-N (N3) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Definition 1: loci and their relative position -/

/-- A **locus** of type `t` in a graph (Definition 1 of `proofs/q-3-0-1.md`): a single
vertex, the two ends of an edge, or a bi-infinite line, given as the image of an
injective map `γ : ℤ → V` whose consecutive values are adjacent. -/
inductive IsLocus (G : SimpleGraph V) : LocusType → Set V → Prop
  | vertex (a : V) : IsLocus G .vertex {a}
  | edge {a b : V} (h : G.Adj a b) : IsLocus G .edge {a, b}
  | line (γ : ℤ → V) (hinj : Function.Injective γ) (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) :
      IsLocus G .line (Set.range γ)

/-- The **profile** of a locus of type `t`: the number of its points at distance `k ≥ 1`
from a given one of its points.  None for a vertex; one, at distance `1`, for an edge;
two at every distance for a line. -/
def LocusType.profile : LocusType → ℕ → ℕ
  | .vertex, _ => 0
  | .edge, k => if k = 1 then 1 else 0
  | .line, _ => 2

/-- The **relative position** of two loci prescribed by `μ` (Definition 1 of
`proofs/q-3-0-1.md`).  With `n = μ - 2 (w₁ + w₂)`: for `n < 0`, `μ` is even and the loci
are disjoint, at distance `-n / 2`, realized by a pair of points `a₁`, `a₂`; for `n = 0`
they have exactly one common vertex; for `n > 0` they coincide (vertex/vertex, and
edge/edge when `n ≥ 2`), the edge lies on the line, or the two lines have exactly `n + 1`
common vertices, that is, share `n` edges.  No position is defined for the other
combinations. -/
def InPosition (G : SimpleGraph V) (t₁ : LocusType) (A₁ : Set V) (w₁ : ℕ)
    (t₂ : LocusType) (A₂ : Set V) (w₂ μ : ℕ) : Prop :=
  if μ < 2 * (w₁ + w₂) then
    Even μ ∧ Disjoint A₁ A₂ ∧ ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, G.dist a₁ a₂ = w₁ + w₂ - μ / 2 ∧
      ∀ b₁ ∈ A₁, ∀ b₂ ∈ A₂, G.dist a₁ a₂ ≤ G.dist b₁ b₂
  else if μ = 2 * (w₁ + w₂) then
    ∃ x, A₁ ∩ A₂ = {x}
  else
    match t₁, t₂ with
    | .vertex, .vertex => A₁ = A₂
    | .edge, .edge => A₁ = A₂ ∧ 2 * (w₁ + w₂) + 2 ≤ μ
    | .edge, .line => A₁ ⊆ A₂
    | .line, .edge => A₂ ⊆ A₁
    | .line, .line => (A₁ ∩ A₂).ncard = μ - 2 * (w₁ + w₂) + 1
    | _, _ => False

/-! ### (L1): a line is a geodesic -/

section Line

variable {γ : ℤ → V}

/-- (L1), forward form: along a line, `dist (γ i) (γ (i + k)) = k`. -/
private theorem dist_line_add (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (k : ℕ) (i : ℤ) :
    G.dist (γ i) (γ (i + k)) = k := by
  -- induction on `k`, carrying the statement for `k` and `k + 1`
  suffices H : (∀ i, G.dist (γ i) (γ (i + k)) = k) ∧
      ∀ i, G.dist (γ i) (γ (i + ((k + 1 : ℕ) : ℤ))) = k + 1 from H.1 i
  induction k with
  | zero =>
    refine ⟨fun i => by simp, fun i => ?_⟩
    simpa using dist_eq_one_iff_adj.mpr (hadj i)
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, fun i => ?_⟩
    -- the edge from `γ (i + k + 1)` to `γ (i + k + 2)`, seen from `γ i`
    have e1 : i + ((k + 1 : ℕ) : ℤ) + 1 = i + ((k + 1 + 1 : ℕ) : ℤ) := by omega
    have e2 : i + (k : ℤ) + 1 = i + ((k + 1 : ℕ) : ℤ) := by omega
    have hfw : G.Adj (γ (i + ((k + 1 : ℕ) : ℤ))) (γ (i + ((k + 1 + 1 : ℕ) : ℤ))) := by
      rw [← e1]
      exact hadj _
    rcases hG.dist_eq_add_one_or_of_adj hfw (γ i) with h | h
    · -- `γ (i + k + 2)` would be the neighbour of `γ (i + k + 1)` towards `γ i`, which
      -- is `γ (i + k)`: this contradicts injectivity
      exfalso
      have hbw : G.Adj (γ (i + ((k + 1 : ℕ) : ℤ))) (γ (i + (k : ℤ))) := by
        rw [← e2]
        exact (hadj _).symm
      have e := hG.eq_of_adj_of_dist_add_one_eq (u := γ i) hfw hbw h.symm
        (by rw [dist_comm, ih0, dist_comm, ih1])
      have := hinj e
      omega
    · rw [dist_comm, h, dist_comm, ih1]

/-- **(L1) of `proofs/thm-tree-count.md`.**  A line in a tree is a geodesic: the distance
between `γ i` and `γ j` is `|i - j|`. -/
theorem dist_line (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (i j : ℤ) :
    G.dist (γ i) (γ j) = (i - j).natAbs := by
  rcases le_total i j with h | h
  · have := dist_line_add hG hinj hadj (j - i).toNat i
    rw [show i + ((j - i).toNat : ℤ) = j by omega] at this
    omega
  · have := dist_line_add hG hinj hadj (i - j).toNat j
    rw [show j + ((i - j).toNat : ℤ) = i by omega, dist_comm] at this
    omega

/-- Two points `γ i`, `γ j` of a line in a tree are adjacent exactly when
`j = i + 1` or `j = i - 1`. -/
theorem adj_line_iff (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (i j : ℤ) :
    G.Adj (γ i) (γ j) ↔ j = i + 1 ∨ j = i - 1 := by
  rw [← dist_eq_one_iff_adj, dist_line hG hinj hadj]
  omega

/-- **(L2) of `proofs/thm-tree-count.md`** for a line: a line in a tree is convex. -/
theorem isConvex_range_line (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) : G.IsConvex (Set.range γ) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  have hne : i ≠ j := fun h => hij (h ▸ rfl)
  -- step from `γ i` to `γ (i ± 1)`, on the side of `j`
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨γ (i + 1), ⟨_, rfl⟩, (adj_line_iff hG hinj hadj i _).mpr (Or.inl rfl), ?_⟩
    rw [dist_line hG hinj hadj, dist_line hG hinj hadj]
    omega
  · refine ⟨γ (i - 1), ⟨_, rfl⟩, (adj_line_iff hG hinj hadj i _).mpr (Or.inr rfl), ?_⟩
    rw [dist_line hG hinj hadj, dist_line hG hinj hadj]
    omega

/-- **(L3) of `proofs/thm-tree-count.md`** for a line: the neighbours of `γ i` on the
line are `γ (i - 1)` and `γ (i + 1)`. -/
theorem neighborSet_inter_range_line (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) (i : ℤ) :
    G.neighborSet (γ i) ∩ Set.range γ = {γ (i - 1), γ (i + 1)} := by
  ext x
  simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, j, rfl⟩
    rcases (adj_line_iff hG hinj hadj i j).mp hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨(adj_line_iff hG hinj hadj i _).mpr (Or.inr rfl), _, rfl⟩
    · exact ⟨(adj_line_iff hG hinj hadj i _).mpr (Or.inl rfl), _, rfl⟩

end Line

/-! ### (L2), (L3): a locus is nonempty and convex, and its points have degree `t.deg` -/

variable {t : LocusType} {A : Set V}

/-- **(L2) of `proofs/thm-tree-count.md`.**  A locus is nonempty. -/
theorem IsLocus.nonempty (h : IsLocus G t A) : A.Nonempty := by
  cases h with
  | vertex a => exact ⟨a, rfl⟩
  | edge h => exact ⟨_, Set.mem_insert _ _⟩
  | line γ hinj hadj => exact ⟨γ 0, 0, rfl⟩

/-- **(L2) of `proofs/thm-tree-count.md`.**  A locus of a tree is convex. -/
theorem IsLocus.isConvex (hG : G.IsTree) (h : IsLocus G t A) : G.IsConvex A := by
  cases h with
  | vertex a => exact isConvex_singleton a
  | edge h => exact isConvex_pair h
  | line γ hinj hadj => exact isConvex_range_line hG hinj hadj

/-- **(L3) of `proofs/thm-tree-count.md`.**  Every point of a locus of type `t` in a tree
has exactly `t.deg` neighbours in the locus: none for a vertex, one for an edge, two for
a line. -/
theorem IsLocus.ncard_neighborSet_inter (hG : G.IsTree) (h : IsLocus G t A) {c : V}
    (hc : c ∈ A) : (G.neighborSet c ∩ A).ncard = t.deg := by
  cases h with
  | vertex a =>
    -- a vertex is not its own neighbour
    obtain rfl : c = a := hc
    have : G.neighborSet c ∩ {c} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl
      exact hx.ne rfl
    rw [this, Set.ncard_empty, LocusType.deg]
  | @edge a b hab =>
    -- the only neighbour of an end of the edge in the edge is the other end
    have key : ∀ {x y : V}, G.Adj x y → G.neighborSet x ∩ {x, y} = {y} := by
      intro x y hxy
      ext z
      simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, rfl | rfl⟩
        · exact absurd rfl hz.ne
        · rfl
      · rintro rfl
        exact ⟨hxy, Or.inr rfl⟩
    rcases hc with rfl | rfl
    · rw [key hab, Set.ncard_singleton, LocusType.deg]
    · rw [Set.pair_comm, key hab.symm, Set.ncard_singleton, LocusType.deg]
  | line γ hinj hadj =>
    obtain ⟨i, rfl⟩ := hc
    rw [neighborSet_inter_range_line hG hinj hadj, Set.ncard_pair, LocusType.deg]
    exact fun e => by have := hinj e; omega

end QuadraticOrder
