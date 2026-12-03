import QuadraticOrder.Extensions.Tree.Locus
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Finite convex subsets of a locus: segments and the side profile

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Two facts about the loci of Definition 1 of `proofs/q-3-0-1.md` that the count of
Theorem B uses when two loci meet: their intersection is a segment, and the number of
points of a locus at a given distance from it is known.

**Human-readable companion.** `proofs/thm-tree-count.md`, Part 1, (L4) and (L5).

**This file defines** (in the namespace `QuadraticOrder`):

* `sideProfile t m k` — the number of points of a locus of type `t` at distance `k ≥ 1`
  from a nonempty finite convex subset with `m + 1` points

**and proves:**

* `exists_eq_image_Icc_of_subset_range_line`, `segment_line` — (L4) for a line: a
  nonempty finite convex subset of a line is `γ '' [i₀, i₁]`, the segment from `γ i₀` to
  `γ i₁`
* `distTo_image_Icc_line`, `setOf_distTo_image_Icc_line` — (L5) for a line: the distance
  from `γ j` to `γ '' [i₀, i₁]`, and the two points at distance `k ≥ 1` from it
* `segment_eq_pair` — the segment between the ends of an edge is the edge
* `IsLocus.exists_segment_eq` — (L4): a nonempty finite convex subset of a locus is a
  segment
* `IsLocus.setOf_distTo_eq` — (L5), the side profile: finiteness and cardinality of the
  set of points of a locus at distance `k ≥ 1` from such a subset
* `IsLocus.setOf_dist_eq` — (L5), the profile: the points of a locus at distance `k ≥ 1`
  from one of its points number `t.profile k`

**Proof strategy.** As in the companion.  For a line everything is computed in the
parameter: the indices of the points of the subset form a finite set of integers, whose
least and greatest elements bound an interval contained in it by betweenness; the gate
of `γ j` in `γ '' [i₀, i₁]` is `γ` of the point of the interval nearest to `j`, which
gives the distance as `(i₀ - j)⁺ + (j - i₁)⁺`.  For a vertex and an edge the subsets are
listed.

**Status.** WP-N (N3) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The number of points of a locus of type `t` at distance `k ≥ 1` from a nonempty
finite convex subset with `m + 1` points: the profile `t.profile k` if the subset is a
single point or the locus is a line, and `0` otherwise (the subset is then the whole
locus). -/
def sideProfile (t : LocusType) (m k : ℕ) : ℕ :=
  if m = 0 ∨ t = .line then t.profile k else 0

/-! ### Lines -/

section Line

variable {γ : ℤ → V}

/-- **(L4) of `proofs/thm-tree-count.md`** for a line: a nonempty finite convex subset of
a line in a tree is the image of an interval of `ℤ`. -/
theorem exists_eq_image_Icc_of_subset_range_line (hG : G.IsTree)
    (hinj : Function.Injective γ) (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) {I : Set V}
    (hI : G.IsConvex I) (hfin : I.Finite) (hne : I.Nonempty) (hsub : I ⊆ Set.range γ) :
    ∃ i₀ i₁ : ℤ, i₀ ≤ i₁ ∧ I = γ '' Set.Icc i₀ i₁ := by
  -- the set of indices of the points of `I` is finite and nonempty
  have hJfin : (γ ⁻¹' I).Finite := hfin.preimage hinj.injOn
  have hJne : (γ ⁻¹' I).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨j, rfl⟩ := hsub hx
    exact ⟨j, hx⟩
  -- its least element `i₀` and its greatest element `i₁`
  obtain ⟨i₀, hi₀, hmin⟩ := Set.exists_min_image _ id hJfin hJne
  obtain ⟨i₁, hi₁, hmax⟩ := Set.exists_max_image _ id hJfin hJne
  refine ⟨i₀, i₁, hmin i₁ hi₁, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j, rfl⟩ := hsub hx
    exact ⟨j, ⟨hmin j hx, hmax j hx⟩, rfl⟩
  · -- `γ j` is between `γ i₀` and `γ i₁` for `i₀ ≤ j ≤ i₁`
    rintro ⟨j, ⟨h0, h1⟩, rfl⟩
    refine hG.mem_of_isConvex_of_dist_add_dist_eq hI hi₀ hi₁ ?_
    rw [dist_line hG hinj hadj, dist_line hG hinj hadj, dist_line hG hinj hadj]
    omega

/-- **(L4) of `proofs/thm-tree-count.md`** for a line: the image of an interval
`[i₀, i₁]` is the segment from `γ i₀` to `γ i₁`. -/
theorem segment_line (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) {i₀ i₁ : ℤ} (h : i₀ ≤ i₁) :
    G.segment (γ i₀) (γ i₁) = γ '' Set.Icc i₀ i₁ := by
  ext x
  constructor
  · -- the segment lies in the line, which is convex
    intro hx
    obtain ⟨j, rfl⟩ := hG.segment_subset_of_isConvex (isConvex_range_line hG hinj hadj)
      ⟨i₀, rfl⟩ ⟨i₁, rfl⟩ hx
    rw [mem_segment, dist_line hG hinj hadj, dist_line hG hinj hadj,
      dist_line hG hinj hadj] at hx
    exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨h0, h1⟩, rfl⟩
    rw [mem_segment, dist_line hG hinj hadj, dist_line hG hinj hadj, dist_line hG hinj hadj]
    omega

/-- **(L5) of `proofs/thm-tree-count.md`** for a line: the distance from `γ j` to the
image of the interval `[i₀, i₁]` is `i₀ - j` if `j < i₀`, `j - i₁` if `j > i₁`, and `0`
in between. -/
theorem distTo_image_Icc_line (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) {i₀ i₁ : ℤ} (h : i₀ ≤ i₁) (j : ℤ) :
    G.distTo (γ '' Set.Icc i₀ i₁) (γ j) = (i₀ - j).toNat + (j - i₁).toNat := by
  -- the gate of `γ j` is `γ g`, with `g` the point of `[i₀, i₁]` nearest to `j`
  have hgate : ∀ s ∈ γ '' Set.Icc i₀ i₁,
      G.dist (γ j) s =
        G.dist (γ j) (γ (max i₀ (min j i₁))) + G.dist (γ (max i₀ (min j i₁))) s := by
    rintro _ ⟨i, ⟨h0, h1⟩, rfl⟩
    rw [dist_line hG hinj hadj, dist_line hG hinj hadj, dist_line hG hinj hadj]
    omega
  have hmem : γ (max i₀ (min j i₁)) ∈ γ '' Set.Icc i₀ i₁ := ⟨_, ⟨by omega, by omega⟩, rfl⟩
  rw [distTo_eq_dist_of_gate hmem hgate, dist_line hG hinj hadj]
  omega

/-- **(L5) of `proofs/thm-tree-count.md`** for a line: the points of the line at distance
`k ≥ 1` from the image of the interval `[i₀, i₁]` are `γ (i₀ - k)` and `γ (i₁ + k)`. -/
theorem setOf_distTo_image_Icc_line (hG : G.IsTree) (hinj : Function.Injective γ)
    (hadj : ∀ i, G.Adj (γ i) (γ (i + 1))) {i₀ i₁ : ℤ} (h : i₀ ≤ i₁) {k : ℕ} (hk : 1 ≤ k) :
    {c | c ∈ Set.range γ ∧ G.distTo (γ '' Set.Icc i₀ i₁) c = k} =
      {γ (i₀ - k), γ (i₁ + k)} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl⟩, hd⟩
    rw [distTo_image_Icc_line hG hinj hadj h] at hd
    rcases (by omega : j = i₀ - k ∨ j = i₁ + k) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨_, rfl⟩, by rw [distTo_image_Icc_line hG hinj hadj h]; omega⟩
    · exact ⟨⟨_, rfl⟩, by rw [distTo_image_Icc_line hG hinj hadj h]; omega⟩

end Line

/-! ### (L4): finite convex subsets of a locus are segments -/

variable {t : LocusType} {A : Set V}

/-- The segment between the two ends of an edge is the edge. -/
theorem segment_eq_pair (hG : G.IsTree) {a b : V} (h : G.Adj a b) :
    G.segment a b = {a, b} := by
  rw [hG.segment_eq_insert h (by simp [dist_eq_one_iff_adj.mpr h]),
    hG.isConnected.segment_self]

/-- **(L4) of `proofs/thm-tree-count.md`.**  A nonempty finite convex subset of a locus
of a tree is a segment. -/
theorem IsLocus.exists_segment_eq (hG : G.IsTree) (h : IsLocus G t A) {I : Set V}
    (hI : G.IsConvex I) (hfin : I.Finite) (hne : I.Nonempty) (hsub : I ⊆ A) :
    ∃ x y, I = G.segment x y := by
  have hconn := hG.isConnected
  cases h with
  | vertex a =>
    exact ⟨a, a, by rw [hconn.segment_self, (hne.subset_singleton_iff).mp hsub]⟩
  | @edge a b hab =>
    rcases Set.subset_pair_iff_eq.mp hsub with rfl | rfl | rfl | rfl
    · exact absurd hne Set.not_nonempty_empty
    · exact ⟨a, a, (hconn.segment_self a).symm⟩
    · exact ⟨b, b, (hconn.segment_self b).symm⟩
    · exact ⟨a, b, (segment_eq_pair hG hab).symm⟩
  | line γ hinj hadj =>
    obtain ⟨i₀, i₁, h01, rfl⟩ :=
      exists_eq_image_Icc_of_subset_range_line hG hinj hadj hI hfin hne hsub
    exact ⟨γ i₀, γ i₁, (segment_line hG hinj hadj h01).symm⟩

/-! ### (L5): the side profile -/

/-- (L5) for an edge and one of its ends: the other end is the only point at a positive
distance, and that distance is `1`. -/
private theorem setOf_mem_pair_dist_eq {x y : V} (hxy : G.Adj x y) {k : ℕ} (hk : 1 ≤ k) :
    {c | c ∈ ({x, y} : Set V) ∧ G.distTo {x} c = k} = if k = 1 then {y} else ∅ := by
  have h1 : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
  ext c
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, distTo_singleton]
  split_ifs with hk1
  · subst hk1
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · simp at hd
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, h1⟩
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) hd
    · simp at hd
      omega
    · omega

/-- **(L5) of `proofs/thm-tree-count.md` (the side profile).**  Let `A` be a locus of
type `t` of a tree and `I ⊆ A` a nonempty finite convex subset.  For `k ≥ 1`, the points
of `A` at distance `k` from `I` form a finite set with `sideProfile t (I.ncard - 1) k`
elements: `t.profile k` if `I` is a single point or `A` is a line, none otherwise. -/
theorem IsLocus.setOf_distTo_eq (hG : G.IsTree) (h : IsLocus G t A) {I : Set V}
    (hI : G.IsConvex I) (hfin : I.Finite) (hne : I.Nonempty) (hsub : I ⊆ A) {k : ℕ}
    (hk : 1 ≤ k) :
    {c | c ∈ A ∧ G.distTo I c = k}.Finite ∧
      {c | c ∈ A ∧ G.distTo I c = k}.ncard = sideProfile t (I.ncard - 1) k := by
  -- when `I = A` no point of `A` is at a positive distance from `I`
  have hfull : {c | c ∈ A ∧ G.distTo A c = k} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc => ?_
    have := distTo_eq_zero_of_mem (G := G) hc.1
    have := hc.2
    omega
  cases h with
  | vertex a =>
    obtain rfl := (hne.subset_singleton_iff).mp hsub
    rw [hfull]
    simp [sideProfile, LocusType.profile]
  | @edge a b hab =>
    rcases Set.subset_pair_iff_eq.mp hsub with rfl | rfl | rfl | rfl
    · exact absurd hne Set.not_nonempty_empty
    · rw [setOf_mem_pair_dist_eq hab hk]
      split_ifs <;> simp [sideProfile, LocusType.profile, *]
    · rw [Set.pair_comm, setOf_mem_pair_dist_eq hab.symm hk]
      split_ifs <;> simp [sideProfile, LocusType.profile, *]
    · rw [hfull, Set.ncard_pair hab.ne]
      simp [sideProfile]
  | line γ hinj hadj =>
    obtain ⟨i₀, i₁, h01, rfl⟩ :=
      exists_eq_image_Icc_of_subset_range_line hG hinj hadj hI hfin hne hsub
    rw [setOf_distTo_image_Icc_line hG hinj hadj h01 hk]
    refine ⟨by simp, ?_⟩
    rw [Set.ncard_pair fun e => by have := hinj e; omega]
    simp [sideProfile, LocusType.profile]

/-- **(L5) of `proofs/thm-tree-count.md` (the profile).**  In a locus of type `t` of a
tree, the points at distance `k ≥ 1` from a given point `a` of the locus form a finite
set with `t.profile k` elements. -/
theorem IsLocus.setOf_dist_eq (hG : G.IsTree) (h : IsLocus G t A) {a : V} (ha : a ∈ A)
    {k : ℕ} (hk : 1 ≤ k) :
    {c | c ∈ A ∧ G.dist c a = k}.Finite ∧
      {c | c ∈ A ∧ G.dist c a = k}.ncard = t.profile k := by
  have := h.setOf_distTo_eq hG (isConvex_singleton a) (Set.finite_singleton a)
    (Set.singleton_nonempty a) (Set.singleton_subset_iff.mpr ha) hk
  simpa [sideProfile, distTo_singleton] using this

end QuadraticOrder
