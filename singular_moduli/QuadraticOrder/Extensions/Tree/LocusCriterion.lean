import ForMathlib.Combinatorics.SimpleGraph.Tree.Geodesic
import QuadraticOrder.Extensions.Tree.Locus

/-!
# Recognizing a locus: a convex set whose points have `t.deg` neighbours in it

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The converse of the facts (L2), (L3) of `proofs/thm-tree-count.md` about the loci of
Definition 1 of `proofs/q-3-0-1.md`: a nonempty convex set of a tree in which every
point has `0`, `1` or `2` neighbours is a vertex, an edge or a line.

**Human-readable companion.** `proofs/infra-tree-potential.md`, statements (2) and (3).

**This file proves** (in the namespace `QuadraticOrder`):

* `range_eq_of_isConvex_of_ncard_eq_two` — (2): in a convex set `A` whose points all
  have two neighbours in `A`, a bi-infinite walk in `A` that never turns back passes
  through every point of `A`
* `IsLocus.range_eq_of_line` — (2), second assertion: a bi-infinite path inside a line
  is the whole line
* `exists_int_seq_of_forall_exists_adj_ne` — (3), the walk of the type `L`: if every
  point `c` of `A` has, for every `x`, a neighbour in `A` other than `x`, then there is a
  bi-infinite walk in `A` that never turns back
* `isLocus_of_isConvex_of_ncard_neighborSet_inter` — (3): a nonempty convex set of a
  tree whose points all have `t.deg` neighbours in it is a locus of type `t`

**Proof strategy.** As in the companion.  (2) is an induction on the distance from a
point of the walk: by convexity the next vertex towards the target is a neighbour in
`A`, hence the previous or the next point of the walk.  For (3), the types `V` and `E`
are read off from convexity.  For the type `L` the walk is made of two sequences indexed
by `ℕ`, each defined by the recursion `r (n + 2) = ν (r (n + 1)) (r n)` (`ray`), where
`ν c x` is a chosen neighbour of `c` in `A` other than `x`; they are glued at index `0`.
The walk is injective because a walk without backtracking in a tree is a geodesic
(`SimpleGraph.IsTree.injective_of_adj_of_ne`), and it fills `A` by (2).

**Divergence from thesis.** Not in the thesis.  "Exactly `k` neighbours in `A`" is
`(G.neighborSet c ∩ A).ncard = k`; since `Set.ncard` of an infinite set is `0`, the
criterion (3) assumes separately that these sets are finite (needed for a vertex only).
Statement (2) and the walk of (3) are stated for any graph: they do not use that the
graph is a tree.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### (2): filling a line -/

/-- **Statement (2) of `proofs/infra-tree-potential.md`.**  Let `A` be a convex set in
which every point has exactly two neighbours in `A`.  A bi-infinite sequence of points of
`A` whose consecutive terms are adjacent and which never turns back
(`z (i + 2) ≠ z i`) passes through every point of `A`. -/
theorem range_eq_of_isConvex_of_ncard_eq_two {A : Set V} (hA : G.IsConvex A)
    (hdeg : ∀ c ∈ A, (G.neighborSet c ∩ A).ncard = 2) {z : ℤ → V}
    (hadj : ∀ i, G.Adj (z i) (z (i + 1))) (hne : ∀ i, z (i + 2) ≠ z i)
    (hsub : Set.range z ⊆ A) : Set.range z = A := by
  refine hsub.antisymm fun c hc => ?_
  -- the neighbours of `z i` in `A` are `z (i - 1)` and `z (i + 1)`: these are two
  -- distinct neighbours in `A`, and there are only two
  have hnb : ∀ i c', c' ∈ A → G.Adj (z i) c' → c' = z (i - 1) ∨ c' = z (i + 1) := by
    intro i c' hc' hic'
    obtain ⟨x, y, -, hS⟩ := Set.ncard_eq_two.mp (hdeg (z i) (hsub ⟨i, rfl⟩))
    have h1 : z (i - 1) ∈ G.neighborSet (z i) ∩ A := by
      refine ⟨?_, hsub ⟨_, rfl⟩⟩
      have := (hadj (i - 1)).symm
      rwa [sub_add_cancel] at this
    have h2 : z (i + 1) ∈ G.neighborSet (z i) ∩ A := ⟨hadj i, hsub ⟨_, rfl⟩⟩
    have h3 : c' ∈ G.neighborSet (z i) ∩ A := ⟨hic', hc'⟩
    have h4 : z (i + 1) ≠ z (i - 1) := by
      have := hne (i - 1)
      rwa [show i - 1 + 2 = i + 1 by omega] at this
    rw [hS] at h1 h2 h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first
      | exact absurd (h2.trans h1.symm) h4
      | exact Or.inl (h3.trans h1.symm)
      | exact Or.inr (h3.trans h2.symm)
  -- induction on `n`: a point of `A` at distance `n` from some `z i` is a `z j`
  suffices H : ∀ n i c, c ∈ A → G.dist (z i) c = n → c ∈ Set.range z from H _ 0 c hc rfl
  intro n
  induction n with
  | zero =>
    intro i c hc h0
    by_cases hic : z i = c
    · exact ⟨i, hic⟩
    · -- two distinct points of a convex set are at distance `≥ 1`
      obtain ⟨c', -, -, h⟩ := hA (z i) (hsub ⟨i, rfl⟩) c hc hic
      omega
  | succ n ih =>
    intro i c hc hn
    have hic : z i ≠ c := by
      intro h
      rw [h, dist_self] at hn
      omega
    -- the neighbour of `z i` towards `c` is in `A`, so it is `z (i - 1)` or `z (i + 1)`
    obtain ⟨c', hc', hic', h⟩ := hA (z i) (hsub ⟨i, rfl⟩) c hc hic
    rcases hnb i c' hc' hic' with rfl | rfl
    · exact ih (i - 1) c hc (by omega)
    · exact ih (i + 1) c hc (by omega)

/-- **Statement (2) of `proofs/infra-tree-potential.md`, second assertion.**  A
bi-infinite path inside a line of a tree is the whole line: if `A` is a locus of type
`line` and `z : ℤ → V` is injective, with consecutive values adjacent and all values in
`A`, then every point of `A` is a value of `z`. -/
theorem IsLocus.range_eq_of_line (hG : G.IsTree) {A : Set V} (hA : IsLocus G .line A)
    (z : ℤ → V) (hinj : Function.Injective z) (hadj : ∀ i, G.Adj (z i) (z (i + 1)))
    (hsub : Set.range z ⊆ A) : Set.range z = A :=
  -- a line is convex and its points have two neighbours on it: (L2), (L3)
  range_eq_of_isConvex_of_ncard_eq_two (hA.isConvex hG)
    (fun _ hc => hA.ncard_neighborSet_inter hG hc) hadj
    (fun i e => by have := hinj e; omega) hsub

/-! ### (3), type `L`: a bi-infinite walk that never turns back -/

/-- The walk from `a` through `b` that continues by the rule `ν`: `r 0 = a`, `r 1 = b`
and `r (n + 2) = ν (r (n + 1)) (r n)`.  In the proof of statement (3) of
`proofs/infra-tree-potential.md`, `ν c x` is a neighbour of `c` in `A` other than `x`. -/
private def ray (ν : V → V → V) (a b : V) : ℕ → V
  | 0 => a
  | 1 => b
  | n + 2 => ν (ray ν a b (n + 1)) (ray ν a b n)

/-- The walk `ray ν a b` stays in `A`, its consecutive terms are adjacent, and it never
turns back, if `ν c x` is a neighbour of `c ∈ A` in `A` other than `x` and `a ~ b` are
points of `A`. -/
private theorem ray_spec {A : Set V} {ν : V → V → V}
    (hν : ∀ c ∈ A, ∀ x, ν c x ∈ A ∧ G.Adj c (ν c x) ∧ ν c x ≠ x) {a b : V} (ha : a ∈ A)
    (hb : b ∈ A) (hab : G.Adj a b) (n : ℕ) :
    ray ν a b n ∈ A ∧ ray ν a b (n + 1) ∈ A ∧ G.Adj (ray ν a b n) (ray ν a b (n + 1)) ∧
      ray ν a b (n + 2) ≠ ray ν a b n := by
  -- `r (n + 2) = ν (r (n + 1)) (r n)` is a neighbour of `r (n + 1)` other than `r n`
  have hstep : ∀ n, ray ν a b (n + 1) ∈ A → ray ν a b (n + 2) ≠ ray ν a b n :=
    fun n h => (hν _ h (ray ν a b n)).2.2
  induction n with
  | zero => exact ⟨ha, hb, hab, hstep 0 hb⟩
  | succ n ih =>
    obtain ⟨-, h1, -, -⟩ := ih
    have h2 := hν _ h1 (ray ν a b n)
    exact ⟨h1, h2.1, h2.2.1, hstep (n + 1) h2.1⟩

/-- **Statement (3) of `proofs/infra-tree-potential.md`, the walk of the type `L`.**
Let `A` be a set of vertices in which every point `c` has, for every vertex `x`, a
neighbour in `A` other than `x`.  If `a ∈ A` has two distinct neighbours `b`, `b'` in
`A`, there is a bi-infinite sequence of points of `A` whose consecutive terms are
adjacent and which never turns back: walk from `a` through `b` and from `a` through
`b'`. -/
theorem exists_int_seq_of_forall_exists_adj_ne {A : Set V}
    (hA : ∀ c ∈ A, ∀ x, ∃ y ∈ A, G.Adj c y ∧ y ≠ x) {a b b' : V} (ha : a ∈ A) (hb : b ∈ A)
    (hb' : b' ∈ A) (hab : G.Adj a b) (hab' : G.Adj a b') (hbb' : b ≠ b') :
    ∃ z : ℤ → V, (∀ i, z i ∈ A) ∧ (∀ i, G.Adj (z i) (z (i + 1))) ∧ ∀ i, z (i + 2) ≠ z i := by
  -- choose `ν c x`, a neighbour of `c` in `A` other than `x`
  have hA' : ∀ c x, ∃ y, c ∈ A → y ∈ A ∧ G.Adj c y ∧ y ≠ x := by
    intro c x
    by_cases hc : c ∈ A
    · obtain ⟨y, hy⟩ := hA c hc x
      exact ⟨y, fun _ => hy⟩
    · exact ⟨c, fun h => absurd h hc⟩
  choose ν hν using hA'
  have hν' : ∀ c ∈ A, ∀ x, ν c x ∈ A ∧ G.Adj c (ν c x) ∧ ν c x ≠ x := fun c hc x => hν c x hc
  -- the two walks `r` (through `b`) and `r'` (through `b'`)
  have hr := ray_spec hν' ha hb hab
  have hr' := ray_spec hν' ha hb' hab'
  -- glue them: `z n = r n` and `z (-n) = r' n` for `n ≥ 0`
  obtain ⟨z, hz, hz'⟩ : ∃ z : ℤ → V, (∀ n : ℕ, z n = ray ν a b n) ∧
      ∀ n : ℕ, z (-(n : ℤ)) = ray ν a b' n := by
    refine ⟨fun i => if 0 ≤ i then ray ν a b i.toNat else ray ν a b' i.natAbs,
      fun n => by simp, fun n => ?_⟩
    rcases n with _ | n
    · simp [ray]
    · have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, if_false, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨z, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · -- all terms are in `A`
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [hz]
      exact (hr n).1
    · rw [hz']
      exact (hr' n).1
  · -- consecutive terms are adjacent
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, hz, hz]
      exact (hr n).2.2.1
    · rcases n with _ | n
      · -- `z 0 = a` and `z 1 = b`
        rw [show -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by omega,
          show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by omega, hz, hz]
        exact hab
      · rw [show -((n + 1 : ℕ) : ℤ) + 1 = -((n : ℕ) : ℤ) by omega, hz', hz']
        exact (hr' n).2.2.1.symm
  · -- the walk never turns back
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega, hz, hz]
      exact (hr n).2.2.2
    · rcases n with _ | _ | n
      · -- `i = 0`
        rw [show -((0 : ℕ) : ℤ) + 2 = ((2 : ℕ) : ℤ) by omega,
          show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by omega, hz, hz]
        exact (hr 0).2.2.2
      · -- `i = -1`: `z 1 = b` and `z (-1) = b'`
        rw [show -((0 + 1 : ℕ) : ℤ) + 2 = ((1 : ℕ) : ℤ) by omega, hz, hz']
        exact hbb'
      · -- `i ≤ -2`: the walk `r'`, read backwards
        rw [show -((n + 1 + 1 : ℕ) : ℤ) + 2 = -((n : ℕ) : ℤ) by omega, hz', hz']
        exact (hr' n).2.2.2.symm

/-! ### (3): the criterion -/

/-- **Statement (3) of `proofs/infra-tree-potential.md`.**  A nonempty convex set `A` of
a tree in which every point has exactly `t.deg` neighbours in `A` — none, one or two — is
a locus of type `t`: a vertex, an edge or a line.  This is the converse of
`IsLocus.nonempty`, `IsLocus.isConvex` and `IsLocus.ncard_neighborSet_inter`. -/
theorem isLocus_of_isConvex_of_ncard_neighborSet_inter (hG : G.IsTree) {t : LocusType}
    {A : Set V} (hA : G.IsConvex A) (hne : A.Nonempty)
    (hfin : ∀ c ∈ A, (G.neighborSet c ∩ A).Finite)
    (hdeg : ∀ c ∈ A, (G.neighborSet c ∩ A).ncard = t.deg) : IsLocus G t A := by
  obtain ⟨a, ha⟩ := hne
  cases t with
  | vertex =>
    -- type `V`: no point of `A` has a neighbour in `A`
    have hempty : G.neighborSet a ∩ A = ∅ := (Set.ncard_eq_zero (hfin a ha)).mp (hdeg a ha)
    -- a second point `c` would put the neighbour of `a` towards `c` in `A`
    have hAa : A = {a} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun c hc => ?_⟩
      by_contra hca
      obtain ⟨a', ha', haa', -⟩ := hA a ha c hc (Ne.symm hca)
      have hmem : a' ∈ G.neighborSet a ∩ A := ⟨haa', ha'⟩
      rw [hempty] at hmem
      exact hmem
    rw [hAa]
    exact IsLocus.vertex a
  | edge =>
    -- type `E`: `b` is the neighbour of `a` in `A`, and `a` the neighbour of `b` in `A`
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (hdeg a ha)
    obtain ⟨hab, hbA⟩ : G.Adj a b ∧ b ∈ A := by
      have hmem : b ∈ G.neighborSet a ∩ A := by
        rw [hb]
        exact Set.mem_singleton b
      exact hmem
    obtain ⟨a₁, ha₁⟩ := Set.ncard_eq_one.mp (hdeg b hbA)
    obtain rfl : a = a₁ := by
      have hmem : a ∈ G.neighborSet b ∩ A := ⟨hab.symm, ha⟩
      rw [ha₁] at hmem
      exact hmem
    have hAab : A = {a, b} := by
      ext c
      constructor
      · intro hc
        by_contra hcab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
        obtain ⟨hca, hcb⟩ := hcab
        -- the neighbour of `a` towards `c` is `b`, and the neighbour of `b` towards `c`
        -- is `a`: the two distances to `c` would each be less than the other
        obtain ⟨a', ha', haa', h1⟩ := hA a ha c hc (Ne.symm hca)
        obtain ⟨b', hb', hbb', h2⟩ := hA b hbA c hc (Ne.symm hcb)
        obtain rfl : a' = b := by
          have hmem : a' ∈ G.neighborSet a ∩ A := ⟨haa', ha'⟩
          rw [hb] at hmem
          exact hmem
        obtain rfl : b' = a := by
          have hmem : b' ∈ G.neighborSet a' ∩ A := ⟨hbb', hb'⟩
          rw [ha₁] at hmem
          exact hmem
        omega
      · rintro (rfl | rfl)
        · exact ha
        · exact hbA
    rw [hAab]
    exact IsLocus.edge hab
  | line =>
    -- type `L`: a point of `A` has two neighbours in `A`, hence one other than any `x`
    have hstep : ∀ c ∈ A, ∀ x, ∃ y ∈ A, G.Adj c y ∧ y ≠ x := by
      intro c hc x
      obtain ⟨p, q, hpq, hS⟩ := Set.ncard_eq_two.mp (hdeg c hc)
      have hp : p ∈ G.neighborSet c ∩ A := by
        rw [hS]
        exact Set.mem_insert _ _
      have hq : q ∈ G.neighborSet c ∩ A := by
        rw [hS]
        exact Set.mem_insert_of_mem _ rfl
      by_cases hpx : p = x
      · exact ⟨q, hq.2, hq.1, fun h => hpq (hpx.trans h.symm)⟩
      · exact ⟨p, hp.2, hp.1, hpx⟩
    -- walk from `a` through its two neighbours `b`, `b'` in `A`, never turning back
    obtain ⟨b, b', hbb', hS⟩ := Set.ncard_eq_two.mp (hdeg a ha)
    have hb : b ∈ G.neighborSet a ∩ A := by
      rw [hS]
      exact Set.mem_insert _ _
    have hb' : b' ∈ G.neighborSet a ∩ A := by
      rw [hS]
      exact Set.mem_insert_of_mem _ rfl
    obtain ⟨z, hzA, hadj, hne⟩ :=
      exists_int_seq_of_forall_exists_adj_ne hstep ha hb.2 hb'.2 hb.1 hb'.1 hbb'
    -- the walk is injective by (1) and fills `A` by (2)
    have hrange : Set.range z = A :=
      range_eq_of_isConvex_of_ncard_eq_two hA hdeg hadj hne (Set.range_subset_iff.mpr hzA)
    rw [← hrange]
    exact IsLocus.line z (hG.injective_of_adj_of_ne hadj hne) hadj

end QuadraticOrder
