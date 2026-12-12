import ForMathlib.Combinatorics.SimpleGraph.Tree.Metric

/-!
# Walks without backtracking in a tree are geodesics

**Thesis.** Not a thesis result.  Infrastructure for the answer to Question 3.0.1: the
potential lemma of `proofs/infra-tree-potential.md` builds a line by walking in both
directions without turning back, and needs to know that such a walk is injective.

**Human-readable companion.** `proofs/infra-tree-potential.md`, statement (1).

**This file proves** (all in the namespace `SimpleGraph`):

* `IsTree.dist_add_eq_of_adj_of_ne` — (1) for a sequence `x : ℕ → V` with
  `x n ~ x (n + 1)` and `x (n + 2) ≠ x n`: `dist (x m) (x (m + k)) = k`
* `IsTree.dist_eq_natAbs_of_adj_of_ne` — (1) for a sequence `x : ℤ → V`:
  `dist (x i) (x j) = |i - j|`
* `IsTree.injective_of_adj_of_ne` — such a sequence `x : ℤ → V` is injective

**Proof strategy.** As in the companion: induction on `k` for the statement
`dist (x m) (x (m + k)) = k`, carried for `k` and `k + 1` together.  By fact (M) the
distance to `x (m + k + 2)` is `k + 2` or `k`, and in the second case `x (m + k + 2)` and
`x (m + k)` would both be the neighbour of `x (m + k + 1)` towards `x m`
(`IsTree.eq_of_adj_of_dist_add_one_eq`).  The case of `ℤ` is the case of `ℕ` for the
shifted sequence `n ↦ x (i + n)`.

**Divergence from thesis.** Not in the thesis.  For a sequence indexed by `ℕ` the
statement is `dist (x m) (x (m + k)) = k`, which avoids a subtraction in `ℕ`.  Fact (L1)
of `proofs/thm-tree-count.md` (`QuadraticOrder.dist_line`) is the case of an injective
sequence indexed by `ℤ`.

TODO(upstream): `SimpleGraph.IsTree.dist_eq_natAbs_of_adj_of_ne` — a non-backtracking
sequence of vertices of a tree is a geodesic; Mathlib has no such statement on the pin.

**Status.** WP-N (N6a) proved.  General graph theory; consumed by
`QuadraticOrder/Extensions/Tree/LocusCriterion.lean`.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Statement (1) of `proofs/infra-tree-potential.md`** for a sequence indexed by `ℕ`.
In a tree, a sequence of vertices whose consecutive terms are adjacent and which never
turns back (`x (n + 2) ≠ x n`) is a geodesic: `x m` and `x (m + k)` are at distance
`k`. -/
theorem IsTree.dist_add_eq_of_adj_of_ne (hG : G.IsTree) {x : ℕ → V}
    (hadj : ∀ n, G.Adj (x n) (x (n + 1))) (hne : ∀ n, x (n + 2) ≠ x n) (m k : ℕ) :
    G.dist (x m) (x (m + k)) = k := by
  -- induction on `k`, carrying the statement for `k` and `k + 1`
  suffices H : (∀ m, G.dist (x m) (x (m + k)) = k) ∧
      ∀ m, G.dist (x m) (x (m + (k + 1))) = k + 1 from H.1 m
  induction k with
  | zero =>
    refine ⟨fun m => by simp, fun m => ?_⟩
    simpa using dist_eq_one_iff_adj.mpr (hadj m)
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨ih1, fun m => ?_⟩
    -- the edge from `x (m + k + 1)` to `x (m + k + 2)`, seen from `x m`
    have hfw : G.Adj (x (m + (k + 1))) (x (m + (k + 1 + 1))) := hadj (m + (k + 1))
    rcases hG.dist_eq_add_one_or_of_adj hfw (x m) with h | h
    · -- `x (m + k + 2)` would be the neighbour of `x (m + k + 1)` towards `x m`, which
      -- is `x (m + k)`: the sequence would turn back
      exfalso
      have hbw : G.Adj (x (m + (k + 1))) (x (m + k)) := (hadj (m + k)).symm
      exact hne (m + k) (hG.eq_of_adj_of_dist_add_one_eq (u := x m) hfw hbw h.symm
        (by rw [dist_comm, ih0, dist_comm, ih1]))
    · rw [dist_comm, h, dist_comm, ih1]

/-- **Statement (1) of `proofs/infra-tree-potential.md`** for a sequence indexed by `ℤ`.
In a tree, a bi-infinite sequence of vertices whose consecutive terms are adjacent and
which never turns back is a geodesic: the distance between `x i` and `x j` is
`|i - j|`. -/
theorem IsTree.dist_eq_natAbs_of_adj_of_ne (hG : G.IsTree) {x : ℤ → V}
    (hadj : ∀ i, G.Adj (x i) (x (i + 1))) (hne : ∀ i, x (i + 2) ≠ x i) (i j : ℤ) :
    G.dist (x i) (x j) = (i - j).natAbs := by
  -- for `i ≤ j`: the sequence `n ↦ x (i + n)`, indexed by `ℕ`, between `0` and `j - i`
  have key : ∀ i j : ℤ, i ≤ j → G.dist (x i) (x j) = (i - j).natAbs := by
    intro i j hij
    have h := hG.dist_add_eq_of_adj_of_ne (x := fun n : ℕ => x (i + n))
      (fun n => by
        have := hadj (i + n)
        rwa [add_assoc] at this)
      (fun n => by
        have := hne (i + n)
        rwa [add_assoc] at this)
      0 (j - i).toNat
    simp only [zero_add, Nat.cast_zero, add_zero] at h
    rw [show i + ((j - i).toNat : ℤ) = j by omega] at h
    omega
  rcases le_total i j with h | h
  · exact key i j h
  · rw [dist_comm, key j i h]
    omega

/-- In a tree, a bi-infinite sequence of vertices whose consecutive terms are adjacent
and which never turns back takes pairwise distinct values. -/
theorem IsTree.injective_of_adj_of_ne (hG : G.IsTree) {x : ℤ → V}
    (hadj : ∀ i, G.Adj (x i) (x (i + 1))) (hne : ∀ i, x (i + 2) ≠ x i) :
    Function.Injective x := by
  intro i j hij
  -- `|i - j| = dist (x i) (x j) = 0`
  have h := hG.dist_eq_natAbs_of_adj_of_ne hadj hne i j
  rw [hij, dist_self] at h
  omega

end SimpleGraph
