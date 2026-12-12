import QuadraticOrder.Extensions.LatticeTree.Dictionary
import Mathlib.Data.Fintype.Parity

/-!
# Concrete instances of the count of simultaneous optimal embeddings

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Instances of Corollary 2 of `proofs/q-3-0-1.md` in the rooted lattice tree: for explicit
pairs of integer matrices `τ₁, τ₂`, read in `M₂(ℤ_p)` for `p = 3` or `p = 2`, the number of
vertices of the lattice tree at which both `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are optimally embedded.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Theorem 3 and the section
*Evidence*.

**This file proves** (in the namespace `QuadraticOrder`):

* `ncard_setOf_isOptimalAt_three_vertex_line` — `p = 3`, discriminants `-4` (inert) and
  `-8` (split), `v_3(m) = 0`: the vertex lies on the line; the count is `1`
* `ncard_setOf_isOptimalAt_three_vertex_one_line` — `p = 3`, discriminants
  `-36 = 3² · (-4)` (inert, conductor `3`) and `-8` (split), `v_3(m) = 0`: the vertex is at
  distance `1` from the line; the count is `1`
* `ncard_setOf_isOptimalAt_three_line_line` — `p = 3`, discriminants `1` and `37` (both
  split), `v_3(m) = 2`: two lines sharing two edges; the count is `3`
* `ncard_setOf_isOptimalAt_two_edge_edge` — `p = 2`, discriminants `-4` and `-8` (both
  ramified), `v_2(m) = 0`: two edges with one common vertex; the count is `1`
* `ncard_setOf_isOptimalAt_two_edge_line` — `p = 2`, discriminants `-4` (ramified) and
  `-7` (split), `v_2(m) = 1`: the edge lies on the line; the count is `2`

**Proof strategy.** Each instance is `ncard_setOf_isOptimalAt_eq_localFactor`
(`LatticeTree/Dictionary.lean`) applied to explicit matrices, so the five hypotheses of
that theorem are checked on numbers: the two discriminants are computed from the trace and
the determinant; the type of each fundamental part is read off modulo `3` (by `decide` in
`ZMod 3`), resp. modulo `8` or `16` for `p = 2` (an explicit quotient); the determinant `m`
of the commutator is computed, and its valuation is `0` when `m` is not zero modulo `p`,
and is read off from `m = p^k · unit` otherwise.  The value of `localFactor` is then found
by `decide`, as in `Extensions/LocalFactorVectors.lean`.  Nothing here is used elsewhere:
the instances show that the hypotheses of the theorem are satisfiable, for each of the
three types and for both `p` odd and `p = 2`, and that the count is the expected one.  The
five counts agree with a breadth-first enumeration of the lattice tree
(`scripts/audit_tree_dictionary.py`).

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N6c) examples.
-/

namespace QuadraticOrder

open Matrix

/-! ### Units of `ℤ_p`, read off modulo `p` -/

/-- An element of `ℤ_p` whose reduction modulo `p` is not zero is not divisible by `p`. -/
private theorem not_dvd_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : ¬ (p : ℤ_[p]) ∣ x :=
  fun h => hx ((toZMod_eq_zero_iff_dvd x).mpr h)

/-- An element of `ℤ_p` whose reduction modulo `p` is not zero has valuation `0`. -/
private theorem valuation_eq_zero_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : x.valuation = 0 :=
  valuation_eq_zero_of_not_dvd (not_dvd_of_toZMod_ne_zero hx)

/-! ### The prime `3` -/

/-- `-4` is a fundamental discriminant at `3` of type vertex: `3` is inert in `ℚ(i)`,
because `-4 ≡ 2 (mod 3)` is not a square. -/
private theorem isFundamentalAt_three_neg_four : IsFundamentalAt 3 (-4 : ℤ_[3]) .vertex := by
  simp only [IsFundamentalAt]
  rw [if_neg (by norm_num)]
  refine ⟨not_dvd_of_toZMod_ne_zero ?_, ?_⟩ <;> rw [map_neg, map_ofNat] <;> decide

/-- `-8` is a fundamental discriminant at `3` of type line: `3` splits in `ℚ(√-2)`,
because `-8 ≡ 1 (mod 3)` is a non-zero square. -/
private theorem isFundamentalAt_three_neg_eight : IsFundamentalAt 3 (-8 : ℤ_[3]) .line := by
  simp only [IsFundamentalAt]
  rw [if_neg (by norm_num)]
  refine ⟨not_dvd_of_toZMod_ne_zero ?_, ?_⟩ <;> rw [map_neg, map_ofNat] <;> decide

/-- Over `ℤ_3`, the matrix `!![0, -2; 1, 0]`, a square root of `-2`, has discriminant
`-8 = 3^0 · (-8)`. -/
private theorem matrixDisc_three_sqrt_neg_two :
    matrixDisc (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      ((3 : ℕ) : ℤ_[3]) ^ (2 * 0) * (-8) := by
  simp [matrixDisc, trace_fin_two, det_fin_two]
  norm_num

/-- **A vertex on a line** (`p = 3`).  The matrix `τ₁ = !![0, -1; 1, 0]` has discriminant
`-4`, in which `3` is inert, and `τ₂ = !![0, -2; 1, 0]` has discriminant `-8`, in which `3`
splits; both orders are maximal at `3`, and `det (τ₁ τ₂ - τ₂ τ₁) = -1` is a `3`-adic unit.
So the vertex of `τ₁` lies on the line of `τ₂`, and it is the one vertex of the lattice
tree at which `ℤ_3[τ₁]` and `ℤ_3[τ₂]` are both optimally embedded. -/
theorem ncard_setOf_isOptimalAt_three_vertex_line :
    {v : LatticeVertex 3 | IsOptimalAt (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v ∧
      IsOptimalAt (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v}.ncard = 1 := by
  -- the discriminant of `τ₁` is `-4 = 3^0 · (-4)`
  have hd₁ : matrixDisc (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      ((3 : ℕ) : ℤ_[3]) ^ (2 * 0) * (-4) := by
    simp [matrixDisc, trace_fin_two, det_fin_two]
  -- the determinant of the commutator is `m = -1`
  have hm : ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) * !![0, -2; 1, 0] -
      !![0, -2; 1, 0] * !![0, -1; 1, 0]).det = -1 := by
    simp [det_fin_two]
    norm_num
  -- `v_3(-1) = 0`, because `-1 ≡ 2 (mod 3)`
  have hv : (-1 : ℤ_[3]).valuation = 0 := by
    apply valuation_eq_zero_of_toZMod_ne_zero
    rw [map_neg, map_one]
    decide
  -- Theorem 3, and the value `N_3(V, 0; L, 0; 0) = 1`
  rw [ncard_setOf_isOptimalAt_eq_localFactor hd₁ isFundamentalAt_three_neg_four
    matrixDisc_three_sqrt_neg_two isFundamentalAt_three_neg_eight (by rw [hm]; norm_num),
    hm, hv]
  decide

/-- **An order that is not maximal: a vertex at distance `1` from a line** (`p = 3`).  The
matrix `τ₁ = !![0, -9; 1, 0]` has discriminant `-36 = 3² · (-4)`: the order `ℤ_3[τ₁]` has
conductor `3` in the unramified quadratic extension of `ℚ_3`, and it is optimally embedded
at the four vertices at distance `1` from one vertex.  The matrix `τ₂ = !![0, -2; 1, 0]`
has discriminant `-8`, in which `3` splits, and `det (τ₁ τ₂ - τ₂ τ₁) = -49` is a `3`-adic
unit: that vertex is at distance `1` from the line of `τ₂`, and exactly one of its four
neighbours lies on the line. -/
theorem ncard_setOf_isOptimalAt_three_vertex_one_line :
    {v : LatticeVertex 3 | IsOptimalAt (!![0, -9; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v ∧
      IsOptimalAt (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v}.ncard = 1 := by
  -- the discriminant of `τ₁` is `-36 = 3^2 · (-4)`
  have hd₁ : matrixDisc (!![0, -9; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      ((3 : ℕ) : ℤ_[3]) ^ (2 * 1) * (-4) := by
    simp [matrixDisc, trace_fin_two, det_fin_two]
    norm_num
  -- the determinant of the commutator is `m = -49`
  have hm : ((!![0, -9; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) * !![0, -2; 1, 0] -
      !![0, -2; 1, 0] * !![0, -9; 1, 0]).det = -49 := by
    simp [det_fin_two]
    norm_num
  -- `v_3(-49) = 0`, because `-49 ≡ 2 (mod 3)`
  have hv : (-49 : ℤ_[3]).valuation = 0 := by
    apply valuation_eq_zero_of_toZMod_ne_zero
    rw [map_neg, map_ofNat]
    decide
  -- Theorem 3, and the value `N_3(V, 1; L, 0; 0) = 1`
  rw [ncard_setOf_isOptimalAt_eq_localFactor hd₁ isFundamentalAt_three_neg_four
    matrixDisc_three_sqrt_neg_two isFundamentalAt_three_neg_eight (by rw [hm]; norm_num),
    hm, hv]
  decide

/-- **Two lines sharing two edges** (`p = 3`).  The matrices `τ₁ = !![0, 0; 0, 1]` and
`τ₂ = !![0, 3; 3, 1]` have discriminants `1` and `37`, both units and squares modulo `3`:
each order is isomorphic to `ℤ_3 × ℤ_3` and is optimally embedded along a line.  The two
matrices are congruent modulo `3`, and `det (τ₁ τ₂ - τ₂ τ₁) = 9` has valuation `2`: the
two lines share two edges, that is, three vertices, and these are the vertices at which
both orders are optimally embedded.  This is the value `1 + v_p(m)` of Theorem B (a) of
`proofs/q-3-0-1.md` for two orders that are maximal and split at `p`. -/
theorem ncard_setOf_isOptimalAt_three_line_line :
    {v : LatticeVertex 3 | IsOptimalAt (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v ∧
      IsOptimalAt (!![0, 3; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v}.ncard = 3 := by
  -- the discriminant of `τ₁` is `1`, a unit and a square modulo `3`
  have hd₁ : matrixDisc (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      ((3 : ℕ) : ℤ_[3]) ^ (2 * 0) * 1 := by
    simp [matrixDisc, trace_fin_two, det_fin_two]
  have hD₁ : IsFundamentalAt 3 (1 : ℤ_[3]) .line := by
    simp only [IsFundamentalAt]
    rw [if_neg (by norm_num)]
    refine ⟨not_dvd_of_toZMod_ne_zero ?_, ?_⟩ <;> rw [map_one] <;> decide
  -- the discriminant of `τ₂` is `37 ≡ 1 (mod 3)`, a unit and a square modulo `3`
  have hd₂ : matrixDisc (!![0, 3; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      ((3 : ℕ) : ℤ_[3]) ^ (2 * 0) * 37 := by
    simp [matrixDisc, trace_fin_two, det_fin_two]
    norm_num
  have hD₂ : IsFundamentalAt 3 (37 : ℤ_[3]) .line := by
    simp only [IsFundamentalAt]
    rw [if_neg (by norm_num)]
    refine ⟨not_dvd_of_toZMod_ne_zero ?_, ?_⟩ <;> rw [map_ofNat] <;> decide
  -- the determinant of the commutator is `m = 9`
  have hm : ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[3]) * !![0, 3; 3, 1] -
      !![0, 3; 3, 1] * !![0, 0; 0, 1]).det = 9 := by
    simp [det_fin_two]
    norm_num
  -- `v_3(9) = 2`, because `9 = 3^2 · 1`
  have hv : (9 : ℤ_[3]).valuation = 2 := by
    rw [show (9 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 2 * 1 by norm_num,
      PadicInt.valuation_p_pow_mul _ _ one_ne_zero, PadicInt.valuation_one]
  -- Theorem 3, and the value `N_3(L, 0; L, 0; 2) = 3`
  rw [ncard_setOf_isOptimalAt_eq_localFactor hd₁ hD₁ hd₂ hD₂ (by rw [hm]; norm_num), hm, hv]
  decide

/-! ### The prime `2` -/

/-- `-4` is a fundamental discriminant at `2` of type edge: `2` ramifies in `ℚ(i)`, and
`-4 ≡ 12 (mod 16)`, because `-4 - 12 = 16 · (-1)`. -/
private theorem isFundamentalAt_two_neg_four : IsFundamentalAt 2 (-4 : ℤ_[2]) .edge := by
  simp only [IsFundamentalAt]
  rw [if_pos trivial]
  exact Or.inr ⟨-1, by norm_num⟩

/-- Over `ℤ_2`, the matrix `!![0, -1; 1, 0]`, a square root of `-1`, has discriminant
`-4 = 2^0 · (-4)`. -/
private theorem matrixDisc_two_sqrt_neg_one :
    matrixDisc (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) =
      ((2 : ℕ) : ℤ_[2]) ^ (2 * 0) * (-4) := by
  simp [matrixDisc, trace_fin_two, det_fin_two]

/-- `v_2(-1) = 0`, because `-1` is odd. -/
private theorem valuation_two_neg_one : (-1 : ℤ_[2]).valuation = 0 := by
  apply valuation_eq_zero_of_toZMod_ne_zero
  rw [map_neg, map_one]
  decide

/-- **Two edges with one common vertex** (`p = 2`).  The matrices `τ₁ = !![0, -1; 1, 0]`
and `τ₂ = !![0, -2; 1, 0]` have discriminants `-4 ≡ 12` and `-8 ≡ 8 (mod 16)`: `2` ramifies
in `ℚ(i)` and in `ℚ(√-2)`, both orders are maximal at `2`, and each is optimally embedded
at the two ends of an edge.  Here `det (τ₁ τ₂ - τ₂ τ₁) = -1` is a `2`-adic unit: the two
edges have exactly one common vertex, the only vertex at which both orders are optimally
embedded. -/
theorem ncard_setOf_isOptimalAt_two_edge_edge :
    {v : LatticeVertex 2 | IsOptimalAt (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v ∧
      IsOptimalAt (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v}.ncard = 1 := by
  -- the discriminant of `τ₂` is `-8`, and `-8 - 8 = 16 · (-1)`
  have hd₂ : matrixDisc (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) =
      ((2 : ℕ) : ℤ_[2]) ^ (2 * 0) * (-8) := by
    simp [matrixDisc, trace_fin_two, det_fin_two]
    norm_num
  have hD₂ : IsFundamentalAt 2 (-8 : ℤ_[2]) .edge := by
    simp only [IsFundamentalAt]
    rw [if_pos trivial]
    exact Or.inl ⟨-1, by norm_num⟩
  -- the determinant of the commutator is `m = -1`
  have hm : ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) * !![0, -2; 1, 0] -
      !![0, -2; 1, 0] * !![0, -1; 1, 0]).det = -1 := by
    simp [det_fin_two]
    norm_num
  -- Theorem 3, with `v_2(-1) = 0`, and the value `N_2(E, 0; E, 0; 0) = 1`
  rw [ncard_setOf_isOptimalAt_eq_localFactor matrixDisc_two_sqrt_neg_one
    isFundamentalAt_two_neg_four hd₂ hD₂ (by rw [hm]; norm_num), hm, valuation_two_neg_one]
  decide

/-- **An edge on a line** (`p = 2`).  The matrix `τ₁ = !![0, -1; 1, 0]` has discriminant
`-4`, in which `2` ramifies, and `τ₂ = !![1, -2; 1, 0]` has discriminant `-7 ≡ 1 (mod 8)`,
in which `2` splits; both orders are maximal at `2`.  Here `det (τ₁ τ₂ - τ₂ τ₁) = -2` has
valuation `1`: the edge of `τ₁` lies on the line of `τ₂`, and its two ends are the vertices
at which both orders are optimally embedded.  This is the value `2` of Theorem B (a) of
`proofs/q-3-0-1.md` for a ramified and a split order, both maximal at `p`. -/
theorem ncard_setOf_isOptimalAt_two_edge_line :
    {v : LatticeVertex 2 | IsOptimalAt (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v ∧
      IsOptimalAt (!![1, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v}.ncard = 2 := by
  -- the discriminant of `τ₂` is `-7`, and `-7 - 1 = 8 · (-1)`
  have hd₂ : matrixDisc (!![1, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) =
      ((2 : ℕ) : ℤ_[2]) ^ (2 * 0) * (-7) := by
    simp [matrixDisc, trace_fin_two, det_fin_two]
    norm_num
  have hD₂ : IsFundamentalAt 2 (-7 : ℤ_[2]) .line := by
    simp only [IsFundamentalAt]
    rw [if_pos trivial]
    exact ⟨-1, by norm_num⟩
  -- the determinant of the commutator is `m = -2`
  have hm : ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) * !![1, -2; 1, 0] -
      !![1, -2; 1, 0] * !![0, -1; 1, 0]).det = -2 := by
    simp [det_fin_two]
    norm_num
  -- `v_2(-2) = 1`, because `-2 = 2^1 · (-1)`
  have hv : (-2 : ℤ_[2]).valuation = 1 := by
    rw [show (-2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 1 * (-1) by norm_num,
      PadicInt.valuation_p_pow_mul _ _ (neg_ne_zero.mpr one_ne_zero), valuation_two_neg_one]
  -- Theorem 3, and the value `N_2(E, 0; L, 0; 1) = 2`
  rw [ncard_setOf_isOptimalAt_eq_localFactor matrixDisc_two_sqrt_neg_one
    isFundamentalAt_two_neg_four hd₂ hD₂ (by rw [hm]; norm_num), hm, hv]
  decide

end QuadraticOrder
