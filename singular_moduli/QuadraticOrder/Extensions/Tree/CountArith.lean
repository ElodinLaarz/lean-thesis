import QuadraticOrder.Extensions.Tree.Apart
import QuadraticOrder.Extensions.Tree.Meet

/-!
# The closed forms of the two configurations and `localFactor`

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Pure arithmetic, no graph: the closed forms `apartCount` (two loci apart) and
`meetCount` (two loci meeting) agree with the function `localFactor` of Theorem B of
`proofs/q-3-0-1.md` in every position of Definition 1.

**Human-readable companion.** `proofs/thm-tree-count.md`, Part 4.

**This file proves** (in the namespace `QuadraticOrder`):

* `sphere_one`, `sideCount_eq` — `σ₁(w) = p ^ w`, and the side terms of Theorem B as a
  profile times a sphere
* `localFactor_of_lt`, `localFactor_two_mul_add` — `localFactor` unfolded in cases (I)
  and (II)
* `apartCount_eq_localFactor` — `n < 0`: `apartCount … (w₁ + w₂ - μ / 2)` is
  `localFactor … μ` for even `μ < 2 (w₁ + w₂)`
* `meetCount_zero`, `meetCount_zero_eq_localFactor` — `n = 0`: `meetCount … 0` is
  `localFactor … (2 (w₁ + w₂))`, except for two lines when `p = 2`
* `meetCount_vertex_vertex`, `meetCount_edge_edge`, `meetCount_edge_line`,
  `meetCount_line_edge`, `meetCount_line_line` — `n > 0`: the rows of table (III), with
  `m = 0, 1, 1, 1, n` common edges
* test rows by `decide`

**Proof strategy.** Each identity is a comparison of two nested case distinctions on
`w₁`, `w₂`, `μ`.  For `n < 0` both sides are split along `w₁ + D ≤ w₂`, `w₂ + D ≤ w₁`
and the parity of `ξ = μ / 2`, and every condition of `localFactor` is decided by
`omega`.  For `n ≥ 0` the split is `w₁ < w₂`, `w₁ = w₂`, `w₁ > w₂`, after which `simp`
evaluates both sides for each pair of types.

**Divergence from thesis.** Not in the thesis.  `localFactor` is `0` for two lines with
`n = 0` and `p = 2`, where `meetCount` is not; that position does not exist in a tree
whose vertices have three neighbours (`Tree/TreeCount.lean`).

**Status.** WP-N (N4) proved.
-/

namespace QuadraticOrder

variable {p : ℕ} {t₁ t₂ : LocusType} {w₁ w₂ : ℕ}

/-- `σ₁(w) = p ^ w`: a vertex with one neighbour in the skeleton has `p ^ w` vertices at
height `w` above it. -/
theorem sphere_one (p w : ℕ) : sphere p 1 w = p ^ w := by
  unfold sphere
  split_ifs with h
  · simp [h]
  · -- `(p + 1 - 1) * p ^ (w - 1) = p ^ w` for `w ≥ 1`
    rw [Nat.add_sub_cancel, ← pow_succ']
    congr 1
    omega

/-- The side terms `S_i`, `S'_i` of Theorem B are a profile times a sphere: `sideCount`
is `t.profile (a - b) * sphere p t.deg w` if `b < a`, and `0` otherwise. -/
theorem sideCount_eq (p : ℕ) (t : LocusType) (w a b : ℕ) :
    sideCount p t w a b = if b < a then t.profile (a - b) * sphere p t.deg w else 0 := by
  -- a vertex has no side term; an edge has `p ^ w = σ₁(w)` when `a = b + 1`; a line has
  -- `2 σ₂(w)` when `b < a`
  cases t
  · simp [sideCount, LocusType.profile]
  · simp only [sideCount, LocusType.profile, LocusType.deg, sphere_one]
    split_ifs <;> omega
  · simp [sideCount, LocusType.profile, LocusType.deg]

/-- `localFactor` in case (I) of Theorem B, `μ = 2ξ < 2 (w₁ + w₂)`: the bridge term plus
the two side terms. -/
theorem localFactor_of_lt {ξ : ℕ} (h : ξ < w₁ + w₂) :
    localFactor p t₁ w₁ t₂ w₂ (2 * ξ) =
      (if ξ % 2 = 0 ∧ ξ / 2 ≤ min w₁ w₂ then
          if ξ / 2 < w₁ ∧ ξ / 2 < w₂ then sphere p 2 (ξ / 2)
          else if ξ / 2 = w₁ then sphere p (1 + t₁.deg) (ξ / 2)
          else sphere p (1 + t₂.deg) (ξ / 2)
        else 0) + sideCount p t₁ w₁ ξ (2 * w₁) + sideCount p t₂ w₂ ξ (2 * w₂) := by
  have h2 : 2 * ξ / 2 = ξ := by omega
  simp only [localFactor]
  -- the first regime; `μ` is even; `ξ ≤ w₁ + w₂`; `ξ ≠ w₁ + w₂`
  rw [if_pos (by split_ifs <;> omega), if_neg (by omega), h2, if_neg (by omega),
    if_neg (by omega)]

/-- **Part 4 of `proofs/thm-tree-count.md`, `n < 0`.**  For `μ` even and
`μ < 2 (w₁ + w₂)`, the closed form of Theorem 1 at distance `D = w₁ + w₂ - μ / 2` is
`localFactor`. -/
theorem apartCount_eq_localFactor {μ : ℕ} (hμ : Even μ) (hlt : μ < 2 * (w₁ + w₂)) :
    apartCount p t₁ w₁ t₂ w₂ (w₁ + w₂ - μ / 2) = localFactor p t₁ w₁ t₂ w₂ μ := by
  -- `μ = 2ξ` and `D = w₁ + w₂ - ξ`; unfold case (I) into `B + S₁ + S₂`
  obtain ⟨ξ, rfl⟩ := hμ
  rw [← two_mul, localFactor_of_lt (by omega), Nat.mul_div_cancel_left ξ (by norm_num),
    sideCount_eq, sideCount_eq]
  unfold apartCount
  by_cases h1 : w₁ + (w₁ + w₂ - ξ) ≤ w₂
  · -- `w₁ + D ≤ w₂`, that is, `2 w₁ ≤ ξ`: no side term of the second locus
    rw [if_pos h1, if_neg (by omega : ¬ 2 * w₂ < ξ), add_zero]
    by_cases h2 : w₁ + (w₁ + w₂ - ξ) = w₂
    · -- `ξ = 2 w₁`: the end `a₁` of the bridge, `B = σ_{1 + a₁}(w₁)`, `S₁ = 0`
      rw [if_pos h2, if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos (by omega),
        if_neg (by omega), add_zero, add_comm 1]
      congr 1
      omega
    · -- `ξ > 2 w₁`: `B = 0`, and `S₁` is the profile at `ξ - 2 w₁`
      rw [if_neg h2, if_neg (by omega), if_pos (by omega), zero_add]
      congr 2
      omega
  rw [if_neg h1]
  by_cases h3 : w₂ + (w₁ + w₂ - ξ) ≤ w₁
  · -- `w₂ + D ≤ w₁`, that is, `2 w₂ ≤ ξ`: the same with the indices exchanged
    rw [if_pos h3, if_neg (by omega : ¬ 2 * w₁ < ξ), add_zero]
    by_cases h4 : w₂ + (w₁ + w₂ - ξ) = w₁
    · -- `ξ = 2 w₂`
      rw [if_pos h4, if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), add_zero, add_comm 1]
      congr 1
      omega
    · -- `ξ > 2 w₂`
      rw [if_neg h4, if_neg (by omega), if_pos (by omega), zero_add]
      congr 2
      omega
  · -- `|w₁ - w₂| < D`, that is, `ξ < 2 min w₁ w₂`: no side term, and `B = σ₂(ξ / 2)`
    -- exactly when `ξ` is even
    rw [if_neg h3, if_neg (by omega : ¬ 2 * w₁ < ξ), if_neg (by omega : ¬ 2 * w₂ < ξ),
      add_zero, add_zero]
    by_cases h5 : ξ % 2 = 0
    · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨h5, by omega⟩, if_pos ⟨by omega, by omega⟩]
      congr 1
      omega
    · rw [if_neg (by omega), if_neg (by omega)]

/-- The closed form of Theorem 2 for one common point, in the shape of case (II) of
Theorem B: the term of the common vertex plus the two side terms. -/
theorem meetCount_zero (p : ℕ) (t₁ : LocusType) (w₁ : ℕ) (t₂ : LocusType) (w₂ : ℕ) :
    meetCount p t₁ w₁ t₂ w₂ 0 =
      (if w₁ = w₂ then sphere p (t₁.deg + t₂.deg) w₁ else 0) + sideCount p t₁ w₁ w₂ w₁ +
        sideCount p t₂ w₂ w₁ w₂ := by
  rw [sideCount_eq, sideCount_eq]
  unfold meetCount sideProfile
  -- in each of the cases `w₁ < w₂`, `w₁ = w₂`, `w₁ > w₂` one term survives on each side
  rcases lt_trichotomy w₁ w₂ with h | rfl | h
  · rw [if_neg (by omega), if_pos h, if_pos (Or.inl rfl), if_neg (by omega), if_pos h,
      if_neg (by omega), zero_add, add_zero]
  · simp
  · rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl), if_neg (by omega),
      if_neg (by omega), if_pos h, zero_add, zero_add]

/-- `localFactor` in case (II) of Theorem B, `μ = 2 (w₁ + w₂)`, away from the excluded
input (two lines, `p = 2`): the term of the common vertex plus the two side terms. -/
theorem localFactor_two_mul_add (hp : ¬(t₁ = .line ∧ t₂ = .line ∧ p = 2)) :
    localFactor p t₁ w₁ t₂ w₂ (2 * (w₁ + w₂)) =
      (if w₁ = w₂ then sphere p (t₁.deg + t₂.deg) w₁ else 0) + sideCount p t₁ w₁ w₂ w₁ +
        sideCount p t₂ w₂ w₁ w₂ := by
  have h2 : 2 * (w₁ + w₂) / 2 = w₁ + w₂ := by omega
  -- by cases on the order of `w₁`, `w₂` and on the two types; with an edge `localFactor`
  -- is in its first regime (`ξ = w₁ + w₂`), without an edge in its second; for two lines
  -- the hypothesis excludes `p = 2`
  rcases lt_trichotomy w₁ w₂ with h | rfl | h
  · cases t₁ <;> cases t₂
    case line.line =>
      have hp' : p ≠ 2 := fun h2 => hp ⟨rfl, rfl, h2⟩
      simp [localFactor, sideCount, h, h.ne, h.le, h.not_gt, hp']
    all_goals simp [localFactor, sideCount, onLineCount, h, h.ne, h.not_gt, h.ne']
  · cases t₁ <;> cases t₂
    case line.line =>
      have hp' : p ≠ 2 := fun h2 => hp ⟨rfl, rfl, h2⟩
      simp [localFactor, sideCount, LocusType.deg, hp']
    all_goals simp [localFactor, sideCount, onLineCount, LocusType.deg]
  · cases t₁ <;> cases t₂
    case line.line =>
      have hp' : p ≠ 2 := fun h2 => hp ⟨rfl, rfl, h2⟩
      simp [localFactor, sideCount, h, h.le, h.not_gt, h.ne', hp']
    all_goals simp [localFactor, sideCount, onLineCount, h, h.ne, h.not_gt, h.ne']

/-- **Part 4 of `proofs/thm-tree-count.md`, `n = 0`.**  The closed form of Theorem 2 for
one common point is `localFactor` at `μ = 2 (w₁ + w₂)`, except for two lines when
`p = 2`. -/
theorem meetCount_zero_eq_localFactor (hp : ¬(t₁ = .line ∧ t₂ = .line ∧ p = 2)) :
    meetCount p t₁ w₁ t₂ w₂ 0 = localFactor p t₁ w₁ t₂ w₂ (2 * (w₁ + w₂)) := by
  rw [meetCount_zero, localFactor_two_mul_add hp]

/-- **Part 4 of `proofs/thm-tree-count.md`, `n > 0`, vertex/vertex.** -/
theorem meetCount_vertex_vertex {μ : ℕ} (h : 2 * (w₁ + w₂) ≤ μ) :
    meetCount p .vertex w₁ .vertex w₂ 0 = localFactor p .vertex w₁ .vertex w₂ μ := by
  -- the second regime of `localFactor`: `[w₁ = w₂] σ₀(w₁)`
  simp only [localFactor, reduceCtorEq, ↓reduceIte, add_zero]
  rw [if_neg (by omega), meetCount_zero]
  simp [sideCount, LocusType.deg]

/-- **Part 4 of `proofs/thm-tree-count.md`, `n ≥ 2`, edge/edge**: the same edge twice,
`m = 1`. -/
theorem meetCount_edge_edge {μ : ℕ} (h : 2 * (w₁ + w₂) + 2 ≤ μ) :
    meetCount p .edge w₁ .edge w₂ 1 = localFactor p .edge w₁ .edge w₂ μ := by
  -- the second regime of `localFactor`, since `μ ≥ 2 (w₁ + w₂) + 2`: `[w₁ = w₂] 2 p ^ w₁`
  simp only [localFactor, ↓reduceIte]
  rw [if_neg (by omega)]
  rcases lt_trichotomy w₁ w₂ with h | rfl | h
  · simp [meetCount, sideProfile, h, h.ne]
  · simp [meetCount, LocusType.deg, sphere_one]
  · simp [meetCount, sideProfile, h.not_gt, h.ne']

/-- **Part 4 of `proofs/thm-tree-count.md`, `n > 0`, edge/line**: the edge on the line,
`m = 1`. -/
theorem meetCount_edge_line {μ : ℕ} (h : 2 * (w₁ + w₂) < μ) :
    meetCount p .edge w₁ .line w₂ 1 = localFactor p .edge w₁ .line w₂ μ := by
  -- the second regime of `localFactor`: `onLineCount p 2 w₁ w₂`
  simp only [localFactor, reduceCtorEq, ↓reduceIte]
  rw [if_neg (by omega)]
  rcases lt_trichotomy w₁ w₂ with h | rfl | h
  · simp [meetCount, sideProfile, onLineCount, h, h.ne, h.not_gt]
  · simp [meetCount, onLineCount, LocusType.deg]
  · simp [meetCount, sideProfile, onLineCount, LocusType.profile, LocusType.deg, h,
      h.not_gt, h.ne']

/-- **Part 4 of `proofs/thm-tree-count.md`, `n > 0`, line/edge**: the edge on the line,
`m = 1`. -/
theorem meetCount_line_edge {μ : ℕ} (h : 2 * (w₁ + w₂) < μ) :
    meetCount p .line w₁ .edge w₂ 1 = localFactor p .line w₁ .edge w₂ μ := by
  -- the second regime of `localFactor`: `onLineCount p 2 w₂ w₁`
  simp only [localFactor, reduceCtorEq, ↓reduceIte]
  rw [if_neg (by omega)]
  rcases lt_trichotomy w₁ w₂ with h | rfl | h
  · simp [meetCount, sideProfile, onLineCount, LocusType.profile, LocusType.deg, h, h.ne,
      h.ne']
  · simp [meetCount, onLineCount, LocusType.deg]
  · simp [meetCount, sideProfile, onLineCount, h.ne, h.not_gt, h.ne']

/-- **Part 4 of `proofs/thm-tree-count.md`, `n > 0`, line/line**: two lines sharing `n`
edges, `m = n`. -/
theorem meetCount_line_line {μ : ℕ} (h : 2 * (w₁ + w₂) < μ) :
    meetCount p .line w₁ .line w₂ (μ - 2 * (w₁ + w₂)) =
      localFactor p .line w₁ .line w₂ μ := by
  -- the second regime of `localFactor`, and `μ ≠ 2 (w₁ + w₂)`
  simp only [localFactor, reduceCtorEq, ↓reduceIte, add_zero]
  rw [if_neg (by omega), if_neg (by omega)]
  rcases lt_trichotomy w₁ w₂ with h' | rfl | h'
  · simp [meetCount, sideProfile, LocusType.profile, LocusType.deg, h', h'.ne, h'.le]
  · -- `w₁ = w₂`: `2 σ₃(w) + (n - 1) σ₂(w)` on both sides
    rw [if_pos rfl, if_neg (by omega)]
    simp only [meetCount, LocusType.deg, ↓reduceIte]
    rw [if_neg (by omega)]
    exact add_comm _ _
  · simp [meetCount, sideProfile, LocusType.profile, LocusType.deg, h'.le, h'.not_gt,
      h'.ne']

/-! ### Test rows

The identities above at a few small inputs, by evaluation. -/

-- `n < 0`: a line and an edge at distance `1`, and at distance `2`
example : apartCount 3 .line 1 .edge 2 1 = localFactor 3 .line 1 .edge 2 4 := by decide
example : apartCount 3 .line 1 .edge 2 2 = localFactor 3 .line 1 .edge 2 2 := by decide
example : apartCount 2 .vertex 2 .line 0 1 = localFactor 2 .vertex 2 .line 0 2 := by decide
-- `n = 0`: a vertex on a line, an edge touching a line
example : meetCount 3 .vertex 2 .line 1 0 = localFactor 3 .vertex 2 .line 1 6 := by decide
example : meetCount 5 .edge 1 .line 2 0 = localFactor 5 .edge 1 .line 2 6 := by decide
-- `n > 0`: two lines sharing three edges, an edge on a line
example : meetCount 5 .line 1 .line 1 3 = localFactor 5 .line 1 .line 1 7 := by decide
example : meetCount 3 .edge 2 .line 1 1 = localFactor 3 .edge 2 .line 1 9 := by decide

end QuadraticOrder
