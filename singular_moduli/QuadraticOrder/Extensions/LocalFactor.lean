import Mathlib.Data.Nat.Notation

/-!
# The local factor at a prime for simultaneous optimal embeddings (Question 3.0.1)

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
The thesis asks for a reformulation of the count `𝔄(N)` of Theorem 2.4.2
([LV15b, Thm 1.5]) that stays valid when `m` is not coprime to the conductor of `d₁`.

**Human-readable companion.** `proofs/q-3-0-1.md` (Definition 1, Theorem B).

**This file states/proves:**

* `LocusType`, `LocusType.deg` — the type of the maximal-order locus of a quadratic
  algebra in the tree of `PGL₂(ℚ_p)`: a vertex (`p` inert), an edge (`p` ramified), a
  line (`p` split)
* `sphere p k h` — the number of vertices at height `h` above a vertex of degree `k` of
  a subtree of the `(p+1)`-regular tree
* `sideCount`, `onLineCount` — the two auxiliary counts of the case table: vertices
  hanging off the far part of a locus, and off a line carrying a vertex or an edge
* `localFactor p t₁ w₁ t₂ w₂ μ` — the closed form of Theorem B: the number of vertices
  at distance `w₁` from a locus of type `t₁` and `w₂` from a locus of type `t₂`, the two
  loci being in the relative position determined by `μ = v_p(m)`
* regression rows: one `decide` fact per class `(p, t₁, w₁, t₂, w₂, μ)` met on a grid of
  discriminant triples, whose right-hand sides are the counts found by DIRECT
  ENUMERATION of the maximal orders of `M₂(ℚ_p)` containing `ℤ_p[τ₁, τ₂]`
  (`tree_table` in `scripts/audit_singular_moduli.py`), not by the closed form

**Proof strategy.** Nothing is proved here beyond the rows.  The definition transcribes
the case table of Theorem B (cases (I), (II), (III) of the companion); the companion
proves that table from the geometry of the tree and audits it numerically.  Formalizing
Theorem B needs the Bruhat–Tits tree of lattices, which is not on the Mathlib pin
(see `WORKPLAN.md`, WP-L).

**Divergence from thesis.** Not in the thesis.  On the combinations of
`(t₁, w₁, t₂, w₂, μ)` for which Definition 1 of the companion places no pair of loci —
they do not occur for an actual pair of embedded orders (companion, Lemma 1) —
`localFactor` is `0`, as in Definition 1.  With `n = μ − 2(w₁ + w₂)` these are: `n < 0`
with `μ` odd; `n > 0` with types vertex/edge or vertex/line; `n = 1` with types
edge/edge; and `n = 0`, `p = 2`, types line/line (two lines crossing in a single vertex
need four directions at a vertex of degree three).

**Status.** WP-L, definition and test vectors only.
-/

namespace QuadraticOrder

/-- The shape of the set of vertices of the Bruhat–Tits tree of `PGL₂(ℚ_p)` at which the
maximal order of a quadratic étale subalgebra `K ⊂ M₂(ℚ_p)` is contained in the vertex
order: one vertex if `K` is the unramified field, the two ends of an edge if `K` is a
ramified field, a line if `K ≅ ℚ_p × ℚ_p`. -/
inductive LocusType
  | vertex
  | edge
  | line
  deriving DecidableEq, Repr

/-- The degree of a vertex of a locus inside the locus: `0`, `1`, `2`. -/
def LocusType.deg : LocusType → ℕ
  | .vertex => 0
  | .edge => 1
  | .line => 2

/-- The number of vertices of the `(p+1)`-regular tree at distance `h` from a vertex `y`
of a subtree `Y` whose nearest point of `Y` is `y`, when `y` has degree `k` in `Y`:
`1` for `h = 0` and `(p + 1 − k)·p^(h−1)` for `h ≥ 1`. -/
def sphere (p k h : ℕ) : ℕ :=
  if h = 0 then 1 else (p + 1 - k) * p ^ (h - 1)

/-- Contribution of the points of a locus of type `t` lying at distance `a − b ≥ 1`
(inside the locus) from the point where the other locus attaches: the vertices hanging
off them at height `w`.  An edge has one such point, at distance `1`; a line has two at
every distance; a vertex has none. -/
def sideCount (p : ℕ) (t : LocusType) (w a b : ℕ) : ℕ :=
  match t with
  | .vertex => 0
  | .edge => if a = b + 1 then p ^ w else 0
  | .line => if b < a then 2 * sphere p 2 w else 0

/-- A point-like locus (`npts = 1` for a vertex, `2` for an edge) lying on a line:
vertices at distance `wp` from it and `wl` from the line. -/
def onLineCount (p npts wp wl : ℕ) : ℕ :=
  if wp = wl then npts * sphere p 2 wp else if wl < wp then 2 * sphere p 2 wl else 0

/-- **The local factor** `N_p(t₁, w₁; t₂, w₂; μ)` of `proofs/q-3-0-1.md`, Theorem B.

For discriminants `d₁, d₂` with `w_i = v_p(cond d_i)`, types `t_i` given by the splitting
of `p` in `ℚ(√d_i)`, and `μ = v_p(m)`, `m = (d₁d₂ − x²)/4`, this is the number of maximal
orders of `M₂(ℚ_p)` in which `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded (when
the Hilbert symbol `(d₁, −m)_p` is `1`).  Write `n = μ − 2(w₁ + w₂)`.

* `n < 0` (case (I)): the loci are disjoint, at distance `−n/2`; `μ` must be even.
* `n = 0` (case (II)): the loci share one vertex.
* `n > 0` (case (III)): the loci coincide (vertex/vertex, edge/edge), the edge lies on
  the line, or the two lines share `n` edges.

The value is `0` on the inputs for which no such position exists (listed in the module
docstring). -/
def localFactor (p : ℕ) (t₁ : LocusType) (w₁ : ℕ) (t₂ : LocusType) (w₂ : ℕ) (μ : ℕ) : ℕ :=
  let e₁ := if t₁ = .edge then 1 else 0
  let e₂ := if t₂ = .edge then 1 else 0
  if μ < 2 * (w₁ + w₂) + e₁ + e₂ then
    -- the loci are disjoint as point sets (an edge being placed at its midpoint)
    if μ % 2 = 1 then 0
    else
      let ξ := μ / 2
      if w₁ + w₂ < ξ then 0
      else if ξ = w₁ + w₂ then
        -- case (II) with an edge involved: one common vertex
        (if w₁ = w₂ then sphere p (t₁.deg + t₂.deg) w₁ else 0)
          + sideCount p t₁ w₁ w₂ w₁ + sideCount p t₂ w₂ w₁ w₂
      else
        -- case (I): a bridge of `w₁ + w₂ − ξ` edges; solutions on it have height `ξ/2`
        (if ξ % 2 = 0 ∧ ξ / 2 ≤ min w₁ w₂ then
          if ξ / 2 < w₁ ∧ ξ / 2 < w₂ then sphere p 2 (ξ / 2)
          else if ξ / 2 = w₁ then sphere p (1 + t₁.deg) (ξ / 2)
          else sphere p (1 + t₂.deg) (ξ / 2)
        else 0)
          + sideCount p t₁ w₁ ξ (2 * w₁) + sideCount p t₂ w₂ ξ (2 * w₂)
  else
    -- the loci meet: cases (II) without an edge, and (III)
    match t₁, t₂ with
    | .vertex, .vertex => if w₁ = w₂ then sphere p 0 w₁ else 0
    | .edge, .edge => if w₁ = w₂ then 2 * p ^ w₁ else 0
    | .line, .line =>
        -- two lines cannot cross in a single vertex when `p = 2`
        if μ = 2 * (w₁ + w₂) ∧ p = 2 then 0
        else if w₁ = w₂ then
          if μ = 2 * (w₁ + w₂) then sphere p 4 w₁
          else (μ - 2 * (w₁ + w₂) - 1) * sphere p 2 w₁ + 2 * sphere p 3 w₁
        else 2 * sphere p 2 (min w₁ w₂)
    | .vertex, .edge => 0
    | .edge, .vertex => 0
    -- a vertex on a line occurs only for `n = 0` (companion, Lemma 1 (3))
    | .vertex, .line => if μ = 2 * (w₁ + w₂) then onLineCount p 1 w₁ w₂ else 0
    | .line, .vertex => if μ = 2 * (w₁ + w₂) then onLineCount p 1 w₂ w₁ else 0
    | .edge, .line => onLineCount p 2 w₁ w₂
    | .line, .edge => onLineCount p 2 w₂ w₁

/-! ## Special cases named in the companion (Theorem B (a)–(d)) -/

-- (a) both orders maximal at `p`: Gross–Zagier and Dorman.  Split/split gives `1 + μ`.
example : localFactor 5 .line 0 .line 0 3 = 4 := by decide
example : localFactor 7 .vertex 0 .vertex 0 2 = 1 := by decide
example : localFactor 3 .edge 0 .line 0 1 = 2 := by decide
-- (b) `p ∣ cond(d₂)` only: the factors of [LV15b, Prop. 7.12].
example : localFactor 3 .line 0 .vertex 2 2 = 2 := by decide
example : localFactor 3 .vertex 0 .line 1 2 = 0 := by decide
example : localFactor 3 .edge 0 .line 2 2 = 1 := by decide
example : localFactor 3 .edge 0 .line 2 4 = 0 := by decide
-- (c) `p ∣ cond(d₁)` only — the case excluded in [LV15b, Thm 1.5]: the same values with
-- the roles exchanged, which are the factors of [LV15b, Conj. 1.7].
example : localFactor 3 .vertex 2 .line 0 2 = 2 := by decide
example : localFactor 3 .line 1 .vertex 0 2 = 0 := by decide
example : localFactor 3 .line 2 .edge 0 2 = 1 := by decide
-- inputs with no position (Definition 1): the value is `0`.
example : localFactor 3 .vertex 2 .line 1 8 = 0 := by decide
example : localFactor 2 .line 0 .line 0 0 = 0 := by decide
example : localFactor 2 .line 1 .line 2 6 = 0 := by decide
example : localFactor 3 .edge 1 .edge 1 5 = 0 := by decide
example : localFactor 3 .vertex 1 .edge 1 6 = 0 := by decide
-- (d) `p` divides both conductors — outside [LV15b, Conj. 1.7].
example : localFactor 3 .vertex 1 .vertex 1 6 = 4 := by decide
example : localFactor 3 .edge 1 .edge 1 6 = 6 := by decide
example : localFactor 5 .line 1 .line 1 7 = 2 * 4 + 2 * 3 := by decide

/-! ## Regression rows from direct enumeration

Each row is a class `(p, t₁, w₁, t₂, w₂, μ)` realized by the triple `(d₁, d₂, x)` in the
comment, with `p` dividing at least one conductor.  The right-hand side is the number of
maximal orders of `M₂(ℚ_p)` containing `ℤ_p[τ₁, τ₂]` with both orders optimal, found by
breadth-first search over lattices (`tree_table` in `scripts/audit_singular_moduli.py`). -/

-- d₁ = -20, d₂ = -16, x = 4
example : localFactor 2 .edge 0 .edge 1 2 = 1 := by decide
-- d₁ = -24, d₂ = -16, x = 0
example : localFactor 2 .edge 0 .edge 1 5 = 0 := by decide
-- d₁ = -20, d₂ = -16, x = 24
example : localFactor 2 .edge 0 .edge 1 6 = 0 := by decide
-- d₁ = -36, d₂ = -16, x = 56
example : localFactor 2 .edge 0 .edge 1 7 = 0 := by decide
-- d₁ = -36, d₂ = -16, x = 40
example : localFactor 2 .edge 0 .edge 1 8 = 0 := by decide
-- d₁ = -68, d₂ = -16, x = 56
example : localFactor 2 .edge 0 .edge 1 9 = 0 := by decide
-- d₁ = -68, d₂ = -64, x = 4
example : localFactor 2 .edge 0 .edge 2 2 = 1 := by decide
-- d₁ = -68, d₂ = -64, x = 8
example : localFactor 2 .edge 0 .edge 2 4 = 0 := by decide
-- d₁ = -36, d₂ = -28, x = 0
example : localFactor 2 .edge 0 .line 1 2 = 1 := by decide
-- d₁ = -36, d₂ = -28, x = 4
example : localFactor 2 .edge 0 .line 1 3 = 0 := by decide
-- d₁ = -20, d₂ = -12, x = 0
example : localFactor 2 .edge 0 .vertex 1 2 = 1 := by decide
-- d₁ = -52, d₂ = -48, x = 4
example : localFactor 2 .edge 0 .vertex 2 2 = 1 := by decide
-- d₁ = -52, d₂ = -48, x = 0
example : localFactor 2 .edge 0 .vertex 2 4 = 0 := by decide
-- d₁ = -16, d₂ = -4, x = 4
example : localFactor 2 .edge 1 .edge 0 2 = 1 := by decide
-- d₁ = -16, d₂ = -8, x = 16
example : localFactor 2 .edge 1 .edge 0 5 = 0 := by decide
-- d₁ = -32, d₂ = -8, x = 32
example : localFactor 2 .edge 1 .edge 0 6 = 0 := by decide
-- d₁ = -16, d₂ = -4, x = 24
example : localFactor 2 .edge 1 .edge 0 7 = 0 := by decide
-- d₁ = -32, d₂ = -8, x = 48
example : localFactor 2 .edge 1 .edge 0 9 = 0 := by decide
-- d₁ = -32, d₂ = -16, x = 4
example : localFactor 2 .edge 1 .edge 1 2 = 0 := by decide
-- d₁ = -32, d₂ = -16, x = 8
example : localFactor 2 .edge 1 .edge 1 4 = 1 := by decide
-- d₁ = -32, d₂ = -16, x = 32
example : localFactor 2 .edge 1 .edge 1 7 = 4 := by decide
-- d₁ = -16, d₂ = -7, x = 0
example : localFactor 2 .edge 1 .line 0 2 = 2 := by decide
-- d₁ = -16, d₂ = -7, x = 4
example : localFactor 2 .edge 1 .line 0 3 = 2 := by decide
-- d₁ = -32, d₂ = -28, x = 4
example : localFactor 2 .edge 1 .line 1 2 = 0 := by decide
-- d₁ = -32, d₂ = -28, x = 8
example : localFactor 2 .edge 1 .line 1 4 = 0 := by decide
-- d₁ = -32, d₂ = -28, x = 0
example : localFactor 2 .edge 1 .line 1 5 = 2 := by decide
-- d₁ = -16, d₂ = -3, x = 0
example : localFactor 2 .edge 1 .vertex 0 2 = 0 := by decide
-- d₁ = -16, d₂ = -12, x = 4
example : localFactor 2 .edge 1 .vertex 1 2 = 0 := by decide
-- d₁ = -16, d₂ = -12, x = 0
example : localFactor 2 .edge 1 .vertex 1 4 = 2 := by decide
-- d₁ = -64, d₂ = -4, x = 4
example : localFactor 2 .edge 2 .edge 0 2 = 1 := by decide
-- d₁ = -64, d₂ = -4, x = 8
example : localFactor 2 .edge 2 .edge 0 4 = 0 := by decide
-- d₁ = -64, d₂ = -8, x = 32
example : localFactor 2 .edge 2 .edge 0 7 = 0 := by decide
-- d₁ = -64, d₂ = -20, x = 48
example : localFactor 2 .edge 2 .edge 0 8 = 0 := by decide
-- d₁ = -64, d₂ = -4, x = 48
example : localFactor 2 .edge 2 .edge 0 9 = 0 := by decide
-- d₁ = -64, d₂ = -16, x = 4
example : localFactor 2 .edge 2 .edge 1 2 = 0 := by decide
-- d₁ = -64, d₂ = -16, x = 8
example : localFactor 2 .edge 2 .edge 1 4 = 1 := by decide
-- d₁ = -64, d₂ = -16, x = 16
example : localFactor 2 .edge 2 .edge 1 6 = 2 := by decide
-- d₁ = -64, d₂ = -32, x = 64
example : localFactor 2 .edge 2 .edge 1 9 = 0 := by decide
-- d₁ = -64, d₂ = -7, x = 4
example : localFactor 2 .edge 2 .line 0 2 = 2 := by decide
-- d₁ = -64, d₂ = -7, x = 0
example : localFactor 2 .edge 2 .line 0 4 = 2 := by decide
-- d₁ = -64, d₂ = -28, x = 4
example : localFactor 2 .edge 2 .line 1 2 = 0 := by decide
-- d₁ = -64, d₂ = -28, x = 8
example : localFactor 2 .edge 2 .line 1 4 = 0 := by decide
-- d₁ = -64, d₂ = -28, x = 0
example : localFactor 2 .edge 2 .line 1 6 = 2 := by decide
-- d₁ = -64, d₂ = -28, x = 16
example : localFactor 2 .edge 2 .line 1 7 = 2 := by decide
-- d₁ = -64, d₂ = -12, x = 4
example : localFactor 2 .edge 2 .vertex 1 2 = 0 := by decide
-- d₁ = -64, d₂ = -12, x = 8
example : localFactor 2 .edge 2 .vertex 1 4 = 2 := by decide
-- d₁ = -64, d₂ = -12, x = 0
example : localFactor 2 .edge 2 .vertex 1 6 = 0 := by decide
-- d₁ = -64, d₂ = -48, x = 4
example : localFactor 2 .edge 2 .vertex 2 2 = 0 := by decide
-- d₁ = -64, d₂ = -48, x = 8
example : localFactor 2 .edge 2 .vertex 2 4 = 1 := by decide
-- d₁ = -64, d₂ = -48, x = 16
example : localFactor 2 .edge 2 .vertex 2 6 = 0 := by decide
-- d₁ = -64, d₂ = -48, x = 0
example : localFactor 2 .edge 2 .vertex 2 8 = 4 := by decide
-- d₁ = -28, d₂ = -16, x = 4
example : localFactor 2 .line 1 .edge 1 2 = 0 := by decide
-- d₁ = -28, d₂ = -16, x = 0
example : localFactor 2 .line 1 .edge 1 4 = 0 := by decide
-- d₁ = -28, d₂ = -16, x = 8
example : localFactor 2 .line 1 .edge 1 5 = 2 := by decide
-- d₁ = -60, d₂ = -28, x = 0
example : localFactor 2 .line 1 .line 1 2 = 0 := by decide
-- d₁ = -60, d₂ = -28, x = 4
example : localFactor 2 .line 1 .line 1 5 = 0 := by decide
-- d₁ = -60, d₂ = -28, x = 20
example : localFactor 2 .line 1 .line 1 6 = 1 := by decide
-- d₁ = -60, d₂ = -28, x = 12
example : localFactor 2 .line 1 .line 1 7 = 2 := by decide
-- d₁ = -60, d₂ = -28, x = 52
example : localFactor 2 .line 1 .line 1 8 = 3 := by decide
-- d₁ = -28, d₂ = -12, x = 0
example : localFactor 2 .line 1 .vertex 1 2 = 0 := by decide
-- d₁ = -28, d₂ = -12, x = 4
example : localFactor 2 .line 1 .vertex 1 4 = 1 := by decide
-- d₁ = -60, d₂ = -48, x = 4
example : localFactor 2 .line 1 .vertex 2 2 = 0 := by decide
-- d₁ = -60, d₂ = -48, x = 0
example : localFactor 2 .line 1 .vertex 2 4 = 0 := by decide
-- d₁ = -60, d₂ = -48, x = 8
example : localFactor 2 .line 1 .vertex 2 6 = 2 := by decide
-- d₁ = -44, d₂ = -16, x = 4
example : localFactor 2 .vertex 1 .edge 1 2 = 0 := by decide
-- d₁ = -44, d₂ = -16, x = 0
example : localFactor 2 .vertex 1 .edge 1 4 = 2 := by decide
-- d₁ = -44, d₂ = -28, x = 0
example : localFactor 2 .vertex 1 .line 1 2 = 0 := by decide
-- d₁ = -44, d₂ = -28, x = 4
example : localFactor 2 .vertex 1 .line 1 4 = 1 := by decide
-- d₁ = -44, d₂ = -12, x = 0
example : localFactor 2 .vertex 1 .vertex 1 2 = 0 := by decide
-- d₁ = -44, d₂ = -12, x = 28
example : localFactor 2 .vertex 1 .vertex 1 6 = 3 := by decide
-- d₁ = -44, d₂ = -12, x = 60
example : localFactor 2 .vertex 1 .vertex 1 8 = 3 := by decide
-- d₁ = -44, d₂ = -12, x = 68
example : localFactor 2 .vertex 1 .vertex 1 10 = 3 := by decide
-- d₁ = -48, d₂ = -16, x = 4
example : localFactor 2 .vertex 2 .edge 1 2 = 0 := by decide
-- d₁ = -48, d₂ = -16, x = 8
example : localFactor 2 .vertex 2 .edge 1 4 = 1 := by decide
-- d₁ = -48, d₂ = -16, x = 0
example : localFactor 2 .vertex 2 .edge 1 6 = 2 := by decide
-- d₁ = -48, d₂ = -28, x = 4
example : localFactor 2 .vertex 2 .line 1 2 = 0 := by decide
-- d₁ = -48, d₂ = -28, x = 0
example : localFactor 2 .vertex 2 .line 1 4 = 0 := by decide
-- d₁ = -48, d₂ = -28, x = 8
example : localFactor 2 .vertex 2 .line 1 6 = 2 := by decide
-- d₁ = -48, d₂ = -12, x = 4
example : localFactor 2 .vertex 2 .vertex 1 2 = 0 := by decide
-- d₁ = -48, d₂ = -12, x = 0
example : localFactor 2 .vertex 2 .vertex 1 4 = 2 := by decide
-- d₁ = -48, d₂ = -12, x = 40
example : localFactor 2 .vertex 2 .vertex 1 8 = 0 := by decide
-- d₁ = -39, d₂ = -27, x = 3
example : localFactor 3 .edge 0 .edge 1 2 = 1 := by decide
-- d₁ = -51, d₂ = -27, x = 27
example : localFactor 3 .edge 0 .edge 1 4 = 0 := by decide
-- d₁ = -39, d₂ = -27, x = 45
example : localFactor 3 .edge 0 .edge 1 5 = 0 := by decide
-- d₁ = -39, d₂ = -27, x = 63
example : localFactor 3 .edge 0 .edge 1 6 = 0 := by decide
-- d₁ = -75, d₂ = -72, x = 6
example : localFactor 3 .edge 0 .line 1 2 = 1 := by decide
-- d₁ = -75, d₂ = -72, x = 0
example : localFactor 3 .edge 0 .line 1 3 = 0 := by decide
-- d₁ = -39, d₂ = -36, x = 6
example : localFactor 3 .edge 0 .vertex 1 2 = 1 := by decide
-- d₁ = -27, d₂ = -3, x = 3
example : localFactor 3 .edge 1 .edge 0 2 = 1 := by decide
-- d₁ = -27, d₂ = -15, x = 27
example : localFactor 3 .edge 1 .edge 0 4 = 0 := by decide
-- d₁ = -27, d₂ = -3, x = 63
example : localFactor 3 .edge 1 .edge 0 5 = 0 := by decide
-- d₁ = -27, d₂ = -8, x = 6
example : localFactor 3 .edge 1 .line 0 2 = 2 := by decide
-- d₁ = -27, d₂ = -8, x = 0
example : localFactor 3 .edge 1 .line 0 3 = 2 := by decide
-- d₁ = -27, d₂ = -4, x = 6
example : localFactor 3 .edge 1 .vertex 0 2 = 0 := by decide
-- d₁ = -32, d₂ = -27, x = 6
example : localFactor 3 .line 0 .edge 1 2 = 2 := by decide
-- d₁ = -32, d₂ = -27, x = 0
example : localFactor 3 .line 0 .edge 1 3 = 2 := by decide
-- d₁ = -80, d₂ = -72, x = 0
example : localFactor 3 .line 0 .line 1 2 = 2 := by decide
-- d₁ = -80, d₂ = -72, x = 6
example : localFactor 3 .line 0 .line 1 3 = 2 := by decide
-- d₁ = -80, d₂ = -72, x = 24
example : localFactor 3 .line 0 .line 1 4 = 2 := by decide
-- d₁ = -80, d₂ = -72, x = 30
example : localFactor 3 .line 0 .line 1 5 = 2 := by decide
-- d₁ = -44, d₂ = -36, x = 0
example : localFactor 3 .line 0 .vertex 1 2 = 2 := by decide
-- d₁ = -72, d₂ = -3, x = 6
example : localFactor 3 .line 1 .edge 0 2 = 1 := by decide
-- d₁ = -72, d₂ = -3, x = 0
example : localFactor 3 .line 1 .edge 0 3 = 0 := by decide
-- d₁ = -72, d₂ = -27, x = 6
example : localFactor 3 .line 1 .edge 1 2 = 0 := by decide
-- d₁ = -72, d₂ = -27, x = 18
example : localFactor 3 .line 1 .edge 1 4 = 1 := by decide
-- d₁ = -72, d₂ = -27, x = 0
example : localFactor 3 .line 1 .edge 1 5 = 4 := by decide
-- d₁ = -72, d₂ = -8, x = 0
example : localFactor 3 .line 1 .line 0 2 = 2 := by decide
-- d₁ = -72, d₂ = -8, x = 6
example : localFactor 3 .line 1 .line 0 3 = 2 := by decide
-- d₁ = -72, d₂ = -8, x = 30
example : localFactor 3 .line 1 .line 0 4 = 2 := by decide
-- d₁ = -72, d₂ = -11, x = 42
example : localFactor 3 .line 1 .line 0 5 = 2 := by decide
-- d₁ = -72, d₂ = -20, x = 66
example : localFactor 3 .line 1 .line 0 6 = 2 := by decide
-- d₁ = -72, d₂ = -4, x = 0
example : localFactor 3 .line 1 .vertex 0 2 = 0 := by decide
-- d₁ = -72, d₂ = -36, x = 6
example : localFactor 3 .line 1 .vertex 1 2 = 0 := by decide
-- d₁ = -72, d₂ = -36, x = 0
example : localFactor 3 .line 1 .vertex 1 4 = 2 := by decide
-- d₁ = -28, d₂ = -27, x = 6
example : localFactor 3 .vertex 0 .edge 1 2 = 0 := by decide
-- d₁ = -76, d₂ = -72, x = 0
example : localFactor 3 .vertex 0 .line 1 2 = 0 := by decide
-- d₁ = -40, d₂ = -36, x = 0
example : localFactor 3 .vertex 0 .vertex 1 2 = 0 := by decide
-- d₁ = -40, d₂ = -36, x = 12
example : localFactor 3 .vertex 0 .vertex 1 4 = 0 := by decide
-- d₁ = -40, d₂ = -36, x = 66
example : localFactor 3 .vertex 0 .vertex 1 6 = 0 := by decide
-- d₁ = -36, d₂ = -3, x = 6
example : localFactor 3 .vertex 1 .edge 0 2 = 1 := by decide
-- d₁ = -36, d₂ = -27, x = 6
example : localFactor 3 .vertex 1 .edge 1 2 = 0 := by decide
-- d₁ = -36, d₂ = -27, x = 18
example : localFactor 3 .vertex 1 .edge 1 4 = 3 := by decide
-- d₁ = -63, d₂ = -36, x = 6
example : localFactor 3 .vertex 1 .vertex 1 2 = 0 := by decide
-- d₁ = -63, d₂ = -36, x = 0
example : localFactor 3 .vertex 1 .vertex 1 4 = 4 := by decide
-- d₁ = -63, d₂ = -36, x = 72
example : localFactor 3 .vertex 1 .vertex 1 6 = 4 := by decide
-- d₁ = -80, d₂ = -75, x = 10
example : localFactor 5 .edge 0 .vertex 1 2 = 1 := by decide
-- d₁ = -76, d₂ = -75, x = 0
example : localFactor 5 .line 0 .vertex 1 2 = 2 := by decide
-- d₁ = -75, d₂ = -15, x = 5
example : localFactor 5 .vertex 1 .edge 0 2 = 1 := by decide
-- d₁ = -75, d₂ = -4, x = 0
example : localFactor 5 .vertex 1 .line 0 2 = 2 := by decide
-- d₁ = -75, d₂ = -3, x = 5
example : localFactor 5 .vertex 1 .vertex 0 2 = 0 := by decide
-- d₁ = -75, d₂ = -7, x = 55
example : localFactor 5 .vertex 1 .vertex 0 4 = 0 := by decide

end QuadraticOrder
