import QuadraticOrder.Extensions.LocalFactor

/-!
# Test vectors for the local factor, from direct enumeration

**Thesis.** Question 3.0.1 (research layer; not a statement of the thesis).

**Human-readable companion.** `proofs/q-3-0-1.md`, Theorem B and "Evidence".

**This file states/proves:** one `decide` fact per class `(p, t₁, w₁, t₂, w₂, μ)` met on a
grid of discriminant triples, with `p` dividing at least one conductor.  Each row is
realized by the triple `(d₁, d₂, x)` in the comment above it.

**Proof strategy.** No mathematics is proved here.  The right-hand side of each row is
the number of maximal orders of `M₂(ℚ_p)` containing `ℤ_p[τ₁, τ₂]` in which both
quadratic orders are optimally embedded, found by breadth-first search over lattices
(`tree_table` in `scripts/audit_singular_moduli.py`) — NOT by the closed form.  The rows
therefore pin `localFactor` to enumeration, independently of the case table it
transcribes.

**Status.** WP-L, test vectors only.
-/

namespace QuadraticOrder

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
