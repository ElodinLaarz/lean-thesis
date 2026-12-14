import QuadraticOrder.Extensions.HilbertSymbol.Odd
import QuadraticOrder.Extensions.HilbertSymbol.Two

/-!
# The Hilbert symbol: the classical criterion for the computable symbol

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem 1 of `proofs/thm-local-pair.md`: for a prime `p` and nonzero integers `a`, `b`,
the symbol `hilbertSym p a b` of `Extensions/GlobalFormula.lean` — defined by the explicit
formulas with Legendre symbols for odd `p` and with the residues modulo `8` for `p = 2` —
is `1` if and only if `z² = a x² + b y²` has a solution `(x, y, z) ≠ (0, 0, 0)` in `ℤ_p`
([Serre, *A Course in Arithmetic*, Ch. III, Thm. 1]).  So the condition
`(d₁, -m_x)_p = 1` of Definition 1 of `proofs/q-3-0-1.md`, as the function
`localFactorAt` evaluates it, is the Hilbert symbol condition.

**Human-readable companion.** `proofs/thm-local-pair.md`, Theorem 1 and Section 5.

**This file proves** (in the namespace `QuadraticOrder`):

* `hilbertSym_eq_one_iff_hasZero` — Theorem 1, with the predicate `HasZero`
* `hilbertSym_eq_one_iff` — Theorem 1, with the equation written out

**Proof strategy.** The two cases `p ≠ 2` (`HilbertSymbol/Odd.lean`) and `p = 2`
(`HilbertSymbol/Two.lean`); the common tools are in `HilbertSymbol/Zero.lean`.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N7d) proved.
-/

namespace QuadraticOrder

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem 1 of `proofs/thm-local-pair.md`**, with the predicate `HasZero`: for
nonzero integers `a`, `b`, the symbol `hilbertSym p a b` is `1` if and only if the pair
`(a, b)` has a zero in `ℤ_p`. -/
theorem hilbertSym_eq_one_iff_hasZero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym p a b = 1 ↔ HasZero (a : ℤ_[p]) (b : ℤ_[p]) := by
  by_cases hp : p = 2
  · subst hp
    exact hilbertSym_two_eq_one_iff ha hb
  · exact hilbertSym_eq_one_iff_of_ne_two hp ha hb

/-- **Theorem 1 of `proofs/thm-local-pair.md`: the classical criterion** ([Serre, *A
Course in Arithmetic*, Ch. III, Thm. 1]).  Let `p` be a prime and `a`, `b` nonzero
integers.  The computable Hilbert symbol `hilbertSym p a b` is `1` if and only if the
equation `z² = a x² + b y²` has a solution `(x, y, z) ≠ (0, 0, 0)` in `ℤ_p`. -/
theorem hilbertSym_eq_one_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym p a b = 1 ↔
      ∃ x y z : ℤ_[p], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 :=
  hilbertSym_eq_one_iff_hasZero ha hb

end QuadraticOrder
