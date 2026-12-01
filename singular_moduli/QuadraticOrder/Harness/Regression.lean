import QuadraticOrder.Harness.Enumerate
import QuadraticOrder.RootCounting.TwoPower

/-!
# Regression vectors (ERRATA ground truth)

**Thesis.** Corrected Theorem 3.1.2* and Corollary 3.1.3*, specifically the
counterexamples and boundary cases in ERRATA E1, E2, and E5.

**Human-readable companion.** `proofs/lem-3-2-6.md`, `proofs/thm-3-1-2.md`,
and `proofs/cor-3-1-3.md` explain every family of rows and the formulas they pin.

**This file proves:** closed Boolean equalities for the square-root counts, for
the root counts of the defining polynomial `g` modulo `p^i` (one block per line
of the root-count table of `proofs/thm-3-1-2.md`, Lemma T), and for the total
and invertible counts returned by `Harness/Enumerate.lean` on the ERRATA data
set.

Every data point that exposed an error in the thesis — plus boundary and
maximal-order sanity rows — pinned as `native_decide` facts about the brute
enumerator.  If a frozen statement ever drifts from these numbers, the drift
is caught here, loudly, at build time.

Provenance: each row was verified by THREE independent computations — the two
enumeration methods recorded in `ERRATA.md` (normal-form and HNF-sublattice)
and this harness (validated row-by-row before commit).  See
`proofs/thm-3-1-2.md` and `proofs/cor-3-1-3.md` for the role each row plays.

`native_decide` trusts the Lean compiler; that is acceptable here because the
harness is a test oracle, not part of the proof development (see
`Harness/Enumerate.lean`, Trust model).

**Proof strategy.** Each example is normalized by the executable HNF
enumerator and discharged with `native_decide`; the rows are deliberately
redundant with the two independent computations recorded in `ERRATA.md`.

**Status.** WP-0 regression gate, extended by WP-B with the complete residual
exponent grid for the corrected two-adic square-root count, and by WP-F with
one block of root-count rows per line of the root-count table.  These vectors
are ground truth and must not be weakened to accommodate a later closed form.
-/

-- The harness is a test oracle, not part of the proof development; compiler
-- trust is acceptable here (see the module docstring).
set_option linter.style.nativeDecide false

namespace QuadraticOrder.Harness

/-! ## Square-root counts (Lemma 3.2.6, corrected two-adic branch) -/

-- Residual exponent one: every odd unit gives one residual root, hence `2^r` roots.
example : cardSqrts 2 (1 : ZMod 2) = 1 := by native_decide
example : cardSqrts 8 ((4 : ℤ) : ZMod 8) = 2 := by native_decide
example : cardSqrts 8 ((12 : ℤ) : ZMod 8) = 2 := by native_decide

-- Residual exponent two: precisely the units congruent to one modulo four contribute.
example : cardSqrts 4 (1 : ZMod 4) = 2 := by native_decide
example : cardSqrts 4 (3 : ZMod 4) = 0 := by native_decide
example : cardSqrts 16 ((4 : ℤ) : ZMod 16) = 4 := by native_decide
example : cardSqrts 16 ((12 : ℤ) : ZMod 16) = 0 := by native_decide

-- Residual exponent at least three: precisely the units congruent to one modulo eight.
example : cardSqrts 8 (1 : ZMod 8) = 4 := by native_decide
example : cardSqrts 8 (3 : ZMod 8) = 0 := by native_decide
example : cardSqrts 8 (5 : ZMod 8) = 0 := by native_decide
example : cardSqrts 8 (7 : ZMod 8) = 0 := by native_decide
example : cardSqrts 32 ((4 : ℤ) : ZMod 32) = 8 := by native_decide
example : cardSqrts 32 ((12 : ℤ) : ZMod 32) = 0 := by native_decide

-- The prime-uniform companion cases: odd valuation has no roots; zero has the stated count.
example : cardSqrts 8 (2 : ZMod 8) = 0 := by native_decide
example : cardSqrts 16 (0 : ZMod 16) = 4 := by native_decide

/-! ## Root counts of `g` modulo `p^i` (the root-count table, `proofs/thm-3-1-2.md` Lemma T)

One block per line T1–T9 of the table proved in `RootCounting/Order.lean`
(`v = valD4 d p`, `w = v_p(f)`).  The values are those of `root_count` in
`scripts/audit_counts.py`. -/

-- T1 (`i ≤ v`: `p^⌊i/2⌋`).  d = −48 (p = 2, v = 2), i = 2: 2;  d = −192 (p = 2, v = 4),
-- i = 4: 4;  d = −27 (p = 3, v = 3), i = 3: 3;  d = −36 (p = 3, v = 2), i = 2: 3.
example : rootCountBrute (-48) 4 = 2 := by native_decide
example : rootCountBrute (-192) 16 = 4 := by native_decide
example : rootCountBrute (-27) 27 = 3 := by native_decide
example : rootCountBrute (-36) 9 = 3 := by native_decide

-- T2 (`i > v`, `v` odd: `0`).  d = −27 (p = 3 ∣ D, v = 3), i = 4;
-- d = −32 (D = −8, p = 2, v = 3), i = 4.
example : rootCountBrute (-27) 81 = 0 := by native_decide
example : rootCountBrute (-32) 16 = 0 := by native_decide

-- T3 (`i > v`, `p` odd inert: `0`).  d = −36 (D = −4, p = 3, v = 2), i = 3;
-- d = −75 (D = −3, p = 5, v = 2), i = 3.
example : rootCountBrute (-36) 27 = 0 := by native_decide
example : rootCountBrute (-75) 125 = 0 := by native_decide

-- T4 (`i > v`, `p` odd split: `2p^w`).  d = −72 (D = −8, p = 3, w = 1, v = 2), i = 3, 4: 6;
-- d = −275 (D = −11, p = 5, w = 1, v = 2), i = 3: 10.
example : rootCountBrute (-72) 27 = 6 := by native_decide
example : rootCountBrute (-72) 81 = 6 := by native_decide
example : rootCountBrute (-275) 125 = 10 := by native_decide

-- T5 (`p = 2`, `D ≡ 4 (mod 8)`, `i = v + 1`: `2^w` — the ERRATA E2 term).
-- d = −16 (w = 1, v = 2), i = 3: 2;  d = −64 (w = 2, v = 4), i = 5: 4.
example : rootCountBrute (-16) 8 = 2 := by native_decide
example : rootCountBrute (-64) 32 = 4 := by native_decide

-- T6 (`p = 2`, `D ≡ 4 (mod 8)`, `i ≥ v + 2`: `0`).  d = −16, i = 4;  d = −64, i = 6.
example : rootCountBrute (-16) 16 = 0 := by native_decide
example : rootCountBrute (-64) 64 = 0 := by native_decide

-- T7 (`p = 2`, `D` odd, `i = v + 1`, `v + 2`: `2^{w−1}`, `2^w` — the ERRATA E1 terms).
-- d = −48 (w = 2, v = 2), i = 3, 4: 2, 4;  d = −192 (w = 3, v = 4), i = 5, 6: 4, 8;
-- d = −12 (w = 1, v = 0), i = 1, 2: 1, 2.
example : rootCountBrute (-48) 8 = 2 := by native_decide
example : rootCountBrute (-48) 16 = 4 := by native_decide
example : rootCountBrute (-192) 32 = 4 := by native_decide
example : rootCountBrute (-192) 64 = 8 := by native_decide
example : rootCountBrute (-12) 2 = 1 := by native_decide
example : rootCountBrute (-12) 4 = 2 := by native_decide

-- T8 (`p = 2`, `D ≡ 5 (mod 8)`, `i ≥ v + 3`: `0`).  d = −48, i = 5;  d = −192, i = 7;
-- d = −12, i = 3.
example : rootCountBrute (-48) 32 = 0 := by native_decide
example : rootCountBrute (-192) 128 = 0 := by native_decide
example : rootCountBrute (-12) 8 = 0 := by native_decide

-- T9 (`p = 2`, `D ≡ 1 (mod 8)`, `i ≥ v + 3`: `2^{w+1}`).
-- d = −112 (D = −7, w = 2, v = 2), i = 5, 6: 8;  d = −28 (w = 1, v = 0), i = 3: 4.
example : rootCountBrute (-112) 32 = 8 := by native_decide
example : rootCountBrute (-112) 64 = 8 := by native_decide
example : rootCountBrute (-28) 8 = 4 := by native_decide

/-! ## Total counts (Theorem 3.1.2*) -/

-- ERRATA E2: d = −16 (D = −4, w = 1), m odd — thesis said 1, corrected 2^{w+1}−1 = 3.
example : idealCountBrute (-16) 8 = 3 := by native_decide
example : idealCountBrute (-16) 32 = 3 := by native_decide

-- ERRATA E1: d = −48 (D = −3, w = 2, 2 inert) — thesis said 1, 3; corrected 3, 7.
example : idealCountBrute (-48) 8 = 3 := by native_decide
example : idealCountBrute (-48) 16 = 7 := by native_decide

-- ERRATA E1: d = −192 (w = 3, 2 inert), m = 5 — thesis said 3, corrected 7.
example : idealCountBrute (-192) 32 = 7 := by native_decide

-- Trivial branch (v ≥ m): d = −48, m = 2 (v = 2): Σ_{i≤1} 2^i = 3.
example : idealCountBrute (-48) 4 = 3 := by native_decide
-- d = −112 (D = −7, w = 2, 2 split), m = 2 = v: trivial branch, 3.
example : idealCountBrute (-112) 4 = 3 := by native_decide
-- Odd p rows: d = −27 (p = 3 ramified, v = 3 ≥ m = 3): 1 + 3 = 4.
example : idealCountBrute (-27) 27 = 4 := by native_decide
-- d = −72 (D = −8, f = 3, p = 3 split), m = 2 = v: trivial branch, 4.
example : idealCountBrute (-72) 9 = 4 := by native_decide
-- d = −36 (D = −4, f = 3, p = 3 inert), m = 2 = v: trivial branch, 4.
example : idealCountBrute (-36) 9 = 4 := by native_decide
-- d = −27, m = 2 < v = 3: 1 + 3 = 4;  d = −75 (D = −3, f = 5, p = 5 inert), m = 2 = v: 1 + 5 = 6.
example : idealCountBrute (-27) 9 = 4 := by native_decide
example : idealCountBrute (-75) 25 = 6 := by native_decide

-- The three case branches for `v < m` (WP-F; values also checked by `scripts/audit_counts.py`).
-- Split, `Σ_{i<w+ε} p^i + p^w(m+1−2w−ε)`:
-- d = −112 (p = 2, w = 2, v = 2), m = 5, 6: 3 + 8 = 11, 7 + 8 = 15;
-- d = −28 (D = −7, p = 2, w = 1, v = 0), m = 1, 2, 3: 1, 3, 5 (the tail vanishes at m = 1, 2);
-- d = −72 (p = 3, w = 1, v = 2), m = 3, 4: 1 + 6 = 7, 4 + 6 = 10.
example : idealCountBrute (-112) 32 = 11 := by native_decide
example : idealCountBrute (-112) 64 = 15 := by native_decide
example : idealCountBrute (-28) 2 = 1 := by native_decide
example : idealCountBrute (-28) 4 = 3 := by native_decide
example : idealCountBrute (-28) 8 = 5 := by native_decide
example : idealCountBrute (-72) 27 = 7 := by native_decide
example : idealCountBrute (-72) 81 = 10 := by native_decide
-- Inert, `Σ_{i<w+ε} p^i`: d = −36 (p = 3, w = 1, v = 2), m = 3, 4: 1, 4.
example : idealCountBrute (-36) 27 = 1 := by native_decide
example : idealCountBrute (-36) 81 = 4 := by native_decide
-- Ramified, `Σ_{i≤w} p^i`: d = −27 (p = 3, w = 1, v = 3), m = 4: 4;
-- d = −32 (D = −8, p = 2, w = 1, v = 3), m = 4, 5: 3;
-- d = −64 (D = −4, p = 2, w = 2, v = 4), m = 5, 6: 7 (m = 5 uses the E2 term).
example : idealCountBrute (-27) 81 = 4 := by native_decide
example : idealCountBrute (-32) 16 = 3 := by native_decide
example : idealCountBrute (-32) 32 = 3 := by native_decide
example : idealCountBrute (-64) 32 = 7 := by native_decide
example : idealCountBrute (-64) 64 = 7 := by native_decide

/-! ## Invertible counts (Corollary 3.1.3*) -/

-- Ramified, case branch: d = −16, m = 3: 2^w = 2 (exceeds the thesis's TOTAL of 1 — E2's
-- internal contradiction).
example : invertibleIdealCountBrute (-16) 8 = 2 := by native_decide
example : invertibleIdealCountBrute (-16) 32 = 2 := by native_decide

-- ERRATA E5 boundary (p = 2, D odd, m = v = 2w−2 → trivial branch):
-- d = −48, m = 2 → 2 (thesis regime gave 6 > total 3);
-- d = −112, m = 2 → 2 (thesis regime gave −2);
-- d = −192, m = 4 → 4 = 2^{m/2} (thesis regime gave 12 > total 7).
example : invertibleIdealCountBrute (-48) 4 = 2 := by native_decide
example : invertibleIdealCountBrute (-112) 4 = 2 := by native_decide
example : invertibleIdealCountBrute (-192) 16 = 4 := by native_decide

-- Inert, odd m: 0 (the case line missing from the thesis display, E6.1).
example : invertibleIdealCountBrute (-48) 8 = 0 := by native_decide
example : invertibleIdealCountBrute (-192) 32 = 0 := by native_decide

-- Inert, even m, case branch: d = −48, m = 4: 2^w + 2^{w−1} = 6
-- (corroborated by the 12 representations of 16 by the two reduced forms of disc −48).
example : invertibleIdealCountBrute (-48) 16 = 6 := by native_decide

-- Odd p boundary rows (m = v ≥ 2w → case branch; ERRATA E5 "do not harmonize"):
-- d = −72 (3 split), m = 2: (3 − 1)(2 + 1 − 2) = 2, NOT p^{m/2} = 3;
-- d = −36 (3 inert), m = 2: 3 + 1 = 4;
-- d = −27 (3 ramified), m = 3: 3.
example : invertibleIdealCountBrute (-72) 9 = 2 := by native_decide
example : invertibleIdealCountBrute (-36) 9 = 4 := by native_decide
example : invertibleIdealCountBrute (-27) 27 = 3 := by native_decide

/-! ## Maximal-order sanity rows (Proposition 3.1.1; f = 1, every ideal invertible) -/

-- d = −4: 5 splits (m + 1 = 3); 3 inert, m = 2 (count 1).
example : idealCountBrute (-4) 25 = 3 := by native_decide
example : idealCountBrute (-4) 9 = 1 := by native_decide
example : invertibleIdealCountBrute (-4) 25 = 3 := by native_decide
example : invertibleIdealCountBrute (-4) 9 = 1 := by native_decide
-- d = −3: 7 splits (m + 1 = 3).
example : idealCountBrute (-3) 49 = 3 := by native_decide

end QuadraticOrder.Harness
