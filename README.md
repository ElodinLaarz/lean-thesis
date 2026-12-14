# lean-thesis

Formalization of *Singular Moduli and the Ideal Class Group*
(C. Geiger, MSc thesis, University of Washington, 2020) in Lean 4 / Mathlib.

**Written proof (PDF):** [blueprint.pdf](blueprint.pdf) (compiled blueprint covering the
corrected Chapter 3 proofs, the answer to Question 3.0.1, and the Lean correspondence
appendix).

## Status (2026-12-02)

- **Done and sorry-free:** the order `O_d`, its coordinates, conjugation and norm (it is
  an integral domain); prime classification over `p` (odd `p`) and the unique prime over
  a conductor prime (all `p`); the index layer
  (finiteness, CRT multiplicativity, the primary bridge); units for `d < −4`; and
  Lemma 3.2.6 — square-root counts mod `p^s` for **every** prime, in the corrected
  2-adic form; Lemma 3.2.4's normal form, for every prime; Proposition 3.1.1; and both
  headline theorems — **Theorem 3.1.2\*** (all ideals of norm `p^m` at a conductor
  prime) and **Corollary 3.1.3\*** (the invertible ones), in their corrected forms —
  with the glue to arbitrary norms; and the localization lemmas 3.2.2, 3.2.7, 3.2.8 with
  "invertible ⟺ locally principal". **All of Chapter 3 is proved: the library contains
  no `sorry`,** and every headline depends only on the three standard axioms.
- **Not formalized:** Chapter 2 (the Gross–Zagier, Dorman and Lauter–Viray statements),
  and the theorems of the research layer below, of which only the closed forms are Lean
  definitions.
- **Question 3.0.1 has an answer** ([proofs/q-3-0-1.md](proofs/q-3-0-1.md)): the count in
  Lauter–Viray's formula is, prime by prime, a count of vertices in a Bruhat–Tits tree
  (Theorems A, B), with no coprimality between `m` and the conductors; and the factor at
  the prime `ℓ` itself is an intersection number of two divisors of quasi-canonical
  liftings, given by the Gross–Keating formula (Theorem F). Together they give
  `v_ℓ(J(d₁, d₂))` for **every** pair of discriminants and every prime, including `ℓ`
  dividing both conductors. Proved in prose given cited results, not refereed, and
  audited against class-polynomial resultants. **In Lean so far:** the local counting
  problem, with no hypothesis left — for two matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` of
  discriminants `p^(2w_i) D_i` (`D_i` fundamental at `p`) that do not commute, the
  number of vertices of the tree of lattices at which both are optimally embedded is
  the closed form `localFactor`, evaluated at the `p`-adic valuation of
  `det(τ₁τ₂ − τ₂τ₁)` (`ncard_setOf_isOptimalAt_eq_localFactor`, every prime including
  `2`). The same count is stated for integer invariants `(d₁, d₂, x)`, with
  `m = (d₁d₂ − x²)/4` in place of the determinant
  (`ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant`), and for two discriminants
  with their local data computed by functions. The condition on the Hilbert symbol in
  the factor is proved to be the right one: the symbol given by the explicit formulas is
  `1` exactly when `z² = ax² + by²` has a nonzero solution in `ℤ_p`
  (`hilbertSym_eq_one_iff`, every prime), and a pair of matrices over `ℤ_p` with
  invariants `(d₁, d₂, x)` exists exactly when `(d₁, −m)_p = 1`
  (`exists_hasInvariants_iff`). Hence the factor `N_p(m_x)` of the formula, a function
  computed from `d₁, d₂, x, p`, **is** the number of common optimal vertices of every
  such pair, and `0` when there is none (`localCount_eq_localFactorAt`). The right-hand
  side of Theorem F is a computable function `valuationFormula d₁ d₂ ℓ`, and 227 of its
  values are proved by `decide` to equal a tabulated number
  (`Extensions/GlobalFormulaVectors.lean`); the table holds `8 v_ℓ(J(d₁, d₂))` as computed
  by PARI from the resultant of the class polynomials, outside Lean, so this is evidence
  for the formula on those triples and not a formal proof of any case. Theorem F
  is proved **over its cited inputs**: the four properties (F1)–(F4) quoted from the
  literature are fields of a structure (`TheoremFInputs`; hypotheses, never axioms), and for
  every such system the valuation is the function above
  (`TheoremFInputs.valuation_eq_valuationFormulaRat`); the hypotheses are shown to be
  consistent (`TheoremFInputs.nonempty`). Its index condition matches the prose theorem —
  `ℓ` is the unique prime where `(d̃₁, −m̃)_p = −1`
  (`isSupersingularIndex_iff_hilbertNegOnlyAt`, `isSupersingularIndex_iff_forall_prime`,
  `Extensions/SupersingularIndex.lean`).
  Not in Lean: the cited inputs themselves
  (the geometry of [LV15b], quasi-canonical liftings, the Gross–Keating formula) — so
  Theorem F as a statement about `J(d₁, d₂)` is not a Lean theorem — and the derivation
  of the factor at `ℓ` (Lemma G), whose closed form is a definition checked on a grid.
- **Next:** Lemma G and Proposition D in Lean (WP-N, stage N8), and a readable rewrite
  of the prose with the Lean correspondence in an appendix. See
  [WORKPLAN.md](WORKPLAN.md), WP-N.

## Orientation

- [WORKPLAN.md](WORKPLAN.md) — **start here.** Status board, statement audit, the proof
  routes, and a lemma-level task list per work package.
- [AGENTS.md](AGENTS.md) — binding rules: every result exists as a Markdown proof, a
  LaTeX blueprint fragment and documented Lean, written doc-first; statements are frozen.
- [ERRATA.md](ERRATA.md) — corrections to the thesis. Two cases of Theorem 3.1.2 are
  **false as stated** and Corollary 3.1.3's boundary regime is wrong for `p = 2`.
  **The formalization targets the corrected statements.**
- [THESIS_MAP.md](THESIS_MAP.md) — which Lean declaration covers which thesis statement,
  and where the Lean form is narrower, wider or corrected.
- [PLAN.md](PLAN.md) — architecture and the Mathlib audit (July 2026; see its status note).
- [proofs/](proofs/) — the human-readable proofs: the review surface.
- [blueprint/](blueprint/) — the LaTeX blueprint; [blueprint.pdf](blueprint.pdf)
  is the compiled copy at the repository root, [docs/proof-map.html](docs/proof-map.html) the dependency graph.
- `singular_moduli/` — the Lean code (lake project, Mathlib `v4.28.0`).
- `scripts/audit_counts.py` — the independent enumeration oracle for Chapter 3.
- `scripts/audit_singular_moduli.py` — the oracle for Chapter 2 and Question 3.0.1:
  `J(d₁, d₂)` from Hilbert class polynomials (needs `cypari2`).
- `thesis.pdf`, `papers/` — not tracked (gitignored).

## Build and check

```bash
cd singular_moduli && lake exe cache get && lake build
```

```bash
python3 scripts/audit_counts.py
```

```bash
python3 scripts/audit_singular_moduli.py --quick
```

The build is expected to complete with no warnings: there is no `sorry` left.
`main` is PR-gated and CI must be green.
