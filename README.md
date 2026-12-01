# lean-thesis

Formalization of *Singular Moduli and the Ideal Class Group*
(C. Geiger, MSc thesis, University of Washington, 2020) in Lean 4 / Mathlib.

## Status (2026-12-01)

- **Done and sorry-free:** the order `O_d`, its coordinates, conjugation and norm (it is
  an integral domain); prime classification over `p` (odd `p`) and the unique prime over
  a conductor prime (all `p`); the index layer
  (finiteness, CRT multiplicativity, the primary bridge); units for `d < −4`; and
  Lemma 3.2.6 — square-root counts mod `p^s` for **every** prime, in the corrected
  2-adic form.
- **Frozen, not yet proved:** 25 statement stubs in 9 files — Lemma 3.2.4's bijection,
  Lemmas 3.2.2/3.2.7/3.2.8, Proposition 3.1.1, **Theorem 3.1.2\***, **Corollary 3.1.3\***,
  the invertibility interface, and the glue for arbitrary norms.
- **Audited:** every frozen counting statement agrees with an independent brute-force
  enumeration on 7,839 cases; the thesis's printed formulas fail exactly where
  [ERRATA.md](ERRATA.md) says they do.
- **Next:** WP-C (the normal form of Lemma 3.2.4, for every prime), then the two
  headline theorems. See [WORKPLAN.md](WORKPLAN.md).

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
- [blueprint/](blueprint/) — the LaTeX blueprint; [docs/blueprint.pdf](docs/blueprint.pdf)
  is the compiled copy, [docs/proof-map.html](docs/proof-map.html) the dependency graph.
- `singular_moduli/` — the Lean code (lake project, Mathlib `v4.28.0`).
- `scripts/audit_counts.py` — the independent enumeration oracle.
- `thesis.pdf`, `papers/` — not tracked (gitignored).

## Build and check

```bash
cd singular_moduli && lake exe cache get && lake build
```

```bash
python3 scripts/audit_counts.py
```

The build is expected to report exactly the frozen `sorry` warnings and nothing else.
`main` is PR-gated and CI must be green.
