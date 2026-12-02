# lean-thesis

Formalization of *Singular Moduli and the Ideal Class Group*
(C. Geiger, MSc thesis, University of Washington, 2020) in Lean 4 / Mathlib.

## Status (2026-12-02)

- **Done and sorry-free:** the order `O_d`, its coordinates, conjugation and norm (it is
  an integral domain); prime classification over `p` (odd `p`) and the unique prime over
  a conductor prime (all `p`); the index layer
  (finiteness, CRT multiplicativity, the primary bridge); units for `d < −4`; and
  Lemma 3.2.6 — square-root counts mod `p^s` for **every** prime, in the corrected
  2-adic form; Lemma 3.2.4's normal form, for every prime; Proposition 3.1.1; and both
  headline theorems — **Theorem 3.1.2\*** (all ideals of norm `p^m` at a conductor
  prime) and **Corollary 3.1.3\*** (the invertible ones), in their corrected forms —
  with the glue to arbitrary norms. Every counting statement of Chapter 3 is proved.
- **Frozen, not yet proved:** 5 statement stubs in 4 files, all in the localization
  package: Lemmas 3.2.2/3.2.7/3.2.8 and "invertible ⟺ locally principal". Nothing else
  depends on them.
- **Question 3.0.1 has an answer** ([proofs/q-3-0-1.md](proofs/q-3-0-1.md)): the count in
  Lauter–Viray's theorem without `gcd(m, cond(d₁)) = 1`, as a product of local factors
  counted in the Bruhat–Tits tree. Prose proof (given [LV15b]'s geometric input) and a
  numerical audit against class-polynomial resultants; not formalized, not refereed.
- **Audited:** every frozen counting statement agrees with an independent brute-force
  enumeration on 7,839 cases; the thesis's printed formulas fail exactly where
  [ERRATA.md](ERRATA.md) says they do.
- **Next:** the localization package WP-D, and the open items of Question 3.0.1.
  See [WORKPLAN.md](WORKPLAN.md).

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

The build is expected to report exactly the frozen `sorry` warnings and nothing else.
`main` is PR-gated and CI must be green.
