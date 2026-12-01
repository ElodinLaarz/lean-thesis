# CLAUDE.md

**Read [AGENTS.md](AGENTS.md) first — it is binding.** It defines the three-layer rule
(Markdown proof + LaTeX blueprint fragment + documented Lean, doc-first), statement
discipline (statements are frozen; ERRATA.md overrides the thesis text), the Lean
documentation requirements, and the per-package definition of done.

Quick orientation:

- Work is organized into work packages — [WORKPLAN.md](WORKPLAN.md); claim the matching
  Forgejo issue (#3–#16) before starting.
- Chapter 3 counting statements follow the CORRECTED forms in [ERRATA.md](ERRATA.md).
  The regression suite `singular_moduli/QuadraticOrder/Harness/Regression.lean` enforces
  the corrected numbers at build time — never adjust a vector to make a proof pass.
- Build: `cd singular_moduli && lake exe cache get && lake build` (Mathlib pin
  v4.28.0). Main is PR-gated; CI must be green. The only expected warnings are the
  frozen `sorry` stubs.
- Before proving anything, read WORKPLAN.md §3 (proof routes R1–R5) and the task list of
  your package in §6 — several routes are deliberately shorter than the thesis's.
- `python3 scripts/audit_counts.py` checks every frozen counting statement against an
  independent enumeration (~30 s; `--quick` ~1 s). Run it whenever a statement or a
  closed form is touched. Completed headlines are listed in
  `QuadraticOrder/Harness/AxiomAudit.lean`, which fails the build on `sorry`.
- The human-readable proof for each result lives in `proofs/<id>.md` — update it
  BEFORE changing any Lean proof.
