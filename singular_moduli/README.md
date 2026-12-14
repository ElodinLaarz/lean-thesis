# singular_moduli

The Lean 4 sources of the thesis formalization. The project front door is the repository
[README](../README.md); what to build next is in [WORKPLAN.md](../WORKPLAN.md); the rules
for writing Lean here are in [AGENTS.md](../AGENTS.md) §3.

## Build

```bash
lake exe cache get && lake build
```

Lean and Mathlib are pinned to `v4.28.0` (`lean-toolchain`, `lakefile.toml`). The build
runs Mathlib's standard linter set; the only expected warnings are the frozen `sorry`
stubs.

## Layout

| Path | Contents |
|------|----------|
| `QuadraticOrder.lean` | Import hub; its import order is the development order |
| `QuadraticOrder/Basic.lean`, `Norm.lean`, `Discriminant.lean` | The order `O_d`, `τ`, the power basis, the norm form |
| `QuadraticOrder/Coords.lean`, `Conj.lean`, `Domain.lean` | Coordinates `x + yτ`, conjugation, positive definiteness, `O_d` is a domain |
| `QuadraticOrder/Defs/` | **Frozen** definitions: standing hypotheses, counting quantities |
| `QuadraticOrder/Prime/` | Primes of `O_d` over a rational prime (Prop 3.2.1) |
| `QuadraticOrder/RootCounting/` | Square roots mod `p^s` (Lemma 3.2.6); the splitting symbol (`Symbol.lean`); roots of `g` modulo `p^i` (the tables behind Thm 3.1.2\* and Prop 3.1.1) |
| `QuadraticOrder/Index/` | Index layer, primary bridge, invertibility interface |
| `QuadraticOrder/Units.lean` | Units of imaginary quadratic orders |
| `QuadraticOrder/CanonicalForm*` | Normal form of ideals (Lemma 3.2.4) |
| `QuadraticOrder/Localization/` | Lemmas 3.2.2, 3.2.7, 3.2.8 |
| `QuadraticOrder/MaximalCase.lean`, `IdealCount.lean`, `InvertibleCount.lean`, `Glue.lean` | Prop 3.1.1, Thm 3.1.2\*, Cor 3.1.3\*, arbitrary norms |
| `QuadraticOrder/InvertibleCount/` | Invertible ideals of norm `p^m`: summation formula, the table of exact root counts, the `p`-uniform count, the torus factor of §3.4 |
| `QuadraticOrder/Extensions/` | Research layer (Question 3.0.1): the closed forms `localFactor` and `ellFactor`, as definitions pinned by `decide` rows |
| `QuadraticOrder/Harness/` | Brute-force enumerator and regression vectors (test oracle) |
| `ForMathlib/` | Upstream candidates, at their intended Mathlib paths |
| `LeanThesisBlueprint.lean` | Import shim for `leanblueprint checkdecls` |
| `docbuild/` | Nested project for the API documentation build |

The human-readable proof of each result is `../proofs/<id>.md`; update it **before**
changing the Lean proof.
