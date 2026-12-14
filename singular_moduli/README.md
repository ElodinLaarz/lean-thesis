# singular_moduli

Lean 4 formalization of quadratic orders (`QuadraticOrder`) for singular moduli.

## Modules

- `QuadraticOrder.Basic`: `QuadraticOrder d = AdjoinRoot (poly d)`, `tau`, `tauConj`, `normForm`, and discriminant identities.
- `QuadraticOrder.Prime`: mod-`p` reduction `polyMod d p`, quotient equivalence `QuadraticOrder d ⧸ (p) ≃+* (ZMod p)[X] ⧸ (polyMod d p)`, and inert/ramified/split prime characterizations.
- `QuadraticOrder.RootCounting`: counting square roots in `ZMod (p ^ n)` (`cardSqrts`).

## Building

```sh
cd singular_moduli && lake build
```
