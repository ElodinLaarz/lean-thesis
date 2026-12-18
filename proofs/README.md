# proofs/: Human-readable proof layer

One Markdown file per result: self-contained statement and complete mathematical proof, written for a mathematician who reads no Lean. This directory serves as the project's **review surface** under [AGENTS.md](../AGENTS.md) §§1, 4 and [blueprint/STYLE.md](../blueprint/STYLE.md), synchronized with `blueprint/src/results/<id>.tex`.

Each file places its Lean mapping and status table in an `## Appendix: Lean correspondence` section at the bottom, keeping formalization details out of the mathematical exposition.

## Chapter 1: Overview and standing setup

| File | Result | Lean home | Status |
|---|---|---|---|
| [`notation.md`](notation.md) | Standing conventions for imaginary quadratic orders | `Defs/{Setup,Counting}.lean` | definition |
| [`infra-units.md`](infra-units.md) | Arithmetic, norm positive definiteness, and unit groups $W(d)$ | `Coords.lean`, `Conj.lean`, `Domain.lean`, `Units.lean` | proved ($d < -4$) |

## Chapter 2: Ideal counts in imaginary quadratic orders

| File | Result | Lean home | Status |
|---|---|---|---|
| [`infra-index.md`](infra-index.md) | Ideal index, finiteness, and coprime/prime-power factorization | `Index/Basic.lean`, `Glue.lean` | proved |
| [`lem-3-2-4.md`](lem-3-2-4.md) | Normal-form bijection and prime-power ideal counting sum | `CanonicalForm.lean`, `CanonicalForm/{Membership,Index,Uniqueness,Existence,Count,Bijection}.lean` | proved |
| [`infra-invertibility.md`](infra-invertibility.md) | Invertible ideals, prime-power factorization, and normal-form invertibility criterion | `Index/InvertibleBasic.lean`, `CanonicalForm/Invertible.lean`, `Glue.lean` | proved |
| [`prop-3-1-1.md`](prop-3-1-1.md) | Root counts for fundamental discriminants and ideal counts in $\mathcal{O}_D$ | `MaximalCase.lean`, `RootCounting/{IntegerRoots,Maximal,Symbol}.lean` | proved |
| [`infra-glue.md`](infra-glue.md) | Change of variables between $g_d$ and $g_D$, and ideals coprime to $f$ | `Glue.lean`, `RootCounting/CoprimeConductor.lean`, `Index/{Invertible,InvertibleCoprime}.lean` | proved |
| [`thm-3-1-2.md`](thm-3-1-2.md) | $p$-uniform root counts and total ideal counts $r_d(p^m)$ at a conductor prime | `IdealCount.lean`, `RootCounting/Order.lean` | proved |
| [`cor-3-1-3.md`](cor-3-1-3.md) | Invertible ideals $R_d(p^m)$ at a conductor prime, torus factorization, and arbitrary norms | `InvertibleCount/{Summation,RootLift,Levels,Uniform,Torus}.lean` | proved |

## Chapter 3: Optimal embeddings and differences of singular moduli

| File | Result | Lean home | Status |
|---|---|---|---|
| [`q-3-0-1.md`](q-3-0-1.md) | Valuation formula for $v_\ell(J(d_1, d_2))$, local factors $N_p$ and $I_\ell$, and specialization $\ell \nmid f_1$ | `Extensions/{LocalFactor,EllFactor,GlobalFormula,GlobalFormulaVectors}.lean` | definitions + 227 `decide` rows; theorem assembled in `thm-global-count.md` |
| [`infra-tree.md`](infra-tree.md) | Metric geometry of trees, gates, and the gate counting formula | `ForMathlib/Combinatorics/SimpleGraph/Tree/{Metric,Convex,Segment,Regular}.lean`, `Extensions/Tree/GateCount.lean` | proved |
| [`thm-tree-count.md`](thm-tree-count.md) | Closed-form vertex count $N^{\mathrm{cl}}_p$ in an abstract $(p+1)$-regular tree | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean`, `Extensions/Tree/{Locus,LocusProfile,Skeleton,Bridge,Apart,Meet,CountArith,TreeCount}.lean` | proved |
| [`infra-tree-potential.md`](infra-tree-potential.md) | Potential lemma: recovering loci and distances from local edge increments | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean`, `Extensions/Tree/{LocusCriterion,Potential}.lean` | proved |
| [`infra-lattice-tree.md`](infra-lattice-tree.md) | The Bruhat-Tits lattice tree $T_p$ of cyclic-quotient sublattices of $\mathbb{Z}_p^2$ | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean`, `Extensions/LatticeTree/{Basic,Lattice,Sphere}.lean` | proved |
| [`thm-tree-dictionary.md`](thm-tree-dictionary.md) | Dictionary between optimal embeddings in $M_2(\mathbb{Z}_p)$ and distances/resultants in $T_p$ | `Extensions/LatticeTree/{Optimal,Basis,Height,LocalStep,OptimalHeight,HeightLocus,Resultant,Position,Diagonal,LineLine,Dictionary,Examples,Invariants}.lean` | proved |
| [`thm-local-pair.md`](thm-local-pair.md) | Hilbert symbol criterion and existence of local matrix pairs via simultaneous descent | `Extensions/HilbertSymbol.lean`, `Extensions/HilbertSymbol/{Zero,Odd,Two}.lean`, `Extensions/LatticeTree/{PairDescent,LocalPair}.lean` | proved |
| [`thm-global-count.md`](thm-global-count.md) | Local discriminant data, supersingular indices, Gross-Keating invariants, global assembly from `(F1)`-`(F4)`, and odd-$p$ ideal interpretation | `Extensions/{GlobalCount,LocalCount,SupersingularIndex,SupersingularAtTwo,SupersingularValuation,TheoremF}.lean` | proved (conditional on `(F1)`-`(F4)`) |

## Appendix A: Alternative routes

| File | Result | Lean home | Status |
|---|---|---|---|
| [`prop-3-2-1.md`](prop-3-2-1.md) | Primes above $p$, splitting trichotomy, and $\mathfrak{P}$-primary ideals at conductor primes | `Prime/*`, `Index/Primary.lean` | proved (odd $p$ splitting; unique prime & primary for all $p$) |
| [`lem-3-2-2.md`](lem-3-2-2.md) | Local principality equivalence and localization at $\mathfrak{P}$ | `Index/Invertible.lean`, `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean`, `Localization/Basic.lean` | proved |
| [`lem-3-2-7.md`](lem-3-2-7.md) | Contraction of a principal local ideal at a conductor prime | `Localization/PrincipalMin.lean` | proved |
| [`lem-3-2-8.md`](lem-3-2-8.md) | Equality criterion for principal local ideals | `Localization/PrincipalEq.lean` | proved |
| [`lem-3-2-6.md`](lem-3-2-6.md) | Square-root counts $\eta_{p^s}(c)$ and the alternative $v_p(d/4)$ derivation | `RootCounting/*`, `ForMathlib/Data/ZMod/SqrtCard.lean`, `InvertibleCount.lean` | proved |
