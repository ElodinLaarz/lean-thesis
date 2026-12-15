# proofs/: Human-readable proof layer

One Markdown file per result: self-contained statement and complete mathematical proof, written for a mathematician who reads no Lean. This directory serves as the project's **review surface** under the conventions in [AGENTS.md](../AGENTS.md) §§1, 4 and [blueprint/STYLE.md](../blueprint/STYLE.md).

Each file places its Lean mapping and status table in an `## Appendix: Lean correspondence` section at the bottom, keeping formalization details out of the mathematical exposition. The LaTeX companion of each file lives in `blueprint/src/results/<id>.tex`.

| File | Result | Lean home | Status |
|---|---|---|---|
| [`notation.md`](notation.md) | Notation and standing conventions | `Defs/{Setup,Counting}.lean` | definition |
| [`infra-index.md`](infra-index.md) | Ideal index, finiteness, coprime factorization, and primary ideals | `Index/{Basic,Primary}.lean` | proved |
| [`infra-invertibility.md`](infra-invertibility.md) | Invertible ideals, local principality, and normal-form invertibility | `Index/{Invertible,InvertibleBasic,InvertibleCoprime}.lean`, `CanonicalForm/Invertible.lean`, `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean` | proved |
| [`infra-units.md`](infra-units.md) | Coordinates, conjugation, positive definiteness, and unit groups | `Units.lean`, `Coords.lean`, `Conj.lean`, `Domain.lean` | proved |
| [`prop-3-2-1.md`](prop-3-2-1.md) | Primes of $\mathcal{O}_d$ above $p$, trichotomy, and unique prime over $p \mid f$ | `Prime/*` | proved (odd $p$ splitting; unique prime over $p \mid f$ for all $p$) |
| [`lem-3-2-6.md`](lem-3-2-6.md) | Square-root counts $\eta_{p^s}(c)$ modulo prime powers | `RootCounting/*` | proved |
| [`lem-3-2-2.md`](lem-3-2-2.md) | Localization at the unique prime over $p$ | `Localization/Basic.lean` | proved |
| [`lem-3-2-4.md`](lem-3-2-4.md) | Normal-form bijection and counting formula | `CanonicalForm.lean`, `CanonicalForm/{Membership,Index,Uniqueness,Existence,Count,Bijection}.lean` | proved |
| [`lem-3-2-7.md`](lem-3-2-7.md) | Contraction of a principal local ideal and its minimal $p$-power | `Localization/PrincipalMin.lean` | proved |
| [`lem-3-2-8.md`](lem-3-2-8.md) | Equality criterion for principal local ideals | `Localization/PrincipalEq.lean` | proved |
| [`prop-3-1-1.md`](prop-3-1-1.md) | Ideal counts in the maximal order | `MaximalCase.lean`, `RootCounting/{IntegerRoots,Maximal,Symbol}.lean` | proved |
| [`thm-3-1-2.md`](thm-3-1-2.md) | Ideals of norm $p^m$ at a conductor prime ($r_d(p^m)$) | `IdealCount.lean`, `RootCounting/{CompleteSquare,Symbol,ConductorValuation,Order}.lean` | proved |
| [`cor-3-1-3.md`](cor-3-1-3.md) | Invertible ideals of norm $p^m$ at a conductor prime ($R_d(p^m)$) | `InvertibleCount.lean`, `InvertibleCount/{Summation,RootLift,Levels,Uniform}.lean` | proved |
| [`infra-glue.md`](infra-glue.md) | Ideal counts for arbitrary norm $n$ | `Glue.lean`, `RootCounting/CoprimeConductor.lean` | proved |
| [`infra-tree.md`](infra-tree.md) | Metric geometry of trees and counting in a $(p+1)$-regular tree | `ForMathlib/Combinatorics/SimpleGraph/Tree/{Metric,Convex,Segment,Regular}.lean`, `Extensions/Tree/GateCount.lean` | proved |
| [`thm-tree-count.md`](thm-tree-count.md) | Closed-form vertex count in an abstract regular tree | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean`, `Extensions/Tree/{Locus,LocusProfile,Skeleton,Bridge,Apart,Meet,CountArith,TreeCount}.lean` | proved |
| [`infra-tree-potential.md`](infra-tree-potential.md) | Potential lemma: height functions and their top-level loci | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean`, `Extensions/Tree/{LocusCriterion,Potential}.lean` | proved |
| [`infra-lattice-tree.md`](infra-lattice-tree.md) | The lattice tree of sublattices of $\mathbb{Z}_p^2$ with cyclic quotient | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean`, `Extensions/LatticeTree/{Basic,Lattice,Sphere}.lean` | proved |
| [`thm-tree-dictionary.md`](thm-tree-dictionary.md) | Dictionary between optimal embeddings in $M_2(\mathbb{Z}_p)$ and distances in $T_p$ | `Extensions/LatticeTree/{Optimal,Basis,Height,LocalStep,OptimalHeight,HeightLocus,Resultant,Position,Diagonal,LineLine,Dictionary,Examples,Invariants}.lean` | proved |
| [`thm-local-pair.md`](thm-local-pair.md) | Hilbert symbol criterion and existence of matrix pairs with given invariants | `Extensions/HilbertSymbol.lean`, `Extensions/HilbertSymbol/{Zero,Odd,Two}.lean`, `Extensions/LatticeTree/{PairDescent,LocalPair}.lean`, `Extensions/LocalCount.lean` | proved |
| [`thm-global-count.md`](thm-global-count.md) | Local data of discriminants, index conditions, and valuation formula from cited inputs | `Extensions/GlobalCount.lean`, `Extensions/TheoremF.lean`, `Extensions/SupersingularAtTwo.lean`, `Extensions/SupersingularIndex.lean`, `Extensions/SupersingularValuation.lean` | proved (conditional on `(F1)`–`(F4)`) |
| [`q-3-0-1.md`](q-3-0-1.md) | Local factors at conductor primes, general valuation formula for $J(d_1, d_2)$, and torus factorization | `Extensions/{LocalFactor,EllFactor,GlobalFormula,GlobalFormulaVectors}.lean` | research layer (prose + `thm-tree-count`, `thm-tree-dictionary`, `thm-local-pair`, conditional `thm-global-count`) |

## Style of a proof document

[AGENTS.md](../AGENTS.md) §4 fixes the section order, and [blueprint/STYLE.md](../blueprint/STYLE.md) governs the mathematical exposition so the documents read as a self-contained number-theory monograph:

1. **Mathematics in the body, formalization in the appendix.** `## Statement`, `## Role in the development`, `## Proof`, and `## Remarks` contain only mathematics. Lean declaration names, file paths, and formalization notes belong in `## Appendix: Lean correspondence`.
2. **Congruence classes and clean hypotheses.** Work directly with congruence classes modulo $p^s$, explaining once why each condition descends to classes. Note any extra hypothesis required by Lean only in `## Appendix: Lean correspondence`.
3. **Motivation before algebra.** At each load-bearing seam, orient the reader with the geometric or conceptual idea before writing out the calculation.
4. **Connected prose and zero em-dashes.** Carry displayed equations inside complete, natural sentences in 3–6 sentence paragraphs, reserving bullet lists for symmetric case splits or enumerated hypotheses. Use commas, periods, colons, or parentheses instead of Unicode or TeX em-dashes.
5. **Consistent notation.** Follow [`notation.md`](notation.md) throughout: $r_d(n)$ for all ideals of index $n$, $R_d(n)$ for invertible ideals of index $n$, $W(d)$ for the unit count, $\varepsilon(m) = m \bmod 2$ for the parity indicator, $\eta_n(c)$ for square-root counts modulo $n$, and $\rho_d(n)$ for roots of $g_d$ modulo $n$.
