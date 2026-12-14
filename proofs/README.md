# proofs/ : the human-readable proof layer

One Markdown file per result: self-contained statement and complete mathematical proof,
written for a mathematician who reads no Lean. This directory serves as the project's
**review surface** under the conventions in [AGENTS.md](../AGENTS.md) §1 and §4
(three-layer rule, doc-first order, structure of each file).

Statements follow the corrected forms of [ERRATA.md](../ERRATA.md) where the thesis is
inaccurate (E1/E2/E4/E5). Each file moves its Lean mapping and status table to an
`## Appendix: Lean correspondence` section at the end, keeping Lean declarations out of
the mathematical exposition; the LaTeX twin of each file lives in
`blueprint/src/results/<id>.tex`.

| id | Result | Lean home | Status |
|----|--------|-----------|--------|
| `notation` | Notation and standing conventions | `Defs/{Setup,Counting}.lean` | definition |
| `prop-3-2-1` | Primes of $\mathbb{Z}[\tau]$ over $p$; split criterion (Rem 3.2.3) | `Prime/*` | proved (odd $p$ splitting; unique prime over $p \mid f$ all $p$) |
| `lem-3-2-6` | Square-root counts mod $p^s$ (all $p$, corrected) | `RootCounting/*` | proved |
| `infra-index` | Index layer: finiteness, CRT multiplicativity, primary bridge | `Index/{Basic,Primary}.lean` | proved |
| `infra-units` | Units of imaginary quadratic orders; coordinates, conjugation, integral domain | `Units.lean`, `Coords.lean`, `Conj.lean`, `Domain.lean` | proved |
| `lem-3-2-2` | Localization at the unique prime over $p$ | `Localization/Basic.lean` | proved |
| `lem-3-2-4` | Normal-form bijection (keystone), every prime | `CanonicalForm.lean`, `CanonicalForm/{Membership,Index,Uniqueness,Existence,Count,Bijection}.lean` | proved |
| `lem-3-2-7` | Contraction of a principal local ideal; its minimal $p$-power | `Localization/PrincipalMin.lean` | proved |
| `lem-3-2-8` | Equality criterion for principal local ideals | `Localization/PrincipalEq.lean` | proved |
| `prop-3-1-1` | Ideal counts in the maximal order | `MaximalCase.lean`, `RootCounting/{IntegerRoots,Maximal,Symbol}.lean` | proved |
| `thm-3-1-2` | **Theorem 3.1.2\***: all ideals of norm $p^m$ (corrected) | `IdealCount.lean`, `RootCounting/{CompleteSquare,Symbol,ConductorValuation,Order}.lean` | proved |
| `cor-3-1-3` | **Corollary 3.1.3\***: invertible ideals (corrected) | `InvertibleCount.lean`, `InvertibleCount/{Summation,RootLift,Levels,Uniform}.lean` | proved |
| `infra-invertibility` | Invertible ideals: calculus, normal-form criterion, locally principal equivalence | `Index/{Invertible,InvertibleBasic,InvertibleCoprime}.lean`, `CanonicalForm/Invertible.lean`, `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean` | proved |
| `infra-glue` | Counts for arbitrary norm $n$ | `Glue.lean`, `RootCounting/CoprimeConductor.lean` | proved |
| `infra-tree` | Metric geometry of trees and counting in a $(p+1)$-regular tree | `ForMathlib/Combinatorics/SimpleGraph/Tree/{Metric,Convex,Segment,Regular}.lean`, `Extensions/Tree/GateCount.lean` | proved |
| `thm-tree-count` | **Theorem B in an abstract regular tree** | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean`, `Extensions/Tree/{Locus,LocusProfile,Skeleton,Bridge,Apart,Meet,CountArith,TreeCount}.lean` | proved |
| `infra-tree-potential` | Potential lemma: height functions and their top-level loci | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean`, `Extensions/Tree/{LocusCriterion,Potential}.lean` | proved |
| `infra-lattice-tree` | The lattice tree of sublattices of $\mathbb{Z}_p^2$ with cyclic quotient | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean`, `Extensions/LatticeTree/{Basic,Lattice,Sphere}.lean` | proved |
| `thm-tree-dictionary` | Dictionary between optimal embeddings in $M_2(\mathbb{Z}_p)$ and distances in $T_p$ | `Extensions/LatticeTree/{Optimal,Basis,Height,LocalStep,OptimalHeight,HeightLocus,Resultant,Position,Diagonal,LineLine,Dictionary,Examples,Invariants}.lean` | proved |
| `thm-local-pair` | Hilbert symbol criterion and existence of matrix pairs with given invariants | `Extensions/HilbertSymbol.lean`, `Extensions/HilbertSymbol/{Zero,Odd,Two}.lean`, `Extensions/LatticeTree/{PairDescent,LocalPair}.lean`, `Extensions/LocalCount.lean` | proved |
| `thm-global-count` | Local data of discriminants, index conditions, and Theorem F from cited inputs | `Extensions/GlobalCount.lean`, `Extensions/TheoremF.lean`, `Extensions/SupersingularAtTwo.lean`, `Extensions/SupersingularIndex.lean`, `Extensions/SupersingularValuation.lean` | proved (as an implication from `(F1)`–`(F4)`) |
| `q-3-0-1` | **Question 3.0.1**: local factor at conductor primes, general Theorem F, and Viray's observation | `Extensions/{LocalFactor,EllFactor,GlobalFormula,GlobalFormulaVectors}.lean` | research layer (prose + `thm-tree-count`, `thm-tree-dictionary`, `thm-local-pair`, conditional `thm-global-count`) |

## Style of a proof document

[AGENTS.md](../AGENTS.md) §4 fixes the section order; the conventions below govern the
prose style. The target is a readable number-theory paper in the unhurried voice of the
thesis, not a de-formalized Lean specification.

1. **Mathematics in the proof, plumbing in the appendix.** `## Statement` and `## Proof`
   contain only mathematics. Lean declaration names, `decide` tables, and Lean-specific
   type/truncation details belong in `## Appendix: Lean correspondence` (or `## Evidence`
   and `## Remarks`), never inside the blueprint prose or proof body.
2. **No prover artifacts.** Work with congruence classes modulo $p^s$ rather than integer
   representatives in `[0, p^s)`, explaining once why conditions descend to classes. Any
   extra hypothesis present solely for the Lean statement is noted in `## Remarks`.
3. **Motivation before algebra.** At each load-bearing seam, orient the reader with the
   geometric or conceptual idea before writing out the calculation.
4. **Connected prose and zero em-dashes.** Carry displayed equations with complete,
   natural sentences in 3–6 sentence paragraphs rather than bulleted formula fragments.
   Avoid Unicode or TeX em-dashes, using semicolons, colons,
   commas, or parentheses instead.
5. **Consistent notation.** Use $r_d(n)$ and $R_d(n)$ for counts of all ideals and
   invertible ideals, and $\rho_d(p^i)$ for root counts modulo $p^i$. Refer to results
   descriptively in running prose, keeping single-letter tags only where scripts or Lean
   docstrings cite them.
