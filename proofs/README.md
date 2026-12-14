# proofs/ — the human-readable proof layer

One Markdown file per result: self-contained statement + complete mathematical proof,
written for a referee who reads no Lean. This directory is the project's **review
surface** — the binding conventions are in [AGENTS.md](../AGENTS.md) §1 and §4
(three-layer rule, doc-first order, structure of each file).

Statements follow the **corrected** forms of [ERRATA.md](../ERRATA.md) where the thesis
is wrong (E1/E2/E4/E5). Each file ends with a Lean correspondence table; the LaTeX twin
of each file lives in `blueprint/src/results/<id>.tex`.

| id | Result | Lean home | Work package |
|----|--------|-----------|--------------|
| `notation` | Notation & standing conventions | `Defs/{Setup,Counting}.lean` | WP-0 (frozen) |
| `prop-3-2-1` | Primes of ℤ[τ] over p; split criterion (Rem 3.2.3) | `Prime/*` | proved for odd p; unique prime over p ∣ f for all p (WP-A) |
| `lem-3-2-6` | Square-root counts mod p^s (all p, corrected) | `RootCounting/*` | proved (WP-B) |
| `infra-index` | Index layer: finiteness, CRT multiplicativity, primary bridge | `Index/{Basic,Primary}.lean` | proved (WP-A) |
| `infra-units` | Units of imaginary quadratic orders; coordinates, conjugation, integral domain | `Units.lean`, `Coords.lean`, `Conj.lean`, `Domain.lean` | proved (units for d < −4: WP-A; the rest: WP-A2) |
| `lem-3-2-2` | Localization at the unique prime over p | `Localization/Basic.lean` | proved (WP-D) |
| `lem-3-2-4` | Normal-form bijection (keystone), every prime | `CanonicalForm.lean`, `CanonicalForm/{Membership,Index,Uniqueness,Existence,Count,Bijection}.lean` | proved (WP-C) |
| `lem-3-2-7` | Contraction of a principal local ideal; its minimal p-power | `Localization/PrincipalMin.lean` | proved (WP-D) |
| `lem-3-2-8` | Equality criterion for principal local ideals | `Localization/PrincipalEq.lean` | proved (WP-D) |
| `prop-3-1-1` | Ideal counts in the maximal order | `MaximalCase.lean`, `RootCounting/{IntegerRoots,Maximal,Symbol}.lean` | proved (WP-E) |
| `thm-3-1-2` | **Theorem 3.1.2\*** — all ideals of norm p^m (corrected) | `IdealCount.lean`, `RootCounting/{CompleteSquare,Symbol,ConductorValuation,Order}.lean` | proved (WP-F) |
| `cor-3-1-3` | **Corollary 3.1.3\*** — invertible ideals (corrected) | `InvertibleCount.lean`, `InvertibleCount/{Summation,RootLift,Levels,Uniform}.lean` | proved (WP-G) |
| `infra-invertibility` | Invertible ideals: calculus, the criterion for normal-form ideals, coprime to the conductor ⇒ invertible; invertible ⇔ locally principal | `Index/{Invertible,InvertibleBasic,InvertibleCoprime}.lean`, `CanonicalForm/Invertible.lean`, `ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean` | proved (WP-G; the locally-principal equivalence: WP-D) |
| `infra-glue` | Counts for arbitrary norm n | `Glue.lean`, `RootCounting/CoprimeConductor.lean` | proved (WP-H) |
| `infra-tree` | Metric geometry of trees (neighbour towards a vertex, separation, convex sets, gates, segments); counting in a $(p+1)$-regular tree (branches, fibres of the gate map, the counting formula) | `ForMathlib/Combinatorics/SimpleGraph/Tree/{Metric,Convex,Segment,Regular}.lean`, `Extensions/Tree/GateCount.lean` | proved (WP-N, milestones N1–N2) |
| `thm-tree-count` | **Theorem B in an abstract regular tree**: loci and their relative position (Definition 1 of `q-3-0-1`); the count for loci apart and for loci meeting; the closed form `localFactor` is the count in every tree whose vertices all have $p + 1$ neighbours | `ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean`, `Extensions/Tree/{Locus,LocusProfile,Skeleton,Bridge,Apart,Meet,CountArith,TreeCount}.lean` | proved (WP-N, milestones N3–N4) |
| `infra-tree-potential` | The potential lemma: a walk without backtracking in a tree is a geodesic; a nonempty convex set whose points have $0$, $1$ or $2$ neighbours in it is a vertex, an edge or a line; a height function that ascends by one at exactly one neighbour below its top level $w$ has a locus as top level and equals $w$ minus the distance to it | `ForMathlib/Combinatorics/SimpleGraph/Tree/Geodesic.lean`, `Extensions/Tree/{LocusCriterion,Potential}.lean` | proved (WP-N, milestone N6a: the graph-theoretic part) |
| `infra-lattice-tree` | The lattice tree: a graph given by a parent map is a tree; the tree of the sublattices of $\mathbb{Z}_p^2$ with cyclic quotient ($\bigsqcup_n \mathbb{P}^1(\mathbb{Z}/p^n)$) is a tree with $p + 1$ neighbours at every vertex; the lattice of a vertex and of its parent; Theorem B evaluated on spheres around the root | `ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean`, `Extensions/LatticeTree/{Basic,Lattice,Sphere}.lean` | proved (WP-N, milestone N5: the rooted model) |
| `thm-tree-dictionary` | **The dictionary between optimal embeddings and distances**: for matrices $\tau_1, \tau_2 \in M_2(\mathbb{Z}_p)$ of discriminants $p^{2w_i}D_i$ that do not commute, the locus of each is a vertex, an edge or a line; optimal embedding at a vertex is distance $w_i$ from the locus; the position of the two loci is read off $v_p(\det(\tau_1\tau_2 - \tau_2\tau_1))$; the number of vertices at which both are optimally embedded is `localFactor`; the same count for integer invariants $(d_1, d_2, x)$, with $m = (d_1d_2 - x^2)/4$ | `Extensions/LatticeTree/{Optimal,Basis,Height,LocalStep,OptimalHeight,HeightLocus,Resultant,Position,Diagonal,LineLine,Dictionary,Examples,Invariants}.lean` | proved (WP-N, milestones N6 and N7a; every prime including $2$) |
| `thm-local-pair` | **The Hilbert symbol, and when a pair of matrices with given invariants exists**: for nonzero integers $a, b$ and every prime $p$, the formula `hilbertSym p a b` is $1$ if and only if $z^2 = ax^2 + by^2$ has a nonzero solution in $\mathbb{Z}_p$; a pair of matrices over $\mathbb{Z}_p$ with invariants $(d_1, d_2, x)$ gives a nonzero solution of $Z^2 = d_1X^2 - mY^2$, $m = (d_1d_2 - x^2)/4$; for $d_1, d_2 \equiv 0, 1 \pmod 4$, $d_1 \ne 0$, $m \ne 0$, such a pair exists if and only if $(d_1, -m)_p = 1$; hence the factor $N_p(m_x)$ of Definition 1 of `q-3-0-1`, with its condition on the symbol, is the number of common optimal vertices of every pair with invariants $(d_1, d_2, x)$, and $0$ if there is none (Corollary 4) | `Extensions/HilbertSymbol.lean`, `Extensions/HilbertSymbol/{Zero,Odd,Two}.lean`, `Extensions/LatticeTree/{PairDescent,LocalPair}.lean`, `Extensions/LocalCount.lean` | proved (WP-N, milestones N7d, N7e; every prime including $2$) |
| `thm-global-count` | **The count for two discriminants, and Theorem F from its cited inputs**: the conductor exponent, the maximal discriminant and the type of a discriminant $d$ at a prime $p$, read off $d$; for integers $d_1, d_2 \equiv 0, 1 \pmod 4$ and $x$ with $x^2 < d_1d_2$, $x \equiv d_1d_2 \pmod 2$, the number of vertices at which two matrices over $\mathbb{Z}_p$ with invariants $(d_1, d_2, x)$ are optimally embedded is `localFactor` of these local data, and it is $1$ when $p \nmid m$; elementary properties of the formula `hilbertSym`; Theorem F for an abstract system of data whose properties (F1)–(F4) are the statements quoted from the literature: its valuation is `valuationFormulaRat`; the index condition: the three further conditions of a supersingular index follow from the Hilbert condition, $(d_1, -m)_p = (d_2, -m)_p$, and the values of $v_\ell(\tilde m)$ at a supersingular index | `Extensions/GlobalCount.lean`, `Extensions/TheoremF.lean`, `Extensions/SupersingularAtTwo.lean`, `Extensions/SupersingularIndex.lean`, `Extensions/SupersingularValuation.lean` | proved (WP-N, milestones N7c, N8a); (F1)–(F4) are hypotheses of the statement on Theorem F (fields of `TheoremFInputs`), argued in `q-3-0-1`, Part 7, and not formalized; they are consistent (`TheoremFInputs.nonempty`, `Extensions/LocalCount.lean`) |
| `q-3-0-1` | **Question 3.0.1** — the local factor at conductor primes; Lauter–Viray's count without the coprimality hypothesis; the factor at `ℓ` for every pair of conductors (Theorem F); invertible ideals at a conductor prime | `Extensions/LocalFactor.lean`, `Extensions/EllFactor.lean` (closed forms), `Extensions/GlobalFormula.lean` (the right-hand side of Theorem F as a function), `Extensions/GlobalFormulaVectors.lean` (227 values checked against class-polynomial resultants) | research layer: prose + numerical audit; in Lean: Theorem B and the dictionary (`thm-tree-count`, `thm-tree-dictionary`), the factor $N_p(m_x)$ as a count of vertices (`thm-local-pair`), Theorem F from its cited inputs (`thm-global-count`); not in Lean: the cited inputs, Lemma G, Proposition D |

Chapter 2 documents (Gross–Zagier, Dorman, Lauter–Viray statements) are added by WP-I;
the statements have been checked against [LV15b] and against computation (ERRATA E7–E10).

Lemmas 3.2.2/3.2.7/3.2.8 were rewritten to the short routes of
[WORKPLAN.md](../WORKPLAN.md) §3 (R5) before their Lean proofs (WP-D); the thesis's own
arguments are summarized in the Remarks of each document.

## Style of a proof document

Adopted 2026-12-02, from the review of PR 40. AGENTS.md §4 fixes the section order; this
fixes the voice. The target is a number-theory paper in the style of the thesis, not a
de-formalized Lean specification.

1. **Mathematics in the proof, plumbing below it.** `## Statement` and `## Proof` contain
   mathematics only. Lean pointers, work-package and route labels, erratum codes, dates,
   audit results and remarks on truncated subtraction go in `## Remarks`,
   `## Lean correspondence` or (research layer) `## Evidence`. A blueprint fragment
   typesets as part of a paper: no tracker language in its text; a correction to the 2020
   thesis is stated mathematically, with the counterexample.
2. **No prover artifacts.** Work with classes modulo `p^s`, not with representatives in
   `[0, p^s)` carried through a proof to mirror `Finset.range`; say once why a condition is
   well defined on classes. A hypothesis that is there only because the Lean statement has
   it is mentioned in Remarks.
3. **The idea before the algebra.** At each load-bearing step, one or two sentences say
   what is about to happen and why, before the computation.
4. **Sentences, not semicolons.** Displayed equations are carried by complete sentences.
   Slow down at conceptual seams; move through routine algebra without making the reader
   unpack it.
5. **One notation.** `r_d(n)`, `R_d(n)` for the counts of all and of invertible ideals
   (notation (N7)); `ρ_d(p^i)` for the number of roots of `g` modulo `p^i` (N12), never
   `R(·)`. Results are referred to descriptively in running prose ("the lifting lemma");
   a single-letter tag that Lean docstrings cite is kept once, as an alias at the
   statement or in the Lean correspondence table.
