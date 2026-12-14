import ForMathlib.Combinatorics.SimpleGraph.Tree.Metric
import ForMathlib.Combinatorics.SimpleGraph.Tree.Convex
import ForMathlib.Combinatorics.SimpleGraph.Tree.Segment
import ForMathlib.Combinatorics.SimpleGraph.Tree.Regular
import ForMathlib.Combinatorics.SimpleGraph.Tree.Geodesic
import ForMathlib.RingTheory.Ideal.LocallyPrincipal
import QuadraticOrder.Basic
import QuadraticOrder.Norm
import QuadraticOrder.Discriminant
import QuadraticOrder.Coords
import QuadraticOrder.Conj
import QuadraticOrder.Domain
import QuadraticOrder.Defs.Setup
import QuadraticOrder.Defs.Counting
import QuadraticOrder.RootCounting
import QuadraticOrder.RootCounting.CompleteSquare
import QuadraticOrder.RootCounting.Symbol
import QuadraticOrder.RootCounting.ConductorValuation
import QuadraticOrder.RootCounting.Order
import QuadraticOrder.Prime
import QuadraticOrder.Prime.ConductorPrime
import QuadraticOrder.Index.Basic
import QuadraticOrder.Index.Primary
import QuadraticOrder.Index.Invertible
import QuadraticOrder.Index.InvertibleBasic
import QuadraticOrder.Index.InvertibleCoprime
import QuadraticOrder.Units
import QuadraticOrder.CanonicalForm
import QuadraticOrder.CanonicalForm.Membership
import QuadraticOrder.CanonicalForm.Index
import QuadraticOrder.CanonicalForm.Uniqueness
import QuadraticOrder.CanonicalForm.Existence
import QuadraticOrder.CanonicalForm.Count
import QuadraticOrder.CanonicalForm.Bijection
import QuadraticOrder.CanonicalForm.Invertible
import QuadraticOrder.Localization
import QuadraticOrder.RootCounting.IntegerRoots
import QuadraticOrder.RootCounting.Maximal
import QuadraticOrder.RootCounting.CoprimeConductor
import QuadraticOrder.MaximalCase
import QuadraticOrder.IdealCount
import QuadraticOrder.InvertibleCount
import QuadraticOrder.InvertibleCount.Summation
import QuadraticOrder.InvertibleCount.RootLift
import QuadraticOrder.InvertibleCount.Levels
import QuadraticOrder.InvertibleCount.Uniform
import QuadraticOrder.InvertibleCount.Torus
import QuadraticOrder.Glue
import QuadraticOrder.Extensions.LocalFactor
import QuadraticOrder.Extensions.LocalFactorVectors
import QuadraticOrder.Extensions.EllFactor
import QuadraticOrder.Extensions.GlobalFormula
import QuadraticOrder.Extensions.GlobalFormulaVectors
import QuadraticOrder.Extensions.Tree.GateCount
import QuadraticOrder.Extensions.Tree.Locus
import QuadraticOrder.Extensions.Tree.LocusProfile
import QuadraticOrder.Extensions.Tree.Skeleton
import QuadraticOrder.Extensions.Tree.Bridge
import QuadraticOrder.Extensions.Tree.Apart
import QuadraticOrder.Extensions.Tree.Meet
import QuadraticOrder.Extensions.Tree.CountArith
import QuadraticOrder.Extensions.Tree.TreeCount
import QuadraticOrder.Extensions.Tree.LocusCriterion
import QuadraticOrder.Extensions.Tree.Potential
import QuadraticOrder.Extensions.LatticeTree.Basic
import QuadraticOrder.Extensions.LatticeTree.Lattice
import QuadraticOrder.Extensions.LatticeTree.Sphere
import QuadraticOrder.Extensions.LatticeTree.Optimal
import QuadraticOrder.Extensions.LatticeTree.Basis
import QuadraticOrder.Extensions.LatticeTree.Height
import QuadraticOrder.Extensions.LatticeTree.LocalStep
import QuadraticOrder.Extensions.LatticeTree.Diagonal
import QuadraticOrder.Extensions.LatticeTree.OptimalHeight
import QuadraticOrder.Extensions.LatticeTree.HeightLocus
import QuadraticOrder.Extensions.LatticeTree.LineLine
import QuadraticOrder.Extensions.LatticeTree.Resultant
import QuadraticOrder.Extensions.LatticeTree.Position
import QuadraticOrder.Extensions.LatticeTree.Dictionary
import QuadraticOrder.Extensions.LatticeTree.Examples
import QuadraticOrder.Extensions.LatticeTree.Invariants
import QuadraticOrder.Extensions.GlobalCount
import QuadraticOrder.Extensions.TheoremF
import QuadraticOrder.Extensions.HilbertSymbol.Zero
import QuadraticOrder.Extensions.HilbertSymbol.Odd
import QuadraticOrder.Extensions.HilbertSymbol.Two
import QuadraticOrder.Extensions.HilbertSymbol
import QuadraticOrder.Extensions.LatticeTree.PairDescent
import QuadraticOrder.Extensions.LatticeTree.LocalPair
import QuadraticOrder.Extensions.LocalCount
import QuadraticOrder.Extensions.SupersingularAtTwo
import QuadraticOrder.Extensions.SupersingularIndex
import QuadraticOrder.Extensions.SupersingularValuation
import QuadraticOrder.Harness.Enumerate
import QuadraticOrder.Harness.Regression
import QuadraticOrder.Harness.AxiomAudit

/-!
# Quadratic-order formalization

**Thesis.** This is the import root for the quadratic-order portion of the
thesis, principally Chapters 1 and 3, with the corrections in `ERRATA.md`.

**Human-readable companion.** The review surface is the collection under
`proofs/`; `proofs/README.md` maps each result to its Lean home and blueprint
fragment.

**This file exposes:** every public declaration in the quadratic-order
development, including the frozen statement layer, proof modules, and the
brute-force regression harness.

**Proof strategy.** This file contains no proof.  Its import order records the
development order: definitions, arithmetic engines, order infrastructure,
headline counting results, glue, and finally the independent test oracle and
the axiom audit.

**Status.** WP-0 import hub.  Every statement frozen by WP-0 is proved in its
owning work-package file (the last five by WP-D); the library has no `sorry`.
-/
