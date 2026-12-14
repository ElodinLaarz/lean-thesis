import QuadraticOrder.Prime
import QuadraticOrder.Prime.ConductorPrime
import QuadraticOrder.Index.Basic
import QuadraticOrder.Index.Primary
import QuadraticOrder.Units
import QuadraticOrder.CanonicalForm
import QuadraticOrder.CanonicalForm.Bijection
import QuadraticOrder.Discriminant
import QuadraticOrder.Conj
import QuadraticOrder.Domain
import QuadraticOrder.RootCounting
import QuadraticOrder.IdealCount
import QuadraticOrder.MaximalCase
import QuadraticOrder.Index.Invertible
import QuadraticOrder.InvertibleCount
import QuadraticOrder.Glue
import QuadraticOrder.InvertibleCount.Torus
import QuadraticOrder.Localization
import ForMathlib.Combinatorics.SimpleGraph.Tree.Segment
import QuadraticOrder.Extensions.Tree.GateCount
import QuadraticOrder.Extensions.Tree.TreeCount
import QuadraticOrder.Extensions.LatticeTree.Lattice
import QuadraticOrder.Extensions.LatticeTree.Sphere
import QuadraticOrder.Extensions.Tree.Potential
import QuadraticOrder.Extensions.LatticeTree.Optimal
import QuadraticOrder.Extensions.LatticeTree.HeightLocus
import QuadraticOrder.Extensions.LatticeTree.Dictionary
import QuadraticOrder.Extensions.LatticeTree.Examples
import QuadraticOrder.Extensions.LatticeTree.Invariants
import QuadraticOrder.Extensions.GlobalFormula
import QuadraticOrder.Extensions.LocalCount
import QuadraticOrder.Extensions.SupersingularIndex
import QuadraticOrder.Extensions.SupersingularValuation

/-!
# Axiom audit (build-time gate)

**Thesis.** Not a thesis result.  This file mechanizes the "definition of done"
of `AGENTS.md` §5: every headline theorem of a completed work package must
depend only on the three standard axioms `propext`, `Classical.choice`,
`Quot.sound` — in particular not on `sorryAx`, and not on compiler trust
(`Lean.ofReduceBool`, which `native_decide` introduces).

**Human-readable companion.** `WORKPLAN.md` §5 (working agreement 3) and the
Lean-correspondence table at the end of each `proofs/<id>.md`.

**This file defines/checks:**

* `assert_standard_axioms c₁ c₂ …` — a command that fails elaboration (and so
  fails the build) unless each named declaration depends only on the standard
  axioms
* one `assert_standard_axioms` block per completed work package

**Proof strategy.** There is no proof.  The command calls Lean's own axiom
collector (the engine behind `#print axioms`) and compares the result with
the allowed list.

**How to use.** When a package removes its last `sorry`, add its frozen
headline names to a block below in the same pull request.  A name listed here
that still depends on `sorry` breaks the build; that is the point.

**Status.** Covers WP-0 foundations, WP-A, WP-A2, WP-B, WP-C, WP-D (D1–D4), WP-E,
WP-F, WP-G and WP-H (H1, H2, H3), and WP-N (N1–N5, and the parts of N6 proved so
far).  With WP-D the last frozen `sorry` stubs are proved: the library contains no
`sorry`.
-/

open Lean Elab Command in
/-- `assert_standard_axioms c₁ c₂ …` checks that each declaration `cᵢ` depends
on no axiom other than `propext`, `Classical.choice` and `Quot.sound`, and
reports an error at the offending name otherwise. -/
elab "assert_standard_axioms " ids:(ppSpace colGt ident)+ : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← collectAxioms c
    let bad := axioms.filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwErrorAt id "{c} depends on non-standard axioms: {bad.toList}"

namespace QuadraticOrder

/-! ## Foundations: the order, its norm, primes over `p` (Prop 3.2.1) -/

assert_standard_axioms
  tau_minimal_poly normForm_mul normForm_eq_mul_conj tau_sub_tauConj_sq_of_valid_disc
  prime_inert_iff prime_ramified_iff prime_split_iff
  canonicalIdeal_eq_zSpan

/-! ## WP-A: index layer, primary bridge, unique prime over `p ∣ f`, units -/

assert_standard_axioms
  idealIndex_mul_of_codisjoint finite_setOf_idealIndex_eq idealCount_multiplicative
  isPrimary_of_idealIndex_prime_pow existsUnique_isPrime_mem_of_dvd_conductor
  units_eq_one_or_neg_one card_units_eq_two

/-! ## WP-A2: coordinates, conjugation, positive definiteness, domain -/

assert_standard_axioms
  exists_eq_add_smul_tau add_smul_tau_inj add_smul_tau_eq_zero_iff add_smul_tau_mul
  intCast_dvd_add_smul_tau_iff coordEquiv coordEquiv_symm_apply coordEquiv_add_smul_tau
  conj conj_tau conj_tauConj conj_conj conj_add_smul_tau mul_conj_add_smul_tau
  four_mul_normForm normForm_nonneg normForm_eq_zero_iff isDomain_of_isDiscriminant
  span_nat_le_of_idealIndex_eq natCast_mem_of_idealIndex_eq

/-! ## WP-B: square-root counts modulo `p^s` (Lemma 3.2.6), every prime -/

assert_standard_axioms
  cardSqrts_prime cardSqrts_prime_pow_coprime cardSqrts_prime_pow_even_val_reduction
  cardSqrts_prime_pow_even_val cardSqrts_odd_val_eq_zero cardSqrts_zero
  cardSqrts_two cardSqrts_four_odd cardSqrts_eight cardSqrts_two_pow_even_val
  ZMod.sqrtCard_two_pow_unit

/-! ## WP-C: the normal form (Lemma 3.2.4), every prime and every `d`

The first block lists the five statements frozen by WP-0
(`CanonicalForm/Bijection.lean`); the second the general lemmas C1–C6 they
specialize (`CanonicalForm/{Membership,Index,Uniqueness,Existence,Count}.lean`). -/

assert_standard_axioms
  idealIndex_canonicalIdeal canonicalIdeal_minimal_pow exists_canonicalIdeal_eq
  canonicalIdeal_inj idealCount_prime_pow_eq_sum_rootCount

assert_standard_axioms
  pow_eq_pow_mul_pow_of_add_eq
  add_smul_tau_mem_canonicalIdeal_iff intCast_mem_canonicalIdeal_iff
  natCast_pow_mem_canonicalIdeal_iff_of_prime canonicalIdeal_minimal_pow_of_prime
  idealIndex_canonicalIdeal_eq_pow
  canonicalAdmissible_congr canonicalIdeal_eq_of_modEq canonicalIdeal_eq_iff_of_prime
  exists_canonicalIdeal_eq_of_prime
  eval_map_poly_intCast_eq_zero_iff canonicalAdmissible_iff_eval_eq_zero
  canonicalParamIdeal coe_canonicalParamIdeal canonicalParamIdeal_bijective
  canonicalIdealEquiv coe_canonicalIdealEquiv_apply
  idealCount_prime_pow_eq_sum_rootCount_of_prime

/-! ## WP-F: Theorem 3.1.2* (headline #1) and the root-count table (F0–F2)

The second block follows the files `RootCounting/{CompleteSquare,Symbol,
ConductorValuation,Order}.lean`; the rows of Corollary U are in the namespace
`RootTable`. -/

assert_standard_axioms
  idealCount_prime_pow_of_le idealCount_prime_pow_ramified idealCount_prime_pow_inert
  idealCount_prime_pow_split

assert_standard_axioms
  idealCount_prime_pow_eq_sum_range
  rootCountMod_eq_card_filter rootCountMod_one rootCountMod_eq_cardSqrts_of_odd
  rootCountMod_eq_cardSqrts_of_four_dvd rootCountMod_prime_pow_eq_cardSqrts
  rootCountMod_two_pow_eq_cardSqrts
  kroneckerAtPrime_of_ne_two kroneckerAtPrime_two kroneckerAtPrime_eq_zero_iff_of_ne_two
  kroneckerAtPrime_two_eq_one_iff kroneckerAtPrime_two_eq_neg_one_iff
  kroneckerAtPrime_two_eq_zero_iff_of_emod_four kroneckerAtPrime_two_eq_zero_iff
  not_dvd_of_kroneckerAtPrime_ne_zero IsInert.not_dvd IsSplit.not_dvd
  IsFundamentalDiscriminant.emod_four IsFundamentalDiscriminant.emod_eight_cases
  IsFundamentalDiscriminant.not_sq_dvd_of_ne_two
  ConductorPrimeSetup.emod_four ConductorPrimeSetup.padicValNat_pos
  ConductorPrimeSetup.exists_eq_pow_mul ConductorPrimeSetup.four_dvd_of_two
  exists_eq_pow_mul_of_not_dvd exists_eq_pow_mul_of_ne_two_of_dvd exists_div_four_eq_pow_mul
  exists_div_four_eq_pow_mul_of_four_mod_eight exists_div_four_eq_pow_mul_of_zero_mod_eight
  valD4_of_ne_two valD4_two exists_eq_pow_valD4_mul_of_ne_two exists_div_four_eq_pow_valD4_mul
  valD4_of_ne_two_of_not_dvd valD4_of_ne_two_of_dvd valD4_two_of_odd
  valD4_two_of_four_mod_eight valD4_two_of_zero_mod_eight
  two_mul_padicValNat_le_valD4_add_two two_mul_padicValNat_le_valD4_of_ramified
  exists_rootCountMod_eq_cardSqrts_pow_valD4_mul
  rootCountMod_prime_pow_of_le_valD4 rootCountMod_prime_pow_eq_zero_of_odd_valD4
  rootCountMod_prime_pow_eq_zero_of_ne_two_of_inert rootCountMod_prime_pow_of_ne_two_of_split
  rootCountMod_two_pow_valD4_add_one_of_four_mod_eight
  rootCountMod_two_pow_eq_zero_of_four_mod_eight
  rootCountMod_two_pow_valD4_add_one_of_odd rootCountMod_two_pow_valD4_add_two_of_odd
  rootCountMod_two_pow_eq_zero_of_five_mod_eight rootCountMod_two_pow_of_one_mod_eight
  RootTable.up_to_threshold RootTable.Ramified.at_threshold_succ RootTable.Ramified.above
  RootTable.Inert.above RootTable.Split.above

/-! ## WP-E: Proposition 3.1.1 (maximal order), by root counts (route R2)

The first block lists the three statements frozen by WP-0 (`MaximalCase.lean`);
the second the root-count lemmas E1 they rest on
(`RootCounting/{IntegerRoots,Maximal}.lean`). -/

assert_standard_axioms
  maximalIdealCount_split maximalIdealCount_inert maximalIdealCount_ramified

assert_standard_axioms
  eval_map_poly_eq_zero_iff_dvd_normEval rootCountMod_eq_zero rootCountMod_eq_one
  rootCountMod_eq_two rootCountMod_pow_zero
  four_mul_normEval normEval_eq_mul_add normEval_add
  not_dvd_and_exists_dvd_normEval_of_kroneckerAtPrime_eq_one
  not_dvd_normEval_of_kroneckerAtPrime_eq_neg_one dvd_of_kroneckerAtPrime_eq_zero
  not_dvd_two_mul_sub_of_dvd_normEval exists_dvd_normEval_pow_succ exists_dvd_normEval_pow
  dvd_normEval_pow_iff rootCountMod_prime_pow_eq_two rootCountMod_prime_pow_eq_zero
  exists_dvd_normEval_of_dvd dvd_two_mul_sub_of_dvd_normEval dvd_sub_of_dvd_normEval
  rootCountMod_prime_eq_one not_sq_dvd_normEval rootCountMod_prime_pow_eq_zero_of_dvd
  rootCountMod_prime_pow_of_kroneckerAtPrime_eq_one
  rootCountMod_prime_pow_of_kroneckerAtPrime_eq_neg_one
  rootCountMod_prime_of_kroneckerAtPrime_eq_zero
  rootCountMod_prime_pow_of_kroneckerAtPrime_eq_zero

/-! ## WP-G: Corollary 3.1.3* (headline #2) and invertibility, by route R3

The first block lists the five statements frozen by WP-0 (`InvertibleCount.lean`,
`Index/Invertible.lean`).  The second lists the lemmas G0–G5 they rest on: the
calculus of invertible ideals (`Index/InvertibleBasic.lean`), the criterion for
normal-form ideals (`CanonicalForm/Invertible.lean`), the coprime-to-conductor
induction (`Index/InvertibleCoprime.lean`, with the two-factor CRT bijection exported
from `Index/Basic.lean`), and the count
(`InvertibleCount/{Summation,RootLift,Levels,Uniform}.lean`; the table of `E_s` is the
namespace `ExactRoots`, and (V3) is in `RootCounting/ConductorValuation.lean`). -/

assert_standard_axioms
  invertibleIdealCount_prime_pow_trivial invertibleIdealCount_prime_pow_ramified
  invertibleIdealCount_prime_pow_inert invertibleIdealCount_prime_pow_split
  isInvertibleIdeal_of_coprime_conductor

assert_standard_axioms
  IsInvertibleIdeal.ne_bot isInvertibleIdeal_span_singleton isInvertibleIdeal_top
  IsInvertibleIdeal.of_mul_left IsInvertibleIdeal.of_mul_right IsInvertibleIdeal.mul
  isInvertibleIdeal_mul_iff isInvertibleIdeal_of_mul_eq_span_natCast
  exists_mul_eq_span_natCast_mul
  tau_sub_mul_tauConj_sub canonicalIdeal_eq_span_pow_of_eq_two_mul
  isInvertibleIdeal_canonicalIdeal_of_eq_two_mul canonicalIdeal_mul_span_eq_span_pow
  isInvertibleIdeal_canonicalIdeal_of_not exists_mem_canonicalIdeal_tau_sub_mul_eq
  not_isInvertibleIdeal_canonicalIdeal isInvertibleIdeal_canonicalIdeal_iff
  isInvertibleIdeal_canonicalIdeal_iff_of_dvd
  sup_span_natCast_mul_sup_span_natCast idealIndex_sup_span_natCast
  mul_sup_span_natCast_eq_left idealSplitEquiv coe_idealSplitEquiv_fst
  coe_idealSplitEquiv_snd coe_idealSplitEquiv_symm
  not_sq_dvd_normEval_of_not_dvd_conductor
  exists_mul_eq_span_natCast_of_idealIndex_prime_pow
  exists_mul_eq_span_natCast_of_coprime_conductor
  card_filter_val_eq_card_filter_range invertibleRootCount invertibleRootCount_zero
  invertibleRootCount_of_pos card_isInvertibleIdeal_canonicalIdeal
  invertibleIdealCount_prime_pow_eq_sum_invertibleRootCount
  invertibleIdealCount_prime_pow_eq_sum_range
  rootCountMod_eq_card_filter_range card_filter_range_mul_of_mod
  pow_succ_dvd_normEval_iff_mod mul_invertibleRootCount_add_rootCountMod
  ConductorPrimeSetup.natCast_dvd ConductorPrimeSetup.isDiscriminant
  mul_invertibleRootCount_add_rootCountMod_of_setup
  ExactRoots.below_even ExactRoots.below_odd
  ExactRoots.Ramified.at_threshold ExactRoots.Ramified.at_threshold_succ
  ExactRoots.Ramified.above ExactRoots.Inert.at_threshold ExactRoots.Inert.above
  ExactRoots.Split.at_threshold ExactRoots.Split.above
  sum_range_invertibleRootCount_two_mul invertibleIdealCount_prime_pow_of_lt_two_mul
  invertibleIdealCount_prime_pow_of_ramified invertibleIdealCount_prime_pow_of_inert
  invertibleIdealCount_prime_pow_of_split
  valD4_le_two_mul_add_one kroneckerAtPrime_eq_zero_of_two_mul_lt_valD4

/-! ## WP-H: prime-power factorization (H1, H2) and transfer to the maximal order (H3)

The first block lists the three statements frozen by WP-0 (`Glue.lean`); the second
the general forms and the lemmas they rest on. -/

assert_standard_axioms
  idealCount_eq_prod_primeFactors idealCount_eq_of_coprime_conductor
  invertibleIdealCount_eq_prod_primeFactors

assert_standard_axioms
  idealCount_one idealCount_eq_prod_primeFactors_of_pos
  emod_four_mul_sq normEval_mul_sq_conductor rootCountMod_eq_of_coprime_conductor
  idealCount_eq_of_coprime_of_eq_mul_sq
  invertibleIdealCount_one isInvertibleIdeal_iff_sup_span_natCast
  invertibleIdealCount_multiplicative invertibleIdealCount_eq_prod_primeFactors_of_pos

/-! ## WP-D: the localization suite (Lemmas 3.2.2, 3.2.7, 3.2.8) and Theorem 3

The first block lists the five statements frozen by WP-0 (`Localization/{Basic,
PrincipalMin,PrincipalEq}.lean`, `Index/Invertible.lean`); the second the lemmas they
rest on; the third the statements about a general commutative ring behind
`isInvertibleIdeal_iff_isLocallyPrincipal`
(`ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean`). -/

assert_standard_axioms
  exists_int_denominator isUnit_algebraMap_atPrime_iff_not_dvd_norm
  comap_map_span_tau_sub_eq_canonicalIdeal map_span_tau_sub_eq_iff
  isInvertibleIdeal_iff_isLocallyPrincipal

assert_standard_axioms
  intCast_mem_iff_dvd_of_natCast_mem conj_mem_iff_of_natCast_mem
  add_smul_tau_mem_iff_dvd_normForm exists_mul_conj_eq_intCast_of_notMem
  normEval_ne_zero canonicalAdmissible_add_padicValInt
  comap_map_eq_self_of_natCast_pow_mem map_canonicalIdeal_eq_map_span_tau_sub
  algebraMap_natCast_pow_mem_map_span_tau_sub_iff
  map_span_tau_sub_eq_iff_canonicalIdeal_eq

assert_standard_axioms
  Ideal.isPrincipal_of_mul_eq_span_singleton Ideal.exists_mem_forall_mul_mem_of_fg
  Ideal.isPrincipal_map_of_mul_eq_span_singleton
  Ideal.mul_colon_eq_span_singleton_of_isPrincipal_map
  Ideal.exists_mul_eq_span_singleton_iff_isPrincipal_map

/-! ## Research layer: the torus factor (Proposition E of `proofs/q-3-0-1.md`, thesis §3.4)

For `m ≥ 2w` the number of invertible ideals of norm `p^m` is `#T(ℤ/p^w)` times the
number of ideals of norm `p^{m−2w}` of the maximal order. -/

assert_standard_axioms
  kroneckerAtPrime_trichotomy torusCard_of_ramified torusCard_of_inert torusCard_of_split
  torusCard_cast invertibleIdealCount_prime_pow_eq_torusCard_mul

/-! ## WP-N: the tree toolkit (N1) and the counting engine (N2), `proofs/infra-tree.md`

The first block is the metric toolkit for trees
(`ForMathlib/Combinatorics/SimpleGraph/Tree/{Metric,Convex,Segment}.lean`): the neighbour
towards a vertex, separation by an edge, convex sets, gates, unions, segments.  The
second is the counting engine in a tree whose vertices all have `p + 1` neighbours
(`ForMathlib/Combinatorics/SimpleGraph/Tree/Regular.lean`,
`Extensions/Tree/GateCount.lean`): branches, fibres of the gate map, and the counting
formula. -/

assert_standard_axioms
  SimpleGraph.Connected.exists_adj_dist_add_one_eq
  SimpleGraph.IsTree.eq_of_adj_of_dist_add_one_eq
  SimpleGraph.IsTree.dist_eq_add_one_or_of_adj
  SimpleGraph.Connected.dist_add_one_eq_of_dist_add_dist_eq
  SimpleGraph.IsTree.dist_eq_of_adj_of_sides
  SimpleGraph.IsConvex SimpleGraph.distTo
  SimpleGraph.distTo_le SimpleGraph.exists_mem_dist_eq_distTo
  SimpleGraph.distTo_eq_zero_of_mem SimpleGraph.Connected.distTo_eq_zero_iff
  SimpleGraph.distTo_singleton SimpleGraph.distTo_eq_add_distTo
  SimpleGraph.distTo_eq_dist_add_distTo_of_gate SimpleGraph.distTo_eq_dist_of_gate
  SimpleGraph.IsTree.mem_of_isConvex_of_adj
  SimpleGraph.IsTree.dist_eq_dist_add_one_of_isConvex
  SimpleGraph.IsTree.exists_gate SimpleGraph.Connected.eq_of_gate
  SimpleGraph.IsTree.existsUnique_gate
  SimpleGraph.IsTree.mem_of_isConvex_of_dist_add_dist_eq
  SimpleGraph.IsTree.isConvex_union
  SimpleGraph.isConvex_empty SimpleGraph.isConvex_singleton SimpleGraph.isConvex_pair
  SimpleGraph.Connected.isConvex_univ
  SimpleGraph.segment SimpleGraph.mem_segment
  SimpleGraph.left_mem_segment SimpleGraph.right_mem_segment SimpleGraph.segment_comm
  SimpleGraph.Connected.segment_self SimpleGraph.IsTree.segment_eq_insert
  SimpleGraph.IsTree.isConvex_segment SimpleGraph.IsTree.finite_segment
  SimpleGraph.IsTree.ncard_segment SimpleGraph.IsTree.segment_subset_of_isConvex
  SimpleGraph.IsTree.existsUnique_mem_segment_dist_eq
  SimpleGraph.IsTree.dist_add_dist_eq_of_mem_segment

assert_standard_axioms
  Set.Finite.ncard_biUnion_of_ncard_eq
  SimpleGraph.IsTree.ncard_setOf_adj_dist_eq_add_one
  SimpleGraph.IsTree.finite_branch SimpleGraph.IsTree.ncard_branch
  SimpleGraph.Connected.gateFibre_zero SimpleGraph.IsTree.finite_gateFibre
  SimpleGraph.IsTree.ncard_gateFibre_succ
  ncard_gateFibre finite_setOf_distTo_eq ncard_setOf_distTo_eq_sum

/-! ## WP-N: Definition 1 (N3) and Theorem B (N4), `proofs/thm-tree-count.md`

Complements on convex sets (`ForMathlib/Combinatorics/SimpleGraph/Tree/Glue.lean`); loci
and their relative position (`Extensions/Tree/{Locus,LocusProfile}.lean`); the count for
loci apart and for loci meeting
(`Extensions/Tree/{Skeleton,Bridge,Apart,Meet}.lean`); the comparison with `localFactor`
(`Extensions/Tree/CountArith.lean`); and Theorem B itself
(`Extensions/Tree/TreeCount.lean`). -/

assert_standard_axioms
  SimpleGraph.IsTree.isConvex_inter SimpleGraph.IsTree.exists_gate_mem_inter
  SimpleGraph.IsTree.distTo_eq_distTo_inter SimpleGraph.IsTree.mem_of_adj_of_notMem
  SimpleGraph.IsTree.neighborSet_inter_union_of_notMem
  SimpleGraph.ncard_neighborSet_inter_union
  SimpleGraph.IsTree.dist_eq_of_isConvex_of_forall_le
  SimpleGraph.IsTree.segment_eq_pair
  SimpleGraph.IsTree.exists_setOf_mem_segment_dist_eq
  SimpleGraph.IsTree.adj_iff_of_mem_segment
  SimpleGraph.IsTree.ncard_neighborSet_inter_segment

assert_standard_axioms
  IsLocus LocusType.profile InPosition
  dist_line adj_line_iff isConvex_range_line neighborSet_inter_range_line
  IsLocus.nonempty IsLocus.isConvex IsLocus.ncard_neighborSet_inter
  sideProfile exists_eq_image_Icc_of_subset_range_line segment_line
  distTo_image_Icc_line setOf_distTo_image_Icc_line
  IsLocus.exists_segment_eq IsLocus.setOf_distTo_eq IsLocus.setOf_dist_eq

assert_standard_axioms
  ncard_setOf_distTo_eq_sum_toFinset ncard_setOf_distTo_eq_ncard_mul
  mem_union_and_contributing_iff
  IsBridge IsBridge.of_forall_le IsBridge.symm IsBridge.skeleton_comm
  IsBridge.isConvex_left_union IsBridge.isConvex_skeleton
  IsBridge.dist_eq_of_mem_left IsBridge.distTo_right_of_mem_left
  IsBridge.distTo_left_of_mem_segment IsBridge.eq_of_mem_left_of_mem_segment
  IsBridge.notMem_right_of_mem_left IsBridge.neighborSet_inter_skeleton_of_mem_left
  IsBridge.ncard_neighborSet_inter_skeleton_left
  IsBridge.ncard_neighborSet_inter_skeleton_of_mem_segment
  apartCount ncard_setOf_distTo_of_forall_dist_le
  meetCount ncard_setOf_distTo_of_inter_finite

assert_standard_axioms
  sphere_one sideCount_eq localFactor_of_lt apartCount_eq_localFactor
  meetCount_zero localFactor_two_mul_add meetCount_zero_eq_localFactor
  meetCount_vertex_vertex meetCount_edge_edge meetCount_edge_line meetCount_line_edge
  meetCount_line_line
  ncard_setOf_distTo_eq_localFactor_of_apart IsLocus.deg_add_deg_le
  ncard_setOf_distTo_eq_localFactor_of_inter_eq_singleton
  ncard_setOf_distTo_eq_localFactor_of_eq_vertex
  ncard_setOf_distTo_eq_localFactor_of_eq_edge
  ncard_setOf_distTo_eq_localFactor_of_edge_subset_line
  ncard_setOf_distTo_eq_localFactor_of_line_supset_edge
  ncard_setOf_distTo_eq_localFactor_of_line_line
  ncard_setOf_distTo_eq_localFactor

/-! ## WP-N: the lattice tree (N5), `proofs/infra-lattice-tree.md`

A graph given by a parent map is a tree
(`ForMathlib/Combinatorics/SimpleGraph/Tree/Rooted.lean`); the tree of the sublattices of
`ℤ_p²` with cyclic quotient, in which every vertex has `p + 1` neighbours
(`Extensions/LatticeTree/Basic.lean`); the lattice of a vertex
(`Extensions/LatticeTree/Lattice.lean`); Theorem B in this tree
(`Extensions/LatticeTree/Sphere.lean`). -/

assert_standard_axioms
  SimpleGraph.ofParent SimpleGraph.IsRooted SimpleGraph.isRooted_ofParent
  SimpleGraph.IsRooted.adj_parent SimpleGraph.IsRooted.level_eq_or_of_adj
  SimpleGraph.IsRooted.eq_parent_of_adj_of_level_le
  SimpleGraph.IsRooted.exists_walk_length_eq_level SimpleGraph.IsRooted.connected
  SimpleGraph.IsRooted.level_le_add_length SimpleGraph.IsRooted.dist_root
  SimpleGraph.IsRooted.isAcyclic SimpleGraph.IsRooted.isTree
  SimpleGraph.IsRooted.neighborSet_eq SimpleGraph.IsRooted.ncard_neighborSet

assert_standard_axioms
  LatticeVertex zmodPowReduce zmodPowReduce_apply zmodPowReduce_surjective
  ncard_zmodPowReduce_fibre
  LatticeVertex.level LatticeVertex.root LatticeVertex.parent LatticeVertex.level_parent
  LatticeVertex.fin_zero_eq_root LatticeVertex.eq_root_of_level_eq_zero
  LatticeVertex.fin_injective LatticeVertex.inf_injective
  latticeTree isRooted_latticeTree latticeTree_adj_iff latticeTree_isTree
  latticeTree_dist_root
  LatticeVertex.children_root LatticeVertex.children_fin_succ LatticeVertex.children_inf
  LatticeVertex.setOf_level_eq_zero LatticeVertex.setOf_level_eq_succ
  LatticeVertex.disjoint_range_fin_range_inf LatticeVertex.ncard_setOf_level_eq
  ncard_neighborSet_latticeTree

assert_standard_axioms
  natCast_mul_eq_zero_of_zmodPowReduce_eq_zero natCast_mul_eq_of_zmodPowReduce_eq
  zmodPowReduce_cast natCast_mul_cast_zmodPowReduce zmodPowReduce_toZModPow
  toZModPow_eq_zero_iff_dvd
  LatticeVertex.lattice LatticeVertex.mem_lattice_fin LatticeVertex.mem_lattice_inf
  LatticeVertex.mem_lattice_fin_iff_dvd LatticeVertex.mem_lattice_inf_iff_dvd
  LatticeVertex.lattice_root LatticeVertex.lattice_le_lattice_parent
  LatticeVertex.smul_mem_lattice_of_mem_lattice_parent
  LatticeVertex.pow_level_smul_mem_lattice LatticeVertex.vec_mem_lattice_fin
  LatticeVertex.vec_mem_lattice_inf

assert_standard_axioms
  localFactor_vertex_vertex_self sphere_zero_succ
  ncard_setOf_dist_root_eq_localFactor ncard_setOf_dist_root
  localFactor_vertex_vertex_eq_ncard_level
  LatticeVertex.axis LatticeVertex.axis_injective LatticeVertex.adj_axis
  isLocus_range_axis

/-! ## WP-N: the dictionary with matrices (N6)

`proofs/infra-tree-potential.md`: walks without backtracking in a tree are geodesics; a
convex set whose points all have `deg t` neighbours in it is a locus of type `t`; the
potential lemma.  `proofs/thm-tree-dictionary.md`: the count of simultaneous optimal
embeddings, conditional on the dictionary (`TreeDictionary p`, proved further down);
the step formula for the height of a matrix, its three local properties, and
the locus of a matrix (a vertex, an edge or a line, with height `w` minus the distance
to it); optimal embedding is height zero, hence the dictionary for one matrix
(`hasLocus_heightLocus`). -/

assert_standard_axioms
  SimpleGraph.IsTree.dist_add_eq_of_adj_of_ne SimpleGraph.IsTree.dist_eq_natAbs_of_adj_of_ne
  SimpleGraph.IsTree.injective_of_adj_of_ne
  range_eq_of_isConvex_of_ncard_eq_two IsLocus.range_eq_of_line
  exists_int_seq_of_forall_exists_adj_ne isLocus_of_isConvex_of_ncard_neighborSet_inter
  le_add_dist_of_forall_adj_le le_add_one_of_adj_of_ascent exists_eq_and_dist_le_of_ascent
  eq_sub_distTo_of_ascent isConvex_setOf_eq_of_ascent isLocus_setOf_eq_and_eq_sub_distTo

assert_standard_axioms
  ncard_setOf_isOptimalAt_eq_localFactor_of_inPosition
  ncard_setOf_isOptimalAt_eq_localFactor_of_treeDictionary

assert_standard_axioms
  LatticeVertex.adj_iff_exists_nbr LatticeVertex.nbr_injective
  LatticeVertex.basis_mul_dirMatrix height_eq_of_basis
  height_nbr_of_not_dvd height_nbr_of_dvd height_nbr_of_sq_dvd
  ncard_setOf_dvd_dirVal height_le exists_adj_height_eq_add_one exists_setOf_adj_height_eq
  isLocus_heightLocus height_eq_sub_distTo height_eq_zero_iff_distTo_eq
  isOptimalAt_iff_height_eq_zero hasLocus_heightLocus

/-! `proofs/thm-tree-dictionary.md`, Theorem 3: the resultant of two forms and the key
identity (Step 5); the position of the loci of two matrices (Step 6); the dictionary
`TreeDictionary p` (`treeDictionary`) and the count of simultaneous optimal embeddings,
with no hypothesis left. -/

assert_standard_axioms
  det_comm_mul_pow_level valuation_det_comm pow_dvd_formRes_iff not_dvd_formRes_of_vertex
  position_of_disjoint inter_eq_singleton_of_valuation_eq false_of_vertex_of_ne_vertex
  heightLocus_subset_of_edge add_two_le_valuation_of_edge_edge inPosition_heightLocus
  inPosition_heightLocus_valuation treeDictionary ncard_setOf_isOptimalAt_eq_localFactor
  two_mul_le_valuation_of_mem_inter HasForm.exists_conj_diagonal
  ncard_heightLocus_inter_of_line_line

/-! Concrete instances of the count (`LatticeTree/Examples.lean`): the hypotheses of the
theorem are satisfiable, for each type and for `p = 3` and `p = 2`. -/

assert_standard_axioms
  ncard_setOf_isOptimalAt_three_vertex_line ncard_setOf_isOptimalAt_three_vertex_one_line
  ncard_setOf_isOptimalAt_three_line_line ncard_setOf_isOptimalAt_two_edge_edge
  ncard_setOf_isOptimalAt_two_edge_line

/-! The count for integer invariants `(d₁, d₂, x)` (`LatticeTree/Invariants.lean`): the
determinant of the commutator is `m = (d₁ d₂ - x²)/4`; the type of an integer at `p`; the
count with `v_p(m)` the exponent of `p` in the integer `m`. -/

assert_standard_axioms
  four_mul_det_comm four_mul_det_comm_matrixDisc valuation_intCast
  isFundamentalAt_intCast_iff isFundamentalAtInt_vertex_iff isFundamentalAtInt_line_iff
  isFundamentalAtInt_edge_iff IsFundamentalDiscriminant.exists_isFundamentalAtInt
  det_comm_eq_intCast ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant
  HasInvariants.symm HasInvariants.ncard_setOf_isOptimalAt

/-! The right-hand side of Theorem F as a function (`Extensions/GlobalFormula.lean`): the
computable pieces are the library notions (`p`-adic valuation, the symbol `χ_D(p)`, the
type at `p`), and `valuationFormula` clears the denominators of `valuationFormulaRat`.
The table `Extensions/GlobalFormulaVectors.lean` pins `valuationFormula` to values of
`8 v_ℓ(J(d₁, d₂))` computed from class-polynomial resultants; its rows are `example`s
proved by `decide`. -/

assert_standard_axioms
  primeVal_eq_padicValNat powMod_eq legendreEuler_eq_legendreSym
  kroneckerSym_eq_kroneckerAtPrime localType_eq mem_admissibleX mem_primeDivisors
  valuationFormula_cast

/-! The count for two discriminants (`Extensions/GlobalCount.lean`): the conductor
exponent, the fundamental part and the type of a discriminant at `p`, computed by
functions, are the local data of the count; the factor is `1` at a prime not dividing
`m`; formal properties of the Hilbert symbol from its formula. -/

assert_standard_axioms
  eq_pow_mul_maximalDisc isFundamentalAtInt_maximalDisc conductorExp_eq_padicValNat
  four_mul_mInvariant mInvariant_ne_zero
  HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX
  HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt localFactor_zero
  localFactor_eq_one_of_not_dvd HasInvariants.ncard_setOf_isOptimalAt_eq_one
  hilbertSym_comm hilbertSym_eq_one_or_neg_one hilbertSym_mul_sq_left
  hilbertSym_mul_sq_right hilbertSym_eq_one_of_not_dvd

/-! The Hilbert symbol criterion (`Extensions/HilbertSymbol.lean` and the files under
`Extensions/HilbertSymbol/`): the symbol computed by `hilbertSym` is `1` if and only if
`z² = a x² + b y²` has a nonzero solution in `ℤ_p`, at odd `p` and at `p = 2`. -/

assert_standard_axioms
  hilbertSym_eq_one_iff_of_ne_two hilbertSym_two_eq_one_iff hilbertSym_eq_one_iff_hasZero
  hilbertSym_eq_one_iff

/-! Existence of a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`
(`LatticeTree/PairDescent.lean`, `LatticeTree/LocalPair.lean`): a pair gives a zero of
`Z² = d₁ X² - m Y²`; a zero gives a pair up to squares; the descent removes the squares;
a pair exists if and only if the symbol `(d₁, -m)_p` is `1`. -/

assert_standard_axioms
  HasInvariants.exists_zero hilbertSym_eq_one_of_hasInvariants existsPair_of_zero
  ExistsPair.descent ExistsPair.of_mul_sq exists_hasInvariants_of_exists_zero
  exists_hasInvariants_iff

/-! The local factor is the count (`Extensions/LocalCount.lean`): the function
`localFactorAt`, the factor `N_p(m_x)` of Definition 1 with the condition on the symbol,
is the number of common optimal vertices of every pair with invariants `(d₁, d₂, x)`, and
`0` if there is none. -/

assert_standard_axioms
  HasInvariants.hilbertSym_eq_one exists_hasInvariants_iff_of_mem_admissibleX
  nonempty_localPair_iff
  HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX
  LocalPair.optimalCount_eq_localFactorAt_of_mem_admissibleX
  localFactorAt_eq_zero_of_isEmpty localCount_eq_localFactorAt
  LocalPair.optimalCount_eq_localCount

/-! Theorem F over its cited inputs (`Extensions/TheoremF.lean`): for every system of
inputs `TheoremFInputs d₁ d₂ ℓ` — the properties (F1)–(F4), which are hypotheses and not
axioms — the valuation is `valuationFormulaRat d₁ d₂ ℓ`; and such systems exist. -/

assert_standard_axioms
  nodup_primeDivisors LocalPair.optimalCount_eq_localFactor
  LocalPair.optimalCount_eq_one LocalPair.optimalCount_eq_localFactorAt
  mul_pow_mem_admissibleX mInvariant_mul_pow hilbertSym_neg_mInvariant_mul_pow
  hilbertSym_eq_one_of_hilbertNegOnlyAt finprod_optimalCount
  TheoremFInputs.intersection_mul_orderCount
  TheoremFInputs.valuation_eq_valuationFormulaRat TheoremFInputs.unitCount_mul_valuation
  TheoremFInputs.nonempty_of_localPair TheoremFInputs.nonempty

/-! The index condition of Theorem F (`Extensions/SupersingularIndex.lean`): the symbol
`(d̃₁, -m̃)_ℓ` is `1` when `ℓ` splits in one of the two fields and when `ℓ ∤ m̃`, so
`IsSupersingularIndex` is the Hilbert condition of the prose theorem alone, also in the
form "the symbol is `-1` at `ℓ` and `1` at every other prime"; the symbol is symmetric in
the two discriminants. In `Extensions/SupersingularValuation.lean`: at a supersingular
index `v_ℓ(m̃)` is odd, `1`, or at least `2` according to the types of the two fields. -/

assert_standard_axioms
  hilbertSym_eq_one_of_localType_eq_line_left hilbertSym_eq_one_of_localType_eq_line_right
  hilbertSym_eq_one_of_not_dvd_mInvariant isSupersingularIndex_iff_hilbertNegOnlyAt
  hilbertNegOnlyAt_iff isSupersingularIndex_iff_forall_prime
  hilbertSym_neg_mInvariant_comm dvd_mInvariant_of_hilbertSym_eq_neg_one
  primeVal_mInvariant_odd_of_vertex primeVal_mInvariant_eq_one
  two_le_primeVal_mInvariant IsSupersingularIndex.primeVal_cases

end QuadraticOrder
