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
import QuadraticOrder.Glue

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

**Status.** Covers WP-0 foundations, WP-A, WP-A2, WP-B, WP-C, WP-E, WP-F and WP-H (H1, H3).
WP-D, WP-G and H2 add their headlines as they land.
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
  add_smul_tau_mem_canonicalIdeal_iff intCast_mem_canonicalIdeal_iff
  natCast_pow_mem_canonicalIdeal_iff_of_prime canonicalIdeal_minimal_pow_of_prime
  idealIndex_canonicalIdeal_eq_pow
  canonicalAdmissible_congr canonicalIdeal_eq_of_modEq canonicalIdeal_eq_iff_of_prime
  exists_canonicalIdeal_eq_of_prime
  eval_map_poly_intCast_eq_zero_iff canonicalAdmissible_iff_eval_eq_zero
  canonicalParamIdeal coe_canonicalParamIdeal canonicalParamIdeal_bijective
  canonicalIdealEquiv coe_canonicalIdealEquiv_apply
  idealCount_prime_pow_eq_sum_rootCount_of_prime

/-! ## WP-F: Theorem 3.1.2* (headline #1) and the root-count table (F0–F2) -/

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
  kroneckerAtPrime_two_eq_zero_iff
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
  rootCountMod_prime_pow_of_le_two_mul rootCountMod_prime_pow_two_mul_add_one_of_ramified
  rootCountMod_prime_pow_eq_zero_of_ramified rootCountMod_prime_pow_eq_zero_of_inert
  rootCountMod_prime_pow_of_split

/-! ## WP-E: Proposition 3.1.1 (maximal order), by root counts (route R2)

The first block lists the three statements frozen by WP-0 (`MaximalCase.lean`);
the second the root-count lemmas E1 they rest on
(`RootCounting/{IntegerRoots,Maximal}.lean`). -/

assert_standard_axioms
  maximalIdealCount_split maximalIdealCount_inert maximalIdealCount_ramified

assert_standard_axioms
  eval_map_poly_eq_zero_iff_dvd_normEval rootCountMod_eq_zero rootCountMod_eq_one
  rootCountMod_eq_two rootCountMod_pow_zero emod_four_of_isFundamentalDiscriminant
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

/-! ## WP-H (H1, H3): prime-power factorization and transfer to the maximal order

`invertibleIdealCount_eq_prod_primeFactors` (H2) is still a `sorry` stub and is
deliberately not listed. -/

assert_standard_axioms
  idealCount_eq_prod_primeFactors idealCount_eq_of_coprime_conductor

assert_standard_axioms
  idealCount_one idealCount_eq_prod_primeFactors_of_pos
  emod_four_mul_sq normEval_mul_sq_conductor rootCountMod_eq_of_coprime_conductor
  idealCount_eq_of_coprime_of_eq_mul_sq

end QuadraticOrder
