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

**Status.** Covers WP-0 foundations, WP-A, WP-A2, WP-B and WP-C.  WP-D … WP-H
add their headlines as they land.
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

end QuadraticOrder
