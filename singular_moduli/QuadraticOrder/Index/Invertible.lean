import QuadraticOrder.Defs.Counting
import QuadraticOrder.Index.InvertibleCoprime
import QuadraticOrder.Domain
import ForMathlib.RingTheory.Ideal.LocallyPrincipal
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The invertibility interface

**Thesis.** §1.2 calls these the "locally principal (invertible) ideals";
the equivalence of the two notions and the basic invertibility criteria are
used silently throughout §3.

**Human-readable companion.** `proofs/infra-invertibility.md`.

**This file defines/proves:**

* `IsLocallyPrincipal I` — principal after localization at every prime
* `isInvertibleIdeal_iff_isLocallyPrincipal` (frozen, proved) — the interface
  theorem tying the frozen fraction-free definition `IsInvertibleIdeal`
  (Defs/Counting.lean) to the thesis's "locally principal"
* `isInvertibleIdeal_of_coprime_conductor` (frozen, proved) — ideals of index
  prime to the conductor are invertible

**Proof strategy.** `isInvertibleIdeal_iff_isLocallyPrincipal` is Theorem 3 of
the companion, in the form (i) ⟺ (ii), specialized to `O_d`: the order is a
domain (`isDomain_of_isDiscriminant`) and Noetherian (a quotient of `ℤ[x]`), so
`Ideal.exists_mul_eq_span_singleton_iff_isPrincipal_map`
(`ForMathlib/RingTheory/Ideal/LocallyPrincipal.lean`) applies.  There,
invertible ⟹ locally principal localizes the equation `I·J = (x)` and uses that
such an `I` is principal in a local domain (Proposition 2 (g)); conversely, for
a nonzero `a ∈ I` the colon ideal `J = ((a) : I)` satisfies `I·J = (a)`, checked
at every maximal ideal.  No fractional ideal appears.
`isInvertibleIdeal_of_coprime_conductor` is the first proof of Theorem 6 of the
companion (WP-G, task G5): an ideal of index prime to `f` divides a nonzero
integer (`exists_mul_eq_span_natCast_of_coprime_conductor`,
`Index/InvertibleCoprime.lean` — normal form for every prime, the
invertibility criterion of `CanonicalForm/Invertible.lean`, the two-factor CRT
decomposition), hence is invertible.  No localization is used there.

**Divergence from thesis.** The thesis has neither statement.  The frozen
`isInvertibleIdeal_of_coprime_conductor` assumes `0 < f`, which the proof does
not need; the general form is
`exists_mul_eq_span_natCast_of_coprime_conductor`.

**Status.** `isInvertibleIdeal_of_coprime_conductor`: WP-G (G5) proved.
`isInvertibleIdeal_iff_isLocallyPrincipal`: WP-D (D4) proved.  Both statements,
and the definitions, are frozen by WP-0 and unchanged (the definitions are part
of `A(N)`'s statement in WP-I, so they freeze early).
-/

namespace QuadraticOrder

variable {d : ℤ}

/-- `I` is locally principal: principal after localization at every prime
ideal.  The thesis's working notion of invertibility. -/
def IsLocallyPrincipal (I : Ideal (QuadraticOrder d)) : Prop :=
  ∀ (P : Ideal (QuadraticOrder d)) [P.IsPrime],
    Submodule.IsPrincipal
      (Ideal.map (algebraMap (QuadraticOrder d) (Localization.AtPrime P)) I)

/-- The interface theorem: for a nonzero ideal of the (Noetherian, domain,
when `d` is a genuine discriminant) order `O_d`, invertibility in the
fraction-free sense of `IsInvertibleIdeal` is equivalent to being locally
principal. -/
theorem isInvertibleIdeal_iff_isLocallyPrincipal
    (hd : IsDiscriminant d) {I : Ideal (QuadraticOrder d)} (hI : I ≠ ⊥) :
    IsInvertibleIdeal I ↔ IsLocallyPrincipal I := by
  -- Theorem 3, (i) ⟺ (ii), for the Noetherian domain `O_d`: both sides unfold to
  -- the two sides of the general statement.
  haveI := isDomain_of_isDiscriminant hd
  exact Ideal.exists_mul_eq_span_singleton_iff_isPrincipal_map (IsNoetherian.noetherian I) hI

set_option linter.unusedVariables false in
-- The frozen statement assumes `hf : 0 < f`, which the proof does not need: this is
-- the specialization of `exists_mul_eq_span_natCast_of_coprime_conductor`.
/-- An ideal whose index is coprime to the conductor is invertible: away from
the conductor, `O_d` agrees with the maximal order, where every nonzero ideal
is invertible. -/
theorem isInvertibleIdeal_of_coprime_conductor
    {D : ℤ} {f : ℕ} (hD : IsFundamentalDiscriminant D)
    (hdf : d = D * (f : ℤ) ^ 2) (hf : 0 < f)
    {I : Ideal (QuadraticOrder d)} (hne : idealIndex I ≠ 0)
    (hcop : (idealIndex I).Coprime f) :
    IsInvertibleIdeal I := by
  -- Theorem 6, first proof: `I·J = (N)` with `N ≠ 0` an integer (statement `(★)`),
  -- and an ideal dividing a nonzero integer is invertible (Proposition 9 (b)).
  obtain ⟨J, n, hn, hJ⟩ := exists_mul_eq_span_natCast_of_coprime_conductor hD hdf hne hcop
  exact isInvertibleIdeal_of_mul_eq_span_natCast hn hJ

end QuadraticOrder
