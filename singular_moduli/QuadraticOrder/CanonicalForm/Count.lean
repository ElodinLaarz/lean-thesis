import QuadraticOrder.CanonicalForm.Existence
import QuadraticOrder.CanonicalForm.Uniqueness
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The normal-form bijection and the summation formula (Lemma 3.2.4, completed)

**Thesis.** §3.2, Lemma 3.2.4, read as a counting statement (thesis §3.3,
p. 18, `r(p^m) = Σ_k r_k(p^m)`): the ideals of norm `p^m` are parametrized by
pairs `(k, [A])` with `⌈m/2⌉ ≤ k ≤ m` and `[A]` a root of `g` modulo
`p^{2k−m}`.  The thesis assumes `p ∣ f`; here the bijection and the count are
proved for **every** prime `p` and every `d` (route R1 of `WORKPLAN.md`).

**Human-readable companion.** `proofs/lem-3-2-4.md`, "The bijection and the
counting formula".

**This file states/proves:**

* `eval_map_poly_intCast_eq_zero_iff` — the class of an integer `A` is a root
  of `g` modulo `N` iff `N ∣ g(A)`
* `canonicalAdmissible_iff_eval_eq_zero` — admissibility of `(k, A)` says that
  the class of `A` is a root of `g` modulo `p^{2k−m}`
* `CanonicalParam d p m` — the parameter set `S_m` of the companion
* `canonicalParamIdeal` — the map `Φ : S_m → {I : [O_d : I] = p^m}`,
  `(k, a) ↦ (p^k, p^{m−k}(τ − ã))`, `ã` the standard representative of `a`
* `canonicalParamIdeal_bijective`, `canonicalIdealEquiv` — `Φ` is a bijection
  for `p` prime
* `idealCount_prime_pow_eq_sum_rootCount_of_prime` — the **summation formula**
  `#{I : [O_d : I] = p^m} = Σ_{k=⌈m/2⌉}^{m} #{roots of g mod p^{2k−m}}`; the
  frozen `idealCount_prime_pow_eq_sum_rootCount` is its specialization

**Proof strategy.** As in the companion.  `Φ` lands in the ideals of index
`p^m` by Lemma B (`idealIndex_canonicalIdeal_eq_pow`); it is injective by
uniqueness (⇒) (`canonicalIdeal_eq_iff_of_prime`) and surjective by existence
(`exists_canonicalIdeal_eq_of_prime`) together with uniqueness (⇐)
(`canonicalIdeal_eq_of_modEq`), which replaces the integer `A` produced by
existence by the standard representative of its class.  The count is then
`Nat.card_sigma` followed by `Finset.sum_coe_sort`.

**Divergence from thesis.** None in substance.  Lean bookkeeping: the lower
bound `⌈m/2⌉` is written `(m + 1) / 2`; a class `a : ZMod N` is lifted to `ℤ`
by `ZMod.cast`, so "well defined on classes" is automatic; for `2k = m` the
modulus is `p^0 = 1` and `ZMod 1` has a single element, which is a root.

**Status.** WP-C (C6) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d : ℤ} {p k m : ℕ} {A : ℤ}

/-! ### Roots of `g` modulo `N` and divisibility of `g(A)` -/

/-- The class of an integer `A` in `ℤ/N` is a root of the defining polynomial
`g(x) = x² − d·x + (d² − d)/4` reduced modulo `N` exactly when `N` divides the
integer `g(A)`. -/
theorem eval_map_poly_intCast_eq_zero_iff (d : ℤ) (N : ℕ) (A : ℤ) :
    ((poly d).map (Int.castRingHom (ZMod N))).eval (A : ZMod N) = 0 ↔
      (N : ℤ) ∣ A ^ 2 - d * A + (d ^ 2 - d) / 4 := by
  have heval : ((poly d).map (Int.castRingHom (ZMod N))).eval (A : ZMod N) =
      ((A ^ 2 - d * A + (d ^ 2 - d) / 4 : ℤ) : ZMod N) := by
    simp [poly]
  rw [heval, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Admissibility of `(k, A)` at index `p^m` says exactly that the class of `A`
is a root of `g` modulo `p^{2k−m}`. -/
theorem canonicalAdmissible_iff_eval_eq_zero :
    CanonicalAdmissible d p k m A ↔
      ((poly d).map (Int.castRingHom (ZMod (p ^ (2 * k - m))))).eval
        (A : ZMod (p ^ (2 * k - m))) = 0 := by
  rw [eval_map_poly_intCast_eq_zero_iff, Nat.cast_pow, CanonicalAdmissible]

/-- The standard representative `ã` of a root `a` of `g` modulo `p^{2k−m}` is an
admissible parameter: its class is `a`. -/
private lemma canonicalAdmissible_zmodCast {a : ZMod (p ^ (2 * k - m))}
    (ha : ((poly d).map (Int.castRingHom (ZMod (p ^ (2 * k - m))))).eval a = 0) :
    CanonicalAdmissible d p k m (ZMod.cast a : ℤ) :=
  canonicalAdmissible_iff_eval_eq_zero.mpr (by rw [ZMod.intCast_zmod_cast]; exact ha)

/-! ### The parameter set and the map `Φ` -/

/-- The parameter set `S_m` of Lemma 3.2.4: pairs `(k, a)` with
`⌈m/2⌉ ≤ k ≤ m` and `a ∈ ℤ/p^{2k−m}` a root of the defining polynomial `g`
modulo `p^{2k−m}`. -/
abbrev CanonicalParam (d : ℤ) (p m : ℕ) : Type :=
  Σ k : Finset.Icc ((m + 1) / 2) m,
    {a : ZMod (p ^ (2 * (k : ℕ) - m)) //
      ((poly d).map (Int.castRingHom (ZMod (p ^ (2 * (k : ℕ) - m))))).eval a = 0}

/-- The map `Φ` of Lemma 3.2.4: the parameter `(k, a)` is sent to the canonical
ideal `(p^k, p^{m−k}(τ − ã))`, where `ã` is the standard representative of the
class `a`; this ideal has index `p^m` by Lemma B. -/
noncomputable def canonicalParamIdeal (d : ℤ) (p m : ℕ) (x : CanonicalParam d p m) :
    {I : Ideal (QuadraticOrder d) // idealIndex I = p ^ m} :=
  ⟨canonicalIdeal d p x.1 m (ZMod.cast x.2.1 : ℤ),
    idealIndex_canonicalIdeal_eq_pow (by have := (Finset.mem_Icc.mp x.1.2).1; omega)
      (Finset.mem_Icc.mp x.1.2).2
      -- `ã` is admissible because its class `a` is a root of `g`.
      (canonicalAdmissible_zmodCast x.2.2)⟩

/-- The ideal attached to the parameter `(k, a)` is `(p^k, p^{m−k}(τ − ã))`. -/
@[simp]
theorem coe_canonicalParamIdeal (x : CanonicalParam d p m) :
    (canonicalParamIdeal d p m x : Ideal (QuadraticOrder d)) =
      canonicalIdeal d p x.1 m (ZMod.cast x.2.1 : ℤ) :=
  rfl

/-- `Φ` is injective: this is uniqueness (⇒), Lemma 3.2.4 (v). -/
private lemma canonicalParamIdeal_injective (hp : p.Prime) :
    Function.Injective (canonicalParamIdeal d p m) := by
  rintro ⟨⟨k, hk⟩, ⟨a, ha⟩⟩ ⟨⟨k', hk'⟩, ⟨a', ha'⟩⟩ h
  have hI : canonicalIdeal d p k m (ZMod.cast a : ℤ) =
      canonicalIdeal d p k' m (ZMod.cast a' : ℤ) := congrArg Subtype.val h
  rw [Finset.mem_Icc] at hk hk'
  -- Both standard representatives are admissible, so (v)(⇒) applies:
  -- `k = k'` and `ã ≡ ã' (mod p^{2k−m})`.
  obtain ⟨rfl, hmod⟩ := (canonicalIdeal_eq_iff_of_prime hp (by omega) hk.2 (by omega) hk'.2
    (canonicalAdmissible_zmodCast ha) (canonicalAdmissible_zmodCast ha')).mp hI
  -- Congruent representatives are equal classes.
  obtain rfl : a = a' := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast,
      ZMod.intCast_zmod_cast] at hmod
    exact hmod
  rfl

/-- `Φ` is surjective: existence, Lemma 3.2.4 (iv), gives `I = (p^k,
p^{m−k}(τ − A))` for an integer `A`; by uniqueness (⇐) the integer `A` may be
replaced by the standard representative of its class. -/
private lemma canonicalParamIdeal_surjective (hp : p.Prime) :
    Function.Surjective (canonicalParamIdeal d p m) := by
  rintro ⟨I, hI⟩
  obtain ⟨k, A, h1, h2, hA, rfl⟩ := exists_canonicalIdeal_eq_of_prime hp I hI
  have hk : k ∈ Finset.Icc ((m + 1) / 2) m := Finset.mem_Icc.mpr ⟨by omega, h2⟩
  refine ⟨⟨⟨k, hk⟩, ⟨(A : ZMod (p ^ (2 * k - m))),
    canonicalAdmissible_iff_eval_eq_zero.mp hA⟩⟩, Subtype.ext ?_⟩
  -- `A ≡ ã (mod p^{2k−m})` for `ã` the standard representative of `[A]`.
  have hmod : A ≡ (ZMod.cast (A : ZMod (p ^ (2 * k - m))) : ℤ)
      [ZMOD (p : ℤ) ^ (2 * k - m)] := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast]
  exact (canonicalIdeal_eq_of_modEq h1 h2 hA hmod).symm

/-- **The normal-form bijection** (Lemma 3.2.4), for every prime `p` and every
`d`: the map `(k, a) ↦ (p^k, p^{m−k}(τ − ã))` from the parameter set `S_m` to
the set of ideals of index `p^m` is bijective. -/
theorem canonicalParamIdeal_bijective (hp : p.Prime) :
    Function.Bijective (canonicalParamIdeal d p m) :=
  ⟨canonicalParamIdeal_injective hp, canonicalParamIdeal_surjective hp⟩

/-- The normal-form bijection of Lemma 3.2.4 as an equivalence between the
parameter set `S_m` and the ideals of `O_d` of index `p^m`, `p` prime. -/
noncomputable def canonicalIdealEquiv (d : ℤ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    CanonicalParam d p m ≃ {I : Ideal (QuadraticOrder d) // idealIndex I = p ^ m} :=
  Equiv.ofBijective (canonicalParamIdeal d p m) (canonicalParamIdeal_bijective hp)

/-- The normal-form equivalence sends `(k, a)` to `(p^k, p^{m−k}(τ − ã))`. -/
@[simp]
theorem coe_canonicalIdealEquiv_apply (hp : p.Prime) (x : CanonicalParam d p m) :
    (canonicalIdealEquiv d hp m x : Ideal (QuadraticOrder d)) =
      canonicalIdeal d p x.1 m (ZMod.cast x.2.1 : ℤ) :=
  rfl

/-! ### The summation formula -/

/-- **The summation formula** (Lemma 3.2.4 as a counting statement), for every
prime `p` and every `d`: the number of ideals of `O_d` of index `p^m` equals
the number of roots of `g` modulo `p^{2k−m}`, summed over `⌈m/2⌉ ≤ k ≤ m`.
The frozen `idealCount_prime_pow_eq_sum_rootCount` is the specialization to a
prime dividing the conductor. -/
theorem idealCount_prime_pow_eq_sum_rootCount_of_prime (d : ℤ) {p : ℕ} (hp : p.Prime)
    (m : ℕ) :
    idealCount d (p ^ m) =
      ∑ k ∈ Finset.Icc ((m + 1) / 2) m, rootCountMod d (p ^ (2 * k - m)) := by
  -- Each root set lives in the finite ring `ℤ/p^{2k−m}` (`p ≠ 0`).
  haveI : NeZero p := ⟨hp.ne_zero⟩
  calc idealCount d (p ^ m)
      -- `#T_m = #S_m` through the bijection `Φ`;
      = Nat.card (CanonicalParam d p m) := (Nat.card_congr (canonicalIdealEquiv d hp m)).symm
    -- `S_m` is a disjoint union over `k` of the root sets;
    _ = ∑ k : Finset.Icc ((m + 1) / 2) m, rootCountMod d (p ^ (2 * (k : ℕ) - m)) :=
      Nat.card_sigma
    -- a sum over the subtype `k ∈ [⌈m/2⌉, m]` is the sum over that interval.
    _ = ∑ k ∈ Finset.Icc ((m + 1) / 2) m, rootCountMod d (p ^ (2 * k - m)) :=
      Finset.sum_coe_sort _ fun k => rootCountMod d (p ^ (2 * k - m))

end QuadraticOrder
