import QuadraticOrder.CanonicalForm.Count
import QuadraticOrder.CanonicalForm.Invertible

/-!
# The invertible summation formula

**Thesis.** §3.3, proof of Corollary 3.1.3 (p. 22): the invertible ideals of
norm `p^m` are counted by summing, over `k`, the normal-form parameters `A`
modulo `p^{2k−m}` for which `(p^k, p^{m−k}(τ − A))` is invertible.  The thesis
does this for `p ∣ f`; the formula is proved here for **every** prime `p` and
every imaginary quadratic discriminant `d`.

**Human-readable companion.** `proofs/cor-3-1-3.md`, Step 2 (the numbers `E_s`
and formula (4)).

**This file defines/proves:**

* `card_filter_val_eq_card_filter_range` — counting classes of `ℤ/N` through
  their representatives in `{0, …, N − 1}`
* `invertibleRootCount d p s` — the number `E_s`: `1` for `s = 0`, and for
  `s ≥ 1` the number of `0 ≤ A < p^s` with `p^s ∣ g(A)` and not
  (`p ∣ 2A − d` and `p^{s+1} ∣ g(A)`)
* `invertibleRootCount_zero`, `invertibleRootCount_of_pos` — its two branches
* `card_isInvertibleIdeal_canonicalIdeal` — for fixed `k`, the roots `a` of `g`
  modulo `p^{2k−m}` whose normal-form ideal is invertible number `E_{2k−m}`
* `invertibleIdealCount_prime_pow_eq_sum_invertibleRootCount` — formula (4):
  `#{I invertible : [O_d : I] = p^m} = Σ_{k=⌈m/2⌉}^{m} E_{2k−m}`
* `invertibleIdealCount_prime_pow_eq_sum_range` — the same sum reindexed:
  `Σ_{j=0}^{⌊m/2⌋} E_{μ+2j}`, `μ = m mod 2`

**Proof strategy.** As in the companion.  The normal-form bijection
`canonicalIdealEquiv` (Lemma 3.2.4, every prime) restricts to the invertible
ideals; a subtype of the sigma type `S_m` is the sigma type of the fibrewise
subtypes, so the count is a sum over `k` (`Nat.card_sigma`).  In the fibre over
`k`: if `2k = m` there is one class and its ideal is principal; if `2k > m`
the invertibility criterion (`isInvertibleIdeal_canonicalIdeal_iff`) turns the
fibre into the set counted by `E_{2k−m}`, through the bijection `ZMod.val`
between `ℤ/p^s` and `{0, …, p^s − 1}`.

**Divergence from thesis.** None in substance.  The thesis works at a
conductor prime, where the criterion reads `v_p(g(A)) = s`; the general
condition is needed for other primes and costs nothing.  `E_s` is defined on
the representatives `0 ≤ A < p^s`, so no well-definedness on classes has to be
proved.

**Status.** WP-G (G3) proved.  New definition and general lemmas; no frozen
statement lives in this file.
-/

namespace QuadraticOrder

open Finset

variable {d : ℤ} {p k m s : ℕ}

/-! ### Counting residue classes through their representatives -/

/-- The classes `a` of `ℤ/N` whose standard representative `a.val` satisfies
`P` are as many as the integers `0 ≤ x < N` satisfying `P`: `a ↦ a.val` is a
bijection from `ℤ/N` onto `{0, …, N − 1}`. -/
theorem card_filter_val_eq_card_filter_range (N : ℕ) [NeZero N] (P : ℕ → Prop)
    [DecidablePred P] [DecidablePred fun a : ZMod N => P a.val] :
    #{a : ZMod N | P a.val} = #{x ∈ range N | P x} := by
  refine Finset.card_nbij' ZMod.val (fun x : ℕ => (x : ZMod N)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_coe, mem_filter] at ha ⊢
    exact ⟨mem_range.mpr (ZMod.val_lt a), ha.2⟩
  · intro x hx
    rw [mem_coe, mem_filter, mem_range] at hx
    rw [mem_coe, mem_filter, ZMod.val_natCast_of_lt hx.1]
    exact ⟨mem_univ _, hx.2⟩
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro x hx
    rw [mem_coe, mem_filter, mem_range] at hx
    exact ZMod.val_natCast_of_lt hx.1

/-! ### The numbers `E_s` -/

/-- The number `E_s` of `proofs/cor-3-1-3.md`, Step 2: `E_0 = 1`, and for
`s ≥ 1` the number of integers `0 ≤ A < p^s` such that `p^s ∣ g(A)` and it is
not the case that both `p ∣ 2A − d` and `p^{s+1} ∣ g(A)`.  These are the
parameters `A` modulo `p^s` of the invertible normal-form ideals
`(p^k, p^{m−k}(τ − A))` with `2k − m = s`. -/
noncomputable def invertibleRootCount (d : ℤ) (p s : ℕ) : ℕ :=
  if s = 0 then 1
  else #{x ∈ range (p ^ s) | (p : ℤ) ^ s ∣ normEval d (x : ℕ) ∧
    ¬ ((p : ℤ) ∣ 2 * (x : ℕ) - d ∧ (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ))}

/-- `E_0 = 1`. -/
@[simp]
theorem invertibleRootCount_zero (d : ℤ) (p : ℕ) : invertibleRootCount d p 0 = 1 :=
  if_pos rfl

/-- For `s ≥ 1`, `E_s` is the number of `0 ≤ A < p^s` with `p^s ∣ g(A)` and not
(`p ∣ 2A − d` and `p^{s+1} ∣ g(A)`). -/
theorem invertibleRootCount_of_pos (d : ℤ) (p : ℕ) (hs : 0 < s) :
    invertibleRootCount d p s =
      #{x ∈ range (p ^ s) | (p : ℤ) ^ s ∣ normEval d (x : ℕ) ∧
        ¬ ((p : ℤ) ∣ 2 * (x : ℕ) - d ∧ (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ))} :=
  if_neg hs.ne'

/-! ### The fibre over `k` -/

/-- **Step 2, the fibre over `k`.** Let `d` be an imaginary quadratic
discriminant, `p` a prime and `k ≤ m ≤ 2k`.  Among the roots `a` of `g` modulo
`p^{2k−m}`, those for which the normal-form ideal `(p^k, p^{m−k}(τ − ã))` is
invertible (`ã` the standard representative of `a`) number `E_{2k−m}`. -/
theorem card_isInvertibleIdeal_canonicalIdeal (hd : IsDiscriminant d) (hp : p.Prime)
    (h1 : m ≤ 2 * k) (h2 : k ≤ m) :
    Nat.card {a : {a : ZMod (p ^ (2 * k - m)) //
        ((poly d).map (Int.castRingHom (ZMod (p ^ (2 * k - m))))).eval a = 0} //
        IsInvertibleIdeal (canonicalIdeal d p k m (ZMod.cast a.1 : ℤ))} =
      invertibleRootCount d p (2 * k - m) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rcases h1.eq_or_lt with h | h
  · -- `2k = m`: one class modulo `p^0 = 1`; it is a root and its ideal is `(p^k)`
    have hs : 2 * k - m = 0 := by omega
    haveI : Subsingleton (ZMod (p ^ (2 * k - m))) := by
      rw [hs, pow_zero]
      infer_instance
    rw [show invertibleRootCount d p (2 * k - m) = 1 by rw [hs, invertibleRootCount_zero]]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,
      ⟨⟨⟨0, Subsingleton.elim _ _⟩, isInvertibleIdeal_canonicalIdeal_of_eq_two_mul hp.ne_zero h _⟩⟩⟩
  · -- `s = 2k − m ≥ 1`: the criterion, read on the representatives `a.val`
    classical
    rw [invertibleRootCount_of_pos d p (by omega)]
    -- `a` is a root and its ideal is invertible iff `a.val` is counted by `E_s`
    have key : ∀ a : ZMod (p ^ (2 * k - m)),
        (((poly d).map (Int.castRingHom (ZMod (p ^ (2 * k - m))))).eval a = 0 ∧
          IsInvertibleIdeal (canonicalIdeal d p k m (ZMod.cast a : ℤ))) ↔
        ((p : ℤ) ^ (2 * k - m) ∣ normEval d (a.val : ℤ) ∧
          ¬ ((p : ℤ) ∣ 2 * (a.val : ℤ) - d ∧
            (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d (a.val : ℤ))) := fun a => by
      rw [eval_map_poly_eq_zero_iff_dvd_normEval, Nat.cast_pow, ← ZMod.natCast_val]
      exact and_congr_right fun hroot => isInvertibleIdeal_canonicalIdeal_iff hd hp h h2 hroot
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _
        (fun a : ZMod (p ^ (2 * k - m)) =>
          IsInvertibleIdeal (canonicalIdeal d p k m (ZMod.cast a : ℤ)))),
      Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    -- `a ↦ a.val` is a bijection from `ℤ/p^s` onto `{0, …, p^s − 1}`
    exact card_filter_val_eq_card_filter_range (p ^ (2 * k - m)) fun x : ℕ =>
      (p : ℤ) ^ (2 * k - m) ∣ normEval d (x : ℤ) ∧
        ¬ ((p : ℤ) ∣ 2 * (x : ℤ) - d ∧ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d (x : ℤ))

/-! ### Formula (4) -/

/-- A subtype of a sigma type is the sigma type of the fibrewise subtypes. -/
private def subtypeSigmaEquivSigmaSubtype {ι : Type*} {β : ι → Type*}
    (P : (Σ i, β i) → Prop) : {x : Σ i, β i // P x} ≃ Σ i, {b : β i // P ⟨i, b⟩} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The invertible summation formula** (`proofs/cor-3-1-3.md`, (4)), for
every prime `p` and every imaginary quadratic discriminant `d`: the number of
invertible ideals of `O_d` of index `p^m` is `Σ_{k=⌈m/2⌉}^{m} E_{2k−m}`. -/
theorem invertibleIdealCount_prime_pow_eq_sum_invertibleRootCount (hd : IsDiscriminant d)
    (hp : p.Prime) (m : ℕ) :
    invertibleIdealCount d (p ^ m) =
      ∑ k ∈ Finset.Icc ((m + 1) / 2) m, invertibleRootCount d p (2 * k - m) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  calc invertibleIdealCount d (p ^ m)
      -- the invertible ideals of index `p^m`, as a subtype of the ideals of index `p^m`;
      = Nat.card {I : {I : Ideal (QuadraticOrder d) // idealIndex I = p ^ m} //
          IsInvertibleIdeal I.1} :=
        (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm
    -- transported to the parameter set `S_m` by the normal-form bijection `Φ`;
    _ = Nat.card {x : CanonicalParam d p m //
          IsInvertibleIdeal (canonicalIdeal d p x.1 m (ZMod.cast x.2.1 : ℤ))} :=
        (Nat.card_congr ((canonicalIdealEquiv d hp m).subtypeEquiv fun _ => Iff.rfl)).symm
    -- `S_m` is a disjoint union over `k`, and so is the subset of invertible parameters;
    _ = Nat.card (Σ k : Finset.Icc ((m + 1) / 2) m,
          {a : {a : ZMod (p ^ (2 * (k : ℕ) - m)) //
            ((poly d).map (Int.castRingHom (ZMod (p ^ (2 * (k : ℕ) - m))))).eval a = 0} //
            IsInvertibleIdeal (canonicalIdeal d p k m (ZMod.cast a.1 : ℤ))}) :=
        Nat.card_congr (subtypeSigmaEquivSigmaSubtype _)
    -- the fibre over `k` has `E_{2k−m}` elements;
    _ = ∑ k : Finset.Icc ((m + 1) / 2) m, invertibleRootCount d p (2 * (k : ℕ) - m) := by
        rw [Nat.card_sigma]
        exact Finset.sum_congr rfl fun k _ =>
          card_isInvertibleIdeal_canonicalIdeal hd hp
            (by have := (Finset.mem_Icc.mp k.2).1; omega) (Finset.mem_Icc.mp k.2).2
    -- a sum over the subtype `k ∈ [⌈m/2⌉, m]` is the sum over that interval.
    _ = ∑ k ∈ Finset.Icc ((m + 1) / 2) m, invertibleRootCount d p (2 * k - m) :=
        Finset.sum_coe_sort _ fun k => invertibleRootCount d p (2 * k - m)

/-- **The invertible summation formula, reindexed** (`proofs/cor-3-1-3.md`,
(4)): with `μ = m mod 2`, the number of invertible ideals of `O_d` of index
`p^m` is `Σ_{j=0}^{⌊m/2⌋} E_{μ+2j}` (substitute `k = ⌈m/2⌉ + j`). -/
theorem invertibleIdealCount_prime_pow_eq_sum_range (hd : IsDiscriminant d) (hp : p.Prime)
    (m : ℕ) :
    invertibleIdealCount d (p ^ m) =
      ∑ j ∈ Finset.range (m / 2 + 1), invertibleRootCount d p (m % 2 + 2 * j) := by
  rw [invertibleIdealCount_prime_pow_eq_sum_invertibleRootCount hd hp m,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  -- `k = ⌈m/2⌉ + j` with `0 ≤ j ≤ ⌊m/2⌋`, and `2k − m = μ + 2j`
  have hlen : m + 1 - (m + 1) / 2 = m / 2 + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  omega

end QuadraticOrder
