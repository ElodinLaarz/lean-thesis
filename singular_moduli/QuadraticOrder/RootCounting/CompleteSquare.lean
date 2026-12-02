import QuadraticOrder.Defs.Counting
import QuadraticOrder.RootCounting.Defs

/-!
# Completing the square: roots of `g` as square roots

**Thesis.** §3.3, first step of the proof of Theorem 3.1.2 (p. 18): the roots of
the defining polynomial `g(x) = x² − d·x + (d² − d)/4` modulo `N` are counted
by the square roots of `d` (for odd `N`), resp. of `d/4` (when `4 ∣ d`).

**Human-readable companion.** `proofs/thm-3-1-2.md`, Step 2 (Lemma D).

**This file states/proves:**

* `rootCountMod_eq_card_filter` — `rootCountMod d N` as the cardinality of the
  explicit root set `{A ∈ ℤ/N : A² − d·A + (d² − d)/4 = 0}`
* `rootCountMod_one` — modulo `1` there is exactly one root
* `rootCountMod_eq_cardSqrts_of_odd` — Lemma D (i): for `d ≡ 0, 1 (mod 4)` and
  odd `N`, `rootCountMod d N = cardSqrts N d`
* `rootCountMod_eq_cardSqrts_of_four_dvd` — Lemma D (ii): for `4 ∣ d` and every
  `N`, `rootCountMod d N = cardSqrts N (d/4)`
* `rootCountMod_prime_pow_eq_cardSqrts`, `rootCountMod_two_pow_eq_cardSqrts` —
  the two prime-power specializations consumed by the root-count table

**Proof strategy.** As in the companion.  The identity (2.1),
`4·g(x) = (2x − d)² − d`, holds because `4 ∣ d² − d`.  For odd `N` the map
`A ↦ 2A − d` is a bijection of `ℤ/N` (`2` is a unit) and `4` is a unit, so it
carries the roots of `g` onto the square roots of `d`.  For `d = 4e` the
identity (2.2), `g(x) = (x − 2e)² − e`, holds in `ℤ[x]`, and the translation
`A ↦ A − 2e` carries the roots of `g` onto the square roots of `e`.  Both
bijections are `Equiv`s of `ZMod N` and the counts are compared with
`Finset.card_equiv`.

**Divergence from thesis.** The thesis substitutes `x ↦ x + d/2` and obtains
`x² ≡ d/4`, reading `d/4` as `d·4⁻¹` for odd `p`.  Here the odd case uses
`A ↦ 2A − d` and the square class `d` itself, which differs from `d·4⁻¹` by the
unit square `4` and avoids inverses.  Nothing in this file uses the standing
hypotheses of §3.2 (`d = D·f²`, `p ∣ f`).

**Status.** WP-F (F1) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

open Finset

variable {d : ℤ}

/-- The number of roots of `g(x) = x² − d·x + (d² − d)/4` modulo `N` is the
cardinality of the explicit finite set of residues `A` with
`A² − d·A + (d² − d)/4 = 0` in `ℤ/N`. -/
theorem rootCountMod_eq_card_filter (d : ℤ) (N : ℕ) [NeZero N] :
    rootCountMod d N =
      #{A : ZMod N | A ^ 2 - (d : ZMod N) * A + (((d ^ 2 - d) / 4 : ℤ) : ZMod N) = 0} := by
  classical
  -- Evaluating the reduction of `g` at `A` gives the displayed quadratic expression.
  have heval : ∀ A : ZMod N, ((poly d).map (Int.castRingHom (ZMod N))).eval A =
      A ^ 2 - (d : ZMod N) * A + (((d ^ 2 - d) / 4 : ℤ) : ZMod N) := fun A => by
    simp [poly]
  unfold rootCountMod
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun A _ => by rw [heval])

/-- Modulo `1` the defining polynomial has exactly one root: `ℤ/1` is the zero
ring.  This is the convention `R(0) = 1` of the companion (Step 1). -/
theorem rootCountMod_one (d : ℤ) : rootCountMod d 1 = 1 := by
  unfold rootCountMod
  haveI : Nonempty {A : ZMod 1 // ((poly d).map (Int.castRingHom (ZMod 1))).eval A = 0} :=
    ⟨⟨0, Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

/-- **Completing the square, odd modulus** (Lemma D (i) of the companion).  For
`d ≡ 0, 1 (mod 4)` and odd `N`, the roots of `g` modulo `N` are in bijection
with the square roots of `d` modulo `N`, via `A ↦ 2A − d`. -/
theorem rootCountMod_eq_cardSqrts_of_odd (hd : d % 4 = 0 ∨ d % 4 = 1) {N : ℕ} [NeZero N]
    (hN : Odd N) : rootCountMod d N = cardSqrts N (d : ZMod N) := by
  rw [rootCountMod_eq_card_filter, cardSqrts]
  -- `2` is a unit modulo the odd number `N`, hence so is `4`.
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hN)
  have hu : (u : ZMod N) = 2 := by simp [u]
  have h4 : IsUnit (4 : ZMod N) := by
    have h : (4 : ZMod N) = ((u * u : (ZMod N)ˣ) : ZMod N) := by
      rw [Units.val_mul, hu]
      norm_num
    rw [h]
    exact Units.isUnit _
  -- Companion (2.1): `4·(d² − d)/4 = d² − d`, so `4·g(A) = (2A − d)² − d`.
  have hq : (4 : ZMod N) * (((d ^ 2 - d) / 4 : ℤ) : ZMod N) = (d : ZMod N) ^ 2 - d := by
    have h := congrArg (Int.cast : ℤ → ZMod N) (Int.mul_ediv_cancel' (dvd_four_of_valid_disc hd))
    push_cast at h
    exact h
  have key : ∀ A : ZMod N, (2 * A - (d : ZMod N)) ^ 2 - d =
      4 * (A ^ 2 - d * A + (((d ^ 2 - d) / 4 : ℤ) : ZMod N)) := fun A => by
    linear_combination (-1 : ZMod N) * hq
  -- The bijection `A ↦ 2A − d` of `ℤ/N` matches the two solution sets.
  refine Finset.card_equiv ((Units.mulLeft u).trans (Equiv.subRight (d : ZMod N))) fun A => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Units.mulLeft_apply,
    Equiv.subRight_apply, hu]
  constructor
  · -- `g(A) = 0 ⟹ (2A − d)² = d`
    intro h
    rw [← sub_eq_zero, key, h, mul_zero]
  · -- `(2A − d)² = d ⟹ 4·g(A) = 0 ⟹ g(A) = 0`, as `4` is a unit
    intro h
    rw [← sub_eq_zero, key] at h
    exact h4.mul_right_eq_zero.mp h

/-- **Completing the square, `4 ∣ d`** (Lemma D (ii) of the companion).  If
`4 ∣ d`, then for every modulus `N` the roots of `g` modulo `N` are in bijection
with the square roots of `d/4` modulo `N`, via `A ↦ A − d/2`. -/
theorem rootCountMod_eq_cardSqrts_of_four_dvd (hd : (4 : ℤ) ∣ d) (N : ℕ) [NeZero N] :
    rootCountMod d N = cardSqrts N ((d / 4 : ℤ) : ZMod N) := by
  rw [rootCountMod_eq_card_filter, cardSqrts]
  -- Companion (2.2): with `d = 4e`, `(d² − d)/4 = 4e² − e` and `g(x) = (x − 2e)² − e`.
  obtain ⟨e, rfl⟩ := hd
  have he : 4 * e / 4 = e := Int.mul_ediv_cancel_left e (by norm_num)
  have hq : ((4 * e) ^ 2 - 4 * e) / 4 = 4 * e ^ 2 - e := by
    rw [show (4 * e) ^ 2 - 4 * e = 4 * (4 * e ^ 2 - e) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [he, hq]
  -- The translation `A ↦ A − 2e` of `ℤ/N` matches the two solution sets.
  refine Finset.card_equiv (Equiv.subRight ((2 * e : ℤ) : ZMod N)) fun A => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.subRight_apply]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- Completing the square modulo a power of an odd prime `p`: for
`d ≡ 0, 1 (mod 4)`, the number of roots of `g` modulo `p^i` is the number of
square roots of `d` modulo `p^i`. -/
theorem rootCountMod_prime_pow_eq_cardSqrts (hd : d % 4 = 0 ∨ d % 4 = 1) (p : ℕ)
    [hp : Fact p.Prime] (hp2 : p ≠ 2) (i : ℕ) :
    rootCountMod d (p ^ i) = cardSqrts (p ^ i) (d : ZMod (p ^ i)) :=
  rootCountMod_eq_cardSqrts_of_odd hd (hp.out.odd_of_ne_two hp2).pow

/-- Completing the square modulo a power of `2`: for `4 ∣ d`, the number of
roots of `g` modulo `2^i` is the number of square roots of `d/4` modulo `2^i`. -/
theorem rootCountMod_two_pow_eq_cardSqrts (hd : (4 : ℤ) ∣ d) (i : ℕ) :
    rootCountMod d (2 ^ i) = cardSqrts (2 ^ i) ((d / 4 : ℤ) : ZMod (2 ^ i)) :=
  rootCountMod_eq_cardSqrts_of_four_dvd hd (2 ^ i)

end QuadraticOrder
