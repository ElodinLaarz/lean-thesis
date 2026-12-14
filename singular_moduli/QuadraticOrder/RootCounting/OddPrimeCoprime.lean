import QuadraticOrder.RootCounting.Defs

/-!
# Square-root counting for units at odd prime powers

**Thesis.** Corrected/completed Lemma 3.2.6(i), the odd-prime unit case.

**Human-readable companion.** `proofs/lem-3-2-6.md`, Step 2(a)--(b).

**This file states/proves:**

* `cardSqrts_prime` -- the Legendre-symbol root count modulo an odd prime;
* `cardSqrts_prime_pow_coprime` -- unique Hensel lifting through odd prime powers.

**Proof strategy.** The base count is Mathlib's Legendre-symbol theorem. For the
prime-power result, an integer Hensel induction (`exists_sq_mod_prime_pow`) lifts
a root modulo `p` to a root `a` modulo `p^(k+1)` whenever `(c/p) = 1`; since
`p ∤ 2a`, `x² ≡ a² (mod p^(k+1))` forces `x ≡ ±a` (`card = 2`).

**Divergence from thesis.** The quadratic-residue condition is normalized modulo `p`;
the proof shows this is equivalent to solvability modulo every positive power of `p`.

**Status.** WP-B proved; public statements unchanged from WP-0.
-/

namespace QuadraticOrder

open Finset

section PrimeBase

variable (p : ℕ) [hp : Fact p.Prime]

/-- For an odd prime `p`, the number of solutions to `x² = c` in `ZMod p`
equals `legendreSym p c + 1`. -/
theorem cardSqrts_prime (hp2 : p ≠ 2) (c : ℤ) :
    (cardSqrts p ((c : ℤ) : ZMod p) : ℤ) = legendreSym p c + 1 := by
  rw [cardSqrts, show univ.filter (fun x : ZMod p => x ^ 2 = (c : ZMod p)) =
    {x : ZMod p | x ^ 2 = (c : ZMod p)}.toFinset from by ext x; simp [Finset.mem_filter]]
  exact legendreSym.card_sqrts p hp2 c

end PrimeBase

section OddPrimePower

private lemma intCast_zmod_pow_eq_zero_iff (p m : ℕ) (a : ℤ) :
    (a : ZMod (p ^ m)) = 0 ↔ (p : ℤ) ^ m ∣ a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

variable (p : ℕ) [hp : Fact p.Prime]

private lemma not_dvd_two_mul_of_sq_sub (hp2 : p ≠ 2) {k : ℕ} {a c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) (ha : (p : ℤ) ^ (k + 1) ∣ a ^ 2 - c) :
    ¬ (p : ℤ) ∣ 2 * a := by
  intro hdvd
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases hpp.dvd_mul.mp hdvd with hp_dvd_2 | hp_dvd_a
  · exact hp2 (le_antisymm (by exact_mod_cast Int.le_of_dvd (by decide) hp_dvd_2) hp.out.two_le)
  · have h1 : (p : ℤ) ∣ a ^ 2 - c := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ha
    have hsq : (p : ℤ) ∣ a ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hp_dvd_a _
    exact hc (by convert dvd_sub hsq h1 using 1; ring)

private lemma exists_sq_mod_prime_pow (hp2 : p ≠ 2) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (h1 : IsSquare (c : ZMod p)) : ∀ k : ℕ, ∃ a : ℤ, (p : ℤ) ^ (k + 1) ∣ a ^ 2 - c
  | 0 => by
    rcases h1 with ⟨x, hx⟩
    refine ⟨x.val, ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hx, sub_self]
  | k + 1 => by
    obtain ⟨a, m, ha⟩ := exists_sq_mod_prime_pow hp2 hc h1 k
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hcop : IsCoprime (p : ℤ) (2 * a) :=
      hpp.coprime_iff_not_dvd.mpr (not_dvd_two_mul_of_sq_sub p hp2 hc ⟨m, ha⟩)
    obtain ⟨v, u, huv⟩ := hcop
    refine ⟨a - u * m * (p : ℤ) ^ (k + 1), m * v + u ^ 2 * m ^ 2 * (p : ℤ) ^ k, ?_⟩
    have hp1 : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * p := pow_succ _ k
    rw [pow_succ]
    linear_combination ha - m * (p : ℤ) ^ (k + 1) * huv + u ^ 2 * m ^ 2 * (p : ℤ) ^ (k + 1) * hp1

/-- For odd prime `p` and `p ∤ c`, each of the 0 or 2 roots mod `p` lifts
uniquely through all `ZMod (p^n)` by Hensel's lemma. -/
theorem cardSqrts_prime_pow_coprime (hp2 : p ≠ 2) (n : ℕ) (hn : 0 < n)
    (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    cardSqrts (p ^ n) ((c : ℤ) : ZMod (p ^ n)) =
      if legendreSym p c = 1 then 2 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc0 : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  split_ifs with hleg
  · obtain ⟨a, ha⟩ := exists_sq_mod_prime_pow p hp2 hc ((legendreSym.eq_one_iff p hc0).mp hleg) k
    let y : ZMod (p ^ (k + 1)) := a
    have hset : univ.filter (fun x : ZMod (p ^ (k + 1)) => x ^ 2 = c) = {y, -y} := by
      ext x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      have hsq (s : ℤ) : ((s : ZMod (p ^ (k + 1))) ^ 2 = c) ↔ (p : ℤ) ^ (k + 1) ∣ s ^ 2 - c := by
        rw [← sub_eq_zero, ← intCast_zmod_pow_eq_zero_iff]; push_cast; rfl
      have hiff (s : ℤ) : ((b : ZMod (p ^ (k + 1))) = s) ↔ (p : ℤ) ^ (k + 1) ∣ b - s := by
        rw [← sub_eq_zero, ← intCast_zmod_pow_eq_zero_iff]; push_cast; rfl
      simp only [y, ← Int.cast_neg, hsq, hiff]
      constructor
      · intro hb
        have hdiff : (p : ℤ) ^ (k + 1) ∣ (b - a) * (b + a) := by
          convert dvd_sub hb ha using 1; ring
        have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
        by_cases h1 : (p : ℤ) ∣ b - a
        · have hnot : ¬ (p : ℤ) ∣ b + a := fun h2 =>
            not_dvd_two_mul_of_sq_sub p hp2 hc ha (by convert dvd_sub h2 h1 using 1; ring)
          exact Or.inl ((hpp.coprime_iff_not_dvd.mpr hnot).pow_left.dvd_of_dvd_mul_right hdiff)
        · rw [sub_neg_eq_add]
          exact Or.inr ((hpp.coprime_iff_not_dvd.mpr h1).pow_left.dvd_of_dvd_mul_left hdiff)
      · rintro (h | h)
        · convert dvd_add (dvd_mul_of_dvd_left h (b + a)) ha using 1; ring
        · rw [sub_neg_eq_add] at h
          convert dvd_add (dvd_mul_of_dvd_right h (b - a)) ha using 1; ring
    have hne : y ≠ -y := fun hy => by
      apply not_dvd_two_mul_of_sq_sub p hp2 hc ha
      refine dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ?_
      rw [← intCast_zmod_pow_eq_zero_iff]
      push_cast
      change 2 * y = 0
      linear_combination hy
    rw [cardSqrts, hset, card_pair hne]
  · rw [cardSqrts, card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    apply hleg
    rw [legendreSym.eq_one_iff p hc0]
    have hcast : (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) x) ^ 2 = c := by
      rw [← map_pow, hx, map_intCast]
    exact ⟨_, by rw [← sq, hcast]⟩

end OddPrimePower

end QuadraticOrder
