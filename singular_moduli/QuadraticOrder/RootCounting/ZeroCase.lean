import QuadraticOrder.RootCounting.OddPrimeEvenVal

/-!
# Square-root counting for zero

**Thesis.** Completed Lemma 3.2.6(iii), promoted from the inline zero case in
the proof of Theorem 3.1.2.

**Human-readable companion.** `proofs/lem-3-2-6.md`, Step 5.

**This file states/proves:**

* `cardSqrts_zero` -- modulo `p^n`, zero has `p^(n/2)` square roots.

**Proof strategy.** A residue squares to zero modulo `p^n` exactly when it is
divisible by `p^ceil(n/2)`. Those residues are parameterized injectively by
`Fin (p^(n/2))` via `i ↦ i * p^ceil(n/2)`.

**Status.** WP-B proved; public statement unchanged from WP-0.
-/

namespace QuadraticOrder

open Finset

section OddPrimePower

private lemma intCast_zmod_pow_eq_zero_iff (p m : ℕ) (a : ℤ) :
    (a : ZMod (p ^ m)) = 0 ↔ (p : ℤ) ^ m ∣ a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

variable (p : ℕ) [hp : Fact p.Prime]

/-- When `c ≡ 0 (mod p^n)`, every multiple of `p^⌈n/2⌉` is a solution,
giving `p^⌊n/2⌋` solutions total. -/
theorem cardSqrts_zero (n : ℕ) (_hn : 0 < n) :
    cardSqrts (p ^ n) (0 : ZMod (p ^ n)) = p ^ (n / 2) := by
  classical
  set k := (n + 1) / 2
  have hnk : n / 2 + k = n := by omega
  let f : Fin (p ^ (n / 2)) → ZMod (p ^ n) := fun i => ((i.val * p ^ k : ℕ) : ZMod (p ^ n))
  have hlt : ∀ i : Fin (p ^ (n / 2)), i.val * p ^ k < p ^ n := fun i => by
    calc i.val * p ^ k < p ^ (n / 2) * p ^ k :=
          Nat.mul_lt_mul_of_pos_right i.isLt (pow_pos hp.out.pos k)
      _ = p ^ n := by rw [← pow_add, hnk]
  have hf_inj : Function.Injective f := fun a b h => Fin.ext <| by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hv
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) hv
  have h_eq : univ.filter (fun x : ZMod (p ^ n) => x ^ 2 = 0) = univ.image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      have ha2 : (p : ℤ) ^ n ∣ a ^ 2 := by
        rw [← intCast_zmod_pow_eq_zero_iff]; push_cast; rw [ha, hx]
      have hpk_x : p ^ k ∣ x.val := by
        have h1 : (p : ℤ) ^ ((n + 1) / 2) ∣ (x.val : ℤ) := by
          have hax : (p : ℤ) ^ n ∣ a - x.val := by
            rw [← intCast_zmod_pow_eq_zero_iff]
            push_cast; rw [ha, ZMod.natCast_zmod_val, sub_self]
          convert dvd_sub (prime_pow_dvd_sq_ceil p hpp n ha2)
            (dvd_trans (pow_dvd_pow _ (by omega)) hax) using 1; ring
        rwa [← Int.natCast_pow, Int.natCast_dvd] at h1
      obtain ⟨i, hi⟩ := hpk_x
      have hi_lt : i < p ^ (n / 2) := by
        have : p ^ k * i < p ^ k * p ^ (n / 2) := by
          rw [← hi, ← pow_add, show k + n / 2 = n by omega]; exact x.val_lt
        exact Nat.lt_of_mul_lt_mul_left this
      exact ⟨⟨i, hi_lt⟩, by dsimp [f]; rw [mul_comm i, ← hi, ZMod.natCast_zmod_val]⟩
    · rintro ⟨i, rfl⟩
      have hp0 : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      have hpow : (p : ZMod (p ^ n)) ^ (k * 2) = 0 := by
        rw [show k * 2 = n + (k * 2 - n) by omega, pow_add, hp0, zero_mul]
      simp [f, mul_pow, ← pow_mul, hpow]
  rw [cardSqrts, h_eq, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]

end OddPrimePower

end QuadraticOrder
