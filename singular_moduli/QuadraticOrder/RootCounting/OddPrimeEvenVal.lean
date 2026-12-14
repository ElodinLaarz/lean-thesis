import QuadraticOrder.RootCounting.OddPrimeCoprime

/-!
# Square-root counting with nonzero valuation

**Thesis.** Corrected/completed Lemma 3.2.6(i)--(ii).

**Human-readable companion.** `proofs/lem-3-2-6.md`, Steps 1, 3, and 4.

**This file states/proves:**

* `cardSqrts_odd_val_eq_zero` -- a valuation that is odd below the modulus
  exponent admits no square roots, for every prime;
* `prime_pow_dvd_sq_ceil` -- divisibility of a square forces half as much
  divisibility of its root;
* `cardSqrts_prime_pow_even_val_reduction` -- the prime-uniform reduction
  `N_n(p^(2r)u) = p^r N_(n-2r)(u)`;
* `cardSqrts_prime_pow_even_val` -- the resulting odd-prime closed form.

**Proof strategy.** Divisibility of a square forces half the required prime-power
divisibility of its root (via `p`-adic valuation). The even-valuation reduction
then gives an explicit bijection from `(y, k) : ZMod (p^(n-2r)) × Fin (p^r)` to
`p^r * (y.val + k.val * p^(n-2r))`. The odd-valuation theorem derives a
contradiction from parity of the valuation.

**Status.** WP-B proved; frozen public statements unchanged. The prime-uniform
reduction is the extracted structural lemma shared by the odd and two-adic cases.
-/

namespace QuadraticOrder

open Finset

section OddPrimePower

private lemma intCast_zmod_pow_eq_zero_iff (p m : ℕ) (a : ℤ) :
    (a : ZMod (p ^ m)) = 0 ↔ (p : ℤ) ^ m ∣ a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
/-- If `p` is prime and `p^n ∣ a²`, then `p^⌈n/2⌉ ∣ a`. -/
lemma prime_pow_dvd_sq_ceil {a : ℤ} (hpp : Prime (p : ℤ)) (n : ℕ)
    (h : (p : ℤ) ^ n ∣ a ^ 2) : (p : ℤ) ^ ((n + 1) / 2) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hpnat : p.Prime := Nat.prime_iff_prime_int.mpr hpp
  have hnat : p ^ n ∣ a.natAbs ^ 2 := by
    rw [← Int.natAbs_pow, ← Int.natCast_dvd, Int.natCast_pow]
    exact h
  rw [hpnat.pow_dvd_iff_le_factorization (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr ha)),
    Nat.factorization_pow] at hnat
  have hle : (n + 1) / 2 ≤ a.natAbs.factorization p := by
    have : n ≤ 2 * a.natAbs.factorization p := by simpa using hnat
    omega
  rw [← Int.natCast_pow, Int.natCast_dvd]
  exact (hpnat.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)).mpr hle

/-- If the `p`-adic valuation of `c` is odd and less than `n`, then `x² ≡ c (mod p^n)`
has no solutions. -/
theorem cardSqrts_odd_val_eq_zero (n r : ℕ)
    (u : ℤ) (hr : 2 * r + 1 < n) (hu : ¬ (p : ℤ) ∣ u) :
    cardSqrts (p ^ n) ((p ^ (2 * r + 1) * u : ℤ) : ZMod (p ^ n)) = 0 := by
  rw [cardSqrts, card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hdvd : (p : ℤ) ^ n ∣ a ^ 2 - (p : ℤ) ^ (2 * r + 1) * u := by
    rw [← intCast_zmod_pow_eq_zero_iff]
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_mul, sub_eq_zero] using hx
  have h1 : (p : ℤ) ^ (2 * r + 1) ∣ a ^ 2 := by
    have := dvd_add (dvd_trans (pow_dvd_pow _ hr.le) hdvd) (dvd_mul_right _ u)
    simpa using this
  obtain ⟨b, hb⟩ := prime_pow_dvd_sq_ceil p hpp (2 * r + 1) h1
  rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega] at hb
  have hpne : (p : ℤ) ^ (2 * r + 1) ≠ 0 := pow_ne_zero _ hpp.ne_zero
  have h2 : (p : ℤ) ^ (2 * r + 1) * (p : ℤ) ∣
      (p : ℤ) ^ (2 * r + 1) * ((p : ℤ) * b ^ 2 - u) := by
    have hdvd' : (p : ℤ) ^ (2 * r + 1 + 1) ∣ a ^ 2 - (p : ℤ) ^ (2 * r + 1) * u :=
      dvd_trans (pow_dvd_pow _ hr) hdvd
    rw [pow_succ, hb] at hdvd'
    convert hdvd' using 1; ring
  rw [mul_dvd_mul_iff_left hpne] at h2
  exact hu (by convert dvd_sub (dvd_mul_right (p : ℤ) (b ^ 2)) h2 using 1; ring)

/-- When `2r < n`, the substitution `x = p^r · y` reduces the square-root count at
modulus `p^n` to the unit-level count at modulus `p^(n-2r)`, with `p^r` choices in
each reduction fiber. -/
theorem cardSqrts_prime_pow_even_val_reduction (n r : ℕ)
    (u : ℤ) (hr : 2 * r < n) :
    cardSqrts (p ^ n) ((p ^ (2 * r) * u : ℤ) : ZMod (p ^ n)) =
      cardSqrts (p ^ (n - 2 * r)) (u : ZMod (p ^ (n - 2 * r))) * p ^ r := by
  classical
  set S_y := univ.filter (fun y : ZMod (p ^ (n - 2 * r)) => y ^ 2 = u)
  let f : ZMod (p ^ (n - 2 * r)) × Fin (p ^ r) → ZMod (p ^ n) :=
    fun ⟨y, k⟩ => ((p ^ r * (y.val + k.val * p ^ (n - 2 * r)) : ℕ) : ZMod (p ^ n))
  have hpow : p ^ r * p ^ (n - 2 * r) * p ^ r = p ^ n := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hm_lt : ∀ (y : ZMod (p ^ (n - 2 * r))) (k : Fin (p ^ r)),
      p ^ r * (y.val + k.val * p ^ (n - 2 * r)) < p ^ n := by
    intro y k
    have hy : y.val + 1 ≤ p ^ (n - 2 * r) := y.val_lt
    have hk : k.val + 1 ≤ p ^ r := k.isLt
    calc p ^ r * (y.val + k.val * p ^ (n - 2 * r))
        < p ^ r * ((k.val + 1) * p ^ (n - 2 * r)) :=
          Nat.mul_lt_mul_of_pos_left (by nlinarith) (pow_pos hp.out.pos r)
      _ ≤ p ^ r * (p ^ r * p ^ (n - 2 * r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
      _ = p ^ n := by linear_combination hpow
  have hf_inj : Function.Injective f := by
    rintro ⟨y1, k1⟩ ⟨y2, k2⟩ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hm_lt y1 k1), ZMod.val_natCast_of_lt (hm_lt y2 k2)] at hv
    have hz := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos r) hv
    have hyv : y1.val = y2.val := by
      have hm := congrArg (· % p ^ (n - 2 * r)) hz
      dsimp only at hm
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt y1.val_lt, Nat.mod_eq_of_lt y2.val_lt] at hm
    have hkv : k1.val = k2.val := by
      rw [hyv] at hz
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) (Nat.add_left_cancel hz)
    exact Prod.ext (ZMod.val_injective _ hyv) (Fin.ext hkv)
  have h_eq : univ.filter
      (fun x : ZMod (p ^ n) => x ^ 2 = ((p ^ (2 * r) * u : ℤ) : ZMod (p ^ n))) =
      (S_y ×ˢ univ).image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, S_y]
    constructor
    · intro hx
      obtain ⟨a, ha_eq⟩ := ZMod.intCast_surjective x
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      have hdvd_int : (p : ℤ) ^ n ∣ a ^ 2 - (p : ℤ) ^ (2 * r) * u := by
        rw [← intCast_zmod_pow_eq_zero_iff]
        simp only [Int.cast_sub, Int.cast_pow, ha_eq, hx, sub_self]
      have hdvd_2r : (p : ℤ) ^ (2 * r) ∣ a ^ 2 := by
        have := dvd_add (dvd_trans (pow_dvd_pow _ hr.le) hdvd_int) (dvd_mul_right _ u)
        simpa using this
      obtain ⟨b, hb⟩ := prime_pow_dvd_sq_ceil p hpp (2 * r) hdvd_2r
      rw [show (2 * r + 1) / 2 = r by omega] at hb
      have hpr_dvd_x : p ^ r ∣ x.val := by
        have h1 : (p : ℤ) ^ r ∣ (x.val : ℤ) := by
          have hax : (p : ℤ) ^ n ∣ a - x.val := by
            rw [← intCast_zmod_pow_eq_zero_iff]
            push_cast; rw [ha_eq, ZMod.natCast_zmod_val, sub_self]
          convert dvd_sub ⟨b, hb⟩ (dvd_trans (pow_dvd_pow _ (by omega)) hax) using 1; ring
        rwa [← Int.natCast_pow, Int.natCast_dvd] at h1
      obtain ⟨z, hz⟩ := hpr_dvd_x
      have hz_lt : z < p ^ (n - r) := by
        have : p ^ r * z < p ^ r * p ^ (n - r) := by
          rw [← hz, ← pow_add, Nat.add_sub_cancel' (by omega)]; exact x.val_lt
        exact Nat.lt_of_mul_lt_mul_left this
      let y : ZMod (p ^ (n - 2 * r)) := z
      let k : Fin (p ^ r) := ⟨z / p ^ (n - 2 * r),
        Nat.div_lt_of_lt_mul (by rwa [← pow_add, show n - 2 * r + r = n - r by omega])⟩
      refine ⟨(y, k), ⟨?_, trivial⟩, ?_⟩
      · have hp2r : (p : ℤ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hpp.ne_zero
        have hxz : (p : ZMod (p ^ n)) ^ r * z = x := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, ← hz, ZMod.natCast_zmod_val]
        have hzd : (p : ℤ) ^ n ∣ ((p : ℤ) ^ r * z) ^ 2 - (p : ℤ) ^ (2 * r) * u := by
          rw [← intCast_zmod_pow_eq_zero_iff]; push_cast; rw [hxz, hx]; push_cast; ring
        have hzd2 : (p : ℤ) ^ (2 * r) * (p : ℤ) ^ (n - 2 * r) ∣
            (p : ℤ) ^ (2 * r) * ((z : ℤ) ^ 2 - u) := by
          convert hzd using 1 <;> [rw [← pow_add, Nat.add_sub_cancel' hr.le]; ring]
        rw [mul_dvd_mul_iff_left hp2r, ← intCast_zmod_pow_eq_zero_iff] at hzd2
        push_cast at hzd2
        exact sub_eq_zero.mp hzd2
      · simp only [f, y, k, ZMod.val_natCast, Nat.mod_add_div', ← hz, ZMod.natCast_zmod_val]
    · rintro ⟨⟨y, k⟩, ⟨hy, -⟩, rfl⟩
      have hy_dvd : (p : ℤ) ^ (n - 2 * r) ∣ (y.val : ℤ) ^ 2 - u := by
        rw [← intCast_zmod_pow_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, hy, sub_self]
      obtain ⟨m, hm⟩ := hy_dvd
      have hpowz : (p : ℤ) ^ (2 * r) * (p : ℤ) ^ (n - 2 * r) = (p : ℤ) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hr.le]
      have hdiv : (p : ℤ) ^ n ∣
          ((p : ℤ) ^ r * ((y.val : ℤ) + (k.val : ℤ) * (p : ℤ) ^ (n - 2 * r))) ^ 2 -
            (p : ℤ) ^ (2 * r) * u := by
        refine ⟨m + 2 * (y.val : ℤ) * (k.val : ℤ) +
          (k.val : ℤ) ^ 2 * (p : ℤ) ^ (n - 2 * r), ?_⟩
        linear_combination (p : ℤ) ^ (2 * r) * hm +
          (m + 2 * (y.val : ℤ) * (k.val : ℤ) + (k.val : ℤ) ^ 2 * (p : ℤ) ^ (n - 2 * r)) * hpowz
      rw [← intCast_zmod_pow_eq_zero_iff] at hdiv
      simp only [Int.cast_sub, Int.cast_pow] at hdiv
      simpa [f, sub_eq_zero] using hdiv
  rw [cardSqrts, h_eq, card_image_of_injective _ hf_inj, card_product, card_univ, Fintype.card_fin]
  rfl

/-- When `c = p^{2r} · u` with `p ∤ u`, `p` odd, and `2r < n`, the number of
square roots is `2p^r` when `u` is a quadratic residue modulo `p`, and zero otherwise. -/
theorem cardSqrts_prime_pow_even_val (hp2 : p ≠ 2) (n r : ℕ)
    (u : ℤ) (hr : 2 * r < n) (hu : ¬ (p : ℤ) ∣ u) :
    cardSqrts (p ^ n) ((p ^ (2 * r) * u : ℤ) : ZMod (p ^ n)) =
      if legendreSym p u = 1 then 2 * p ^ r else 0 := by
  rw [cardSqrts_prime_pow_even_val_reduction p n r u hr,
    cardSqrts_prime_pow_coprime p hp2 (n - 2 * r) (by omega) u hu]
  split_ifs <;> ring

end OddPrimePower

end QuadraticOrder
