import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Layer 3: Root Counting for Quadratic Congruences
-/

namespace QuadraticOrder

open Finset

/-- The number of elements `x` in `ZMod n` satisfying `x ^ 2 = c`. -/
def cardSqrts (n : ℕ) [NeZero n] (c : ZMod n) : ℕ :=
  (univ.filter (fun x : ZMod n => x ^ 2 = c)).card

section PrimeBase

variable (p : ℕ) [hp : Fact p.Prime]

/-- For an odd prime `p`, the number of solutions to `x² = c` in `ZMod p` is `(c/p) + 1`. -/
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

private lemma prime_pow_dvd_sq_ceil {a : ℤ} (n : ℕ)
    (h : (p : ℤ) ^ n ∣ a ^ 2) : (p : ℤ) ^ ((n + 1) / 2) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hnat : p ^ n ∣ a.natAbs ^ 2 := by
    rw [← Int.natAbs_pow, ← Int.natCast_dvd, Int.natCast_pow]
    exact h
  rw [hp.out.pow_dvd_iff_le_factorization (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr ha)),
    Nat.factorization_pow] at hnat
  have hle : (n + 1) / 2 ≤ a.natAbs.factorization p := by
    have : n ≤ 2 * a.natAbs.factorization p := by simpa using hnat
    omega
  rw [← Int.natCast_pow, Int.natCast_dvd]
  exact (hp.out.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)).mpr hle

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

/-- For odd prime `p` and `p ∤ c`, each root mod `p` lifts uniquely to `ZMod (p^n)`. -/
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

/-- If the `p`-adic valuation of `c` is odd and less than `n`, `x² ≡ c (mod p^n)` has 0 roots. -/
theorem cardSqrts_odd_val_eq_zero (n r : ℕ)
    (u : ℤ) (hr : 2 * r + 1 < n) (hu : ¬ (p : ℤ) ∣ u) :
    cardSqrts (p ^ n) ((p ^ (2 * r + 1) * u : ℤ) : ZMod (p ^ n)) = 0 := by
  rw [cardSqrts, card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hdvd : (p : ℤ) ^ n ∣ a ^ 2 - (p : ℤ) ^ (2 * r + 1) * u := by
    rw [← intCast_zmod_pow_eq_zero_iff]
    simpa [Int.cast_sub, Int.cast_pow, Int.cast_mul, sub_eq_zero] using hx
  have h1 : (p : ℤ) ^ (2 * r + 1) ∣ a ^ 2 := by
    have := dvd_add (dvd_trans (pow_dvd_pow _ hr.le) hdvd) (dvd_mul_right _ u)
    simpa using this
  obtain ⟨b, hb⟩ := prime_pow_dvd_sq_ceil p (2 * r + 1) h1
  rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega] at hb
  have hpne : (p : ℤ) ^ (2 * r + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have h2 : (p : ℤ) ^ (2 * r + 1) * (p : ℤ) ∣
      (p : ℤ) ^ (2 * r + 1) * ((p : ℤ) * b ^ 2 - u) := by
    have hdvd' : (p : ℤ) ^ (2 * r + 1 + 1) ∣ a ^ 2 - (p : ℤ) ^ (2 * r + 1) * u :=
      dvd_trans (pow_dvd_pow _ hr) hdvd
    rw [pow_succ, hb] at hdvd'
    convert hdvd' using 1; ring
  rw [mul_dvd_mul_iff_left hpne] at h2
  exact hu (by convert dvd_sub (dvd_mul_right (p : ℤ) (b ^ 2)) h2 using 1; ring)

/-- For `c = p^{2r}·u` (`p ∤ u`, `2r < n`), `cardSqrts` reduces to `y² ≡ u (mod p^{n-2r})`. -/
theorem cardSqrts_prime_pow_even_val (hp2 : p ≠ 2) (n r : ℕ)
    (u : ℤ) (hr : 2 * r < n) (hu : ¬ (p : ℤ) ∣ u) :
    cardSqrts (p ^ n) ((p ^ (2 * r) * u : ℤ) : ZMod (p ^ n)) =
      if legendreSym p u = 1 then 2 * p ^ r else 0 := by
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
      have hdvd_int : (p : ℤ) ^ n ∣ a ^ 2 - (p : ℤ) ^ (2 * r) * u := by
        rw [← intCast_zmod_pow_eq_zero_iff]
        simp only [Int.cast_sub, Int.cast_pow, ha_eq, hx, sub_self]
      have hdvd_2r : (p : ℤ) ^ (2 * r) ∣ a ^ 2 := by
        have := dvd_add (dvd_trans (pow_dvd_pow _ hr.le) hdvd_int) (dvd_mul_right _ u)
        simpa using this
      obtain ⟨b, hb⟩ := prime_pow_dvd_sq_ceil p (2 * r) hdvd_2r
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
      · have hp2r : (p : ℤ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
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
  change cardSqrts (p ^ (n - 2 * r)) u * p ^ r = _
  rw [cardSqrts_prime_pow_coprime p hp2 (n - 2 * r) (by omega) u hu]
  split_ifs <;> ring

/-- When `c ≡ 0 (mod p^n)`, every multiple of `p^⌈n/2⌉` is a root, giving `p^⌊n/2⌋` roots. -/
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
      have ha2 : (p : ℤ) ^ n ∣ a ^ 2 := by
        rw [← intCast_zmod_pow_eq_zero_iff]; push_cast; rw [ha, hx]
      have hpk_x : p ^ k ∣ x.val := by
        have h1 : (p : ℤ) ^ ((n + 1) / 2) ∣ (x.val : ℤ) := by
          have hax : (p : ℤ) ^ n ∣ a - x.val := by
            rw [← intCast_zmod_pow_eq_zero_iff]
            push_cast; rw [ha, ZMod.natCast_zmod_val, sub_self]
          convert dvd_sub (prime_pow_dvd_sq_ceil p n ha2)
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

section TwoPower

/-- In `ZMod 2`, squaring is the identity. -/
theorem cardSqrts_two (u : ZMod 2) : cardSqrts 2 u = 1 := by
  fin_cases u <;> decide

/-- In `ZMod 4`, for odd `u`, there are 2 roots or none. -/
theorem cardSqrts_four_odd (u : ZMod 4) (hu : u = 1 ∨ u = 3) :
    cardSqrts 4 u = if u = 1 then 2 else 0 := by
  rcases hu with rfl | rfl <;> decide

/-- In `ZMod 8`, for odd `u`, there are 4 roots or none. -/
theorem cardSqrts_eight (u : ZMod 8) (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7) :
    cardSqrts 8 u = if u = 1 then 4 else 0 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

end TwoPower

end QuadraticOrder
