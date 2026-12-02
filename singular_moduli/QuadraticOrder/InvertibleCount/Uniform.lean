import QuadraticOrder.InvertibleCount.Levels

/-!
# Corollary 3.1.3* in `p`-uniform form: invertible ideals of norm `p^m`, threshold `m = 2w`

**Thesis.** §3.3, proof of Corollary 3.1.3 (pp. 22–25): the sums over `k`.  The
thesis organizes them by the regimes `m ≶ v_p(d/4)` and treats `p = 2`
separately, with a wrong boundary for `p = 2`, `D` odd (ERRATA E5).  Summed
against the threshold `m = 2w` instead, the result has no special case at
`p = 2`.

**Human-readable companion.** `proofs/cor-3-1-3.md`, Step 5 (identity (5) and
Proposition P); the same statement is Proposition E of `proofs/q-3-0-1.md`.

**This file states/proves**, under the standing setup `p ∣ f`, with
`w = padicValNat p f` and `E_s = invertibleRootCount d p s`:

* `sum_range_invertibleRootCount_two_mul` — (5): `Σ_{t=0}^{h} E_{2t} = p^h` for
  `h < w`
* `invertibleIdealCount_prime_pow_of_lt_two_mul` — (P0): for `m < 2w` the
  count is `p^{m/2}` (`m` even) or `0` (`m` odd)
* `invertibleIdealCount_prime_pow_of_ramified` — (P1): `m ≥ 2w`, `(D/p) = 0`:
  `p^w`
* `invertibleIdealCount_prime_pow_of_inert` — (P2): `m ≥ 2w`, `(D/p) = −1`:
  `p^w + p^{w−1}` (`m` even) or `0` (`m` odd)
* `invertibleIdealCount_prime_pow_of_split` — (P3): `m ≥ 2w`, `(D/p) = 1`:
  `(p^w − p^{w−1})·(m + 1 − 2w)`

**Proof strategy.** As in the companion.  The reindexed summation formula (4)
(`invertibleIdealCount_prime_pow_eq_sum_range`) is specialized to `m = 2h` and
`m = 2h + 1`; the summands are the table of `InvertibleCount/Levels.lean`.  The
sum is cut at `t = w` (`sum_range_eq_add_add`): a block below `w` (the
telescoping sum (5), or zeros), the term at `w`, and a constant tail.  The
closing arithmetic in `ℕ` is isolated in two lemmas; no subtraction truncates
because `2p^{w−1} ≤ p^w` and `2w ≤ m`.

**Divergence from thesis.** See above: the threshold is `2w`, not `v_p(d/4)`;
the regimes of the thesis (corrected) are recovered in `InvertibleCount.lean`.

**Status.** WP-G (G4) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

open Finset

variable {d D : ℤ} {f p : ℕ}

/-! ### The summation formula for `m = 2h` and `m = 2h + 1` -/

/-- Formula (4) for even `m = 2h`: the count is `Σ_{t=0}^{h} E_{2t}`. -/
private lemma invertibleIdealCount_prime_pow_two_mul (hd : IsDiscriminant d) (hp : p.Prime)
    (h : ℕ) :
    invertibleIdealCount d (p ^ (2 * h)) =
      ∑ t ∈ range (h + 1), invertibleRootCount d p (2 * t) := by
  rw [invertibleIdealCount_prime_pow_eq_sum_range hd hp, show 2 * h / 2 = h by omega,
    show 2 * h % 2 = 0 by omega]
  exact Finset.sum_congr rfl fun t _ => by rw [zero_add]

/-- Formula (4) for odd `m = 2h + 1`: the count is `Σ_{t=0}^{h} E_{2t+1}`. -/
private lemma invertibleIdealCount_prime_pow_two_mul_add_one (hd : IsDiscriminant d)
    (hp : p.Prime) (h : ℕ) :
    invertibleIdealCount d (p ^ (2 * h + 1)) =
      ∑ t ∈ range (h + 1), invertibleRootCount d p (2 * t + 1) := by
  rw [invertibleIdealCount_prime_pow_eq_sum_range hd hp, show (2 * h + 1) / 2 = h by omega,
    show (2 * h + 1) % 2 = 1 by omega]
  exact Finset.sum_congr rfl fun t _ => by rw [add_comm]

/-- Cutting a sum at `w ≤ h`: a block below `w`, the term at `w`, and a tail on
which the summand is constant. -/
private lemma sum_range_eq_add_add {F : ℕ → ℕ} {w h a b c : ℕ} (hwh : w ≤ h)
    (hlow : ∑ t ∈ range w, F t = a) (hmid : F w = b)
    (hhigh : ∀ t, w < t → t ≤ h → F t = c) :
    ∑ t ∈ range (h + 1), F t = a + b + (h - w) * c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hwh
  rw [show w + n + 1 = w + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ, hlow,
    hmid, Finset.sum_congr rfl fun i hi =>
      hhigh (w + 1 + i) (by omega) (by have := mem_range.mp hi; omega),
    Finset.sum_const, card_range, smul_eq_mul, Nat.add_sub_cancel_left]

/-! ### Identity (5): the telescoping block -/

/-- **Identity (5)** of `proofs/cor-3-1-3.md`: for `h < w`,
`Σ_{t=0}^{h} E_{2t} = 1 + Σ_{t=1}^{h} (p^t − p^{t−1}) = p^h`.  (`D` is
explicit: the statement does not mention it.) -/
theorem sum_range_invertibleRootCount_two_mul (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] {h : ℕ} (hw : h < padicValNat p f) :
    ∑ t ∈ range (h + 1), invertibleRootCount d p (2 * t) = p ^ h := by
  have hp : p.Prime := Fact.out
  induction h with
  | zero => simp
  | succ h ih =>
    -- `p^h + (p^{h+1} − p^h) = p^{h+1}`
    rw [Finset.sum_range_succ, ih (by omega),
      invertibleRootCount_two_mul_of_lt D (by omega) hw, Nat.add_sub_cancel]
    exact Nat.add_sub_cancel' (Nat.pow_le_pow_right hp.pos (Nat.le_succ h))

/-- The block of even indices below `2w`: `Σ_{t<w} E_{2t} = p^{w−1}`. -/
private lemma sum_range_invertibleRootCount_two_mul_lt (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] :
    ∑ t ∈ range (padicValNat p f), invertibleRootCount d p (2 * t) =
      p ^ (padicValNat p f - 1) := by
  have hw := ConductorPrimeSetup.padicValNat_pos d D f p
  have h5 := sum_range_invertibleRootCount_two_mul (d := d) (p := p) D (f := f)
    (h := padicValNat p f - 1) (by omega)
  rwa [Nat.sub_add_cancel hw] at h5

/-- The block of odd indices below `2w` vanishes: `Σ_{t<w} E_{2t+1} = 0`. -/
private lemma sum_range_invertibleRootCount_two_mul_add_one_lt (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] :
    ∑ t ∈ range (padicValNat p f), invertibleRootCount d p (2 * t + 1) = 0 :=
  Finset.sum_eq_zero fun _ ht =>
    invertibleRootCount_two_mul_add_one_of_lt D (mem_range.mp ht)

/-! ### Proposition P -/

/-- **Proposition P, (P0).**  For `m < 2w` the number of invertible ideals of
index `p^m` is `p^{m/2}` if `m` is even and `0` if `m` is odd — whatever the
splitting of `p`.  (`D` is explicit: the statement does not mention it.) -/
theorem invertibleIdealCount_prime_pow_of_lt_two_mul (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] {m : ℕ} (hm : m < 2 * padicValNat p f) :
    invertibleIdealCount d (p ^ m) = if Even m then p ^ (m / 2) else 0 := by
  have hp : p.Prime := Fact.out
  have hd := ConductorPrimeSetup.isDiscriminant d D f p
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2h`, `h < w`: the telescoping block (5)
    rw [invertibleIdealCount_prime_pow_two_mul hd hp, if_pos (even_two_mul h),
      show 2 * h / 2 = h by omega]
    exact sum_range_invertibleRootCount_two_mul D (f := f) (by omega)
  · -- `m = 2h + 1`: every index `2t + 1 ≤ m < 2w` is odd, every summand vanishes
    rw [invertibleIdealCount_prime_pow_two_mul_add_one hd hp,
      if_neg (by rw [Nat.even_iff]; omega)]
    exact Finset.sum_eq_zero fun t ht =>
      invertibleRootCount_two_mul_add_one_of_lt D (f := f) (by have := mem_range.mp ht; omega)

/-- **Proposition P, (P1).**  For `m ≥ 2w` and `p` ramified (`(D/p) = 0`), the
number of invertible ideals of index `p^m` is `p^w`, for both parities of
`m`. -/
theorem invertibleIdealCount_prime_pow_of_ramified [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 0) {m : ℕ} (hm : 2 * padicValNat p f ≤ m) :
    invertibleIdealCount d (p ^ m) = p ^ padicValNat p f := by
  have hp : p.Prime := Fact.out
  have hd := ConductorPrimeSetup.isDiscriminant d D f p
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2h`: `p^{w−1} + (p^w − p^{w−1}) + 0`
    rw [invertibleIdealCount_prime_pow_two_mul hd hp,
      sum_range_eq_add_add (w := padicValNat p f) (by omega)
        (sum_range_invertibleRootCount_two_mul_lt D)
        (invertibleRootCount_two_mul_of_ramified hK)
        (fun t ht _ => invertibleRootCount_eq_zero_of_ramified (f := f) hK (by omega)),
      mul_zero, add_zero]
    exact Nat.add_sub_cancel' (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _))
  · -- `m = 2h + 1`: `0 + p^w + 0`
    rw [invertibleIdealCount_prime_pow_two_mul_add_one hd hp,
      sum_range_eq_add_add (w := padicValNat p f) (by omega)
        (sum_range_invertibleRootCount_two_mul_add_one_lt D)
        (invertibleRootCount_two_mul_add_one_of_ramified hK)
        (fun t ht _ => invertibleRootCount_eq_zero_of_ramified (f := f) hK (by omega)),
      mul_zero, add_zero, zero_add]

/-- **Proposition P, (P2).**  For `m ≥ 2w` and `p` inert (`(D/p) = −1`), the
number of invertible ideals of index `p^m` is `p^w + p^{w−1}` if `m` is even
and `0` if `m` is odd. -/
theorem invertibleIdealCount_prime_pow_of_inert [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = -1) {m : ℕ} (hm : 2 * padicValNat p f ≤ m) :
    invertibleIdealCount d (p ^ m) =
      if Even m then p ^ padicValNat p f + p ^ (padicValNat p f - 1) else 0 := by
  have hp : p.Prime := Fact.out
  have hd := ConductorPrimeSetup.isDiscriminant d D f p
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2h`: `p^{w−1} + p^w + 0`
    rw [invertibleIdealCount_prime_pow_two_mul hd hp, if_pos (even_two_mul h),
      sum_range_eq_add_add (w := padicValNat p f) (by omega)
        (sum_range_invertibleRootCount_two_mul_lt D)
        (invertibleRootCount_two_mul_of_inert hK)
        (fun t ht _ => invertibleRootCount_eq_zero_of_inert (f := f) hK (by omega)),
      mul_zero, add_zero, add_comm]
  · -- `m = 2h + 1`: `0 + 0 + 0`
    rw [invertibleIdealCount_prime_pow_two_mul_add_one hd hp,
      if_neg (by rw [Nat.even_iff]; omega),
      sum_range_eq_add_add (w := padicValNat p f) (by omega)
        (sum_range_invertibleRootCount_two_mul_add_one_lt D)
        (invertibleRootCount_eq_zero_of_inert (f := f) hK (Nat.lt_succ_self _))
        (fun t ht _ => invertibleRootCount_eq_zero_of_inert (f := f) hK (by omega)),
      mul_zero, add_zero, add_zero]

/-- The closing arithmetic of (P3) for even `m = 2h`, `h ≥ w`, with `P = p^{w−1}`
and `Q = p^w ≥ 2P`. -/
private lemma split_arith_even {P Q w h : ℕ} (h2 : 2 * P ≤ Q) (hwh : w ≤ h) :
    P + (Q - 2 * P) + (h - w) * (2 * Q - 2 * P) = (Q - P) * (2 * h + 1 - 2 * w) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hwh
  obtain ⟨B, rfl⟩ : ∃ B, Q = B + 2 * P := ⟨Q - 2 * P, by omega⟩
  rw [show B + 2 * P - 2 * P = B by omega, show 2 * (B + 2 * P) - 2 * P = 2 * B + 2 * P by omega,
    show B + 2 * P - P = B + P by omega, show w + n - w = n by omega,
    show 2 * (w + n) + 1 - 2 * w = 2 * n + 1 by omega]
  ring

/-- The closing arithmetic of (P3) for odd `m = 2h + 1`, `h ≥ w`, with
`P = p^{w−1}` and `Q = p^w ≥ 2P`. -/
private lemma split_arith_odd {P Q w h : ℕ} (h2 : 2 * P ≤ Q) (hwh : w ≤ h) :
    0 + (2 * Q - 2 * P) + (h - w) * (2 * Q - 2 * P) = (Q - P) * (2 * h + 1 + 1 - 2 * w) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hwh
  obtain ⟨B, rfl⟩ : ∃ B, Q = B + 2 * P := ⟨Q - 2 * P, by omega⟩
  rw [show 2 * (B + 2 * P) - 2 * P = 2 * B + 2 * P by omega,
    show B + 2 * P - P = B + P by omega, show w + n - w = n by omega,
    show 2 * (w + n) + 1 + 1 - 2 * w = 2 * n + 2 by omega]
  ring

/-- **Proposition P, (P3).**  For `m ≥ 2w` and `p` split (`(D/p) = 1`), the
number of invertible ideals of index `p^m` is `(p^w − p^{w−1})·(m + 1 − 2w)`. -/
theorem invertibleIdealCount_prime_pow_of_split [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 1) {m : ℕ} (hm : 2 * padicValNat p f ≤ m) :
    invertibleIdealCount d (p ^ m) =
      (p ^ padicValNat p f - p ^ (padicValNat p f - 1)) * (m + 1 - 2 * padicValNat p f) := by
  have hp : p.Prime := Fact.out
  have hd := ConductorPrimeSetup.isDiscriminant d D f p
  have hw := ConductorPrimeSetup.padicValNat_pos d D f p
  -- `2p^{w−1} ≤ p·p^{w−1} = p^w`
  have h2 : 2 * p ^ (padicValNat p f - 1) ≤ p ^ padicValNat p f := by
    calc 2 * p ^ (padicValNat p f - 1) ≤ p * p ^ (padicValNat p f - 1) :=
          Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ padicValNat p f := by rw [← pow_succ', Nat.sub_add_cancel hw]
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2h`: `p^{w−1} + (p^w − 2p^{w−1}) + (h − w)·(2p^w − 2p^{w−1})`
    rw [invertibleIdealCount_prime_pow_two_mul hd hp,
      sum_range_eq_add_add (w := padicValNat p f) (by omega)
        (sum_range_invertibleRootCount_two_mul_lt D)
        (invertibleRootCount_two_mul_of_split hK)
        (fun t ht _ => invertibleRootCount_of_split (f := f) hK (by omega))]
    exact split_arith_even h2 (by omega)
  · -- `m = 2h + 1`: `0 + (2p^w − 2p^{w−1}) + (h − w)·(2p^w − 2p^{w−1})`
    rw [invertibleIdealCount_prime_pow_two_mul_add_one hd hp,
      sum_range_eq_add_add (w := padicValNat p f) (by omega)
        (sum_range_invertibleRootCount_two_mul_add_one_lt D)
        (invertibleRootCount_of_split (f := f) hK (Nat.lt_succ_self _))
        (fun t ht _ => invertibleRootCount_of_split (f := f) hK (by omega))]
    exact split_arith_odd h2 (by omega)

end QuadraticOrder
