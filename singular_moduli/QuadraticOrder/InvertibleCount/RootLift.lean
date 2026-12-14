import QuadraticOrder.InvertibleCount.Summation

/-!
# Invertible parameters in terms of root counts: `E_s = R(s) − R(s+1)/p`

**Thesis.** §3.3, proof of Corollary 3.1.3 (pp. 22–25): the thesis counts the
roots of `g` modulo `p^s` that have valuation exactly `s` by subtracting, from
all roots, the "reductions" of the roots modulo `p^{s+1}` (e.g. "`2p^w` roots
mod `p^{2w+1}`, giving `2p^{w−1}` reductions"; ERRATA E6.9 corrects a misprint
there).  This file proves that bookkeeping once, for every prime `p ∣ d`.

**Human-readable companion.** `proofs/cor-3-1-3.md`, Step 3 (Lemma L).

**This file states/proves**, with `R(i) = rootCountMod d (p ^ i)` and
`E_s = invertibleRootCount d p s`:

* `rootCountMod_eq_card_filter_range` — `R` by representatives:
  `rootCountMod d N = #{0 ≤ x < N : N ∣ g(x)}`
* `card_filter_range_mul_of_mod` — a property of `z` that depends only on
  `z mod N` holds for `p` times as many `z < N·p` as `x < N`
* `pow_succ_dvd_normEval_iff_mod` — for `p ∣ d` and `s ≥ 1`:
  `p^{s+1} ∣ g(z) ↔ p^{s+1} ∣ g(z mod p^s)`
* `mul_invertibleRootCount_add_rootCountMod` — **Lemma L**:
  `p·E_s + R(s+1) = p·R(s)` for `p ∣ d`, `s ≥ 1`

**Proof strategy.** As in the companion.  With `N = p^s` and
`L_s = #{0 ≤ x < N : pN ∣ g(x)}`: (i) `R(s) = E_s + L_s`, because for a root
`x` modulo `N` the condition `p ∣ 2x − d` is automatic (`p ∣ d`), so the roots
split according to `pN ∣ g(x)`; (ii) `R(s+1) = p·L_s`, because writing
`z = x + N·t` the Taylor expansion (I3) gives `g(z) ≡ g(x) (mod pN)` as soon as
`p ∣ g(x)`.  The statement is subtraction-free in `ℕ`; the companion's
`E_s = R(s) − R(s+1)/p` is the same identity.

**Divergence from thesis.** None in substance; the thesis performs this count
case by case inside its sums.

**Status.** WP-G (G3) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

open Finset

variable {d : ℤ} {p s : ℕ}

/-! ### Root counts by representatives -/

/-- The number of roots of `g` modulo `N` is the number of integers
`0 ≤ x < N` with `N ∣ g(x)`. -/
theorem rootCountMod_eq_card_filter_range (d : ℤ) (N : ℕ) [NeZero N] :
    rootCountMod d N = #{x ∈ range N | (N : ℤ) ∣ normEval d (x : ℕ)} := by
  classical
  -- a class is a root iff `N` divides `g` of its standard representative `a.val`
  have key : ∀ a : ZMod N, ((poly d).map (Int.castRingHom (ZMod N))).eval a = 0 ↔
      (N : ℤ) ∣ normEval d (a.val : ℤ) := fun a => by
    rw [eval_map_poly_eq_zero_iff_dvd_normEval, ← ZMod.natCast_val]
  rw [rootCountMod, Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact card_filter_val_eq_card_filter_range N fun x : ℕ => (N : ℤ) ∣ normEval d (x : ℤ)

/-- If a property `P z` of a natural number depends only on `z mod N`, then it
holds for `p` times as many `z < N·p` as `x < N`: every `z < N·p` is uniquely
`x + N·t` with `x < N` and `t < p`. -/
theorem card_filter_range_mul_of_mod (N p : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ z, P z ↔ P (z % N)) :
    #{z ∈ range (N * p) | P z} = p * #{x ∈ range N | P x} := by
  rw [Finset.card_filter, Finset.card_filter]
  -- induction on the number `p` of blocks `[N·t, N·t + N)`
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    -- on the last block, `(N·p + x) mod N = x`
    have e : P (N * p + x) ↔ P x := by
      rw [h (N * p + x), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hx)]
    simp only [e]

/-! ### Step 3 (ii): lifting roots from `p^s` to `p^{s+1}` -/

/-- **Step 3 (ii) of `proofs/cor-3-1-3.md`.** Let `p` be a prime dividing
`d ≡ 0, 1 (mod 4)` and let `s ≥ 1`.  For every natural number `z`,
`p^{s+1} ∣ g(z)` if and only if `p^{s+1} ∣ g(z mod p^s)`: with `z = x + p^s·t`,
`g(z) = g(x) + (2x − d)·p^s·t + p^{2s}·t²`, and `p ∣ g(x)` forces
`p ∣ 2x − d`. -/
theorem pow_succ_dvd_normEval_iff_mod (hp : p.Prime) (hd4 : d % 4 = 0 ∨ d % 4 = 1)
    (hpd : (p : ℤ) ∣ d) (hs : 1 ≤ s) (z : ℕ) :
    (p : ℤ) ^ (s + 1) ∣ normEval d (z : ℕ) ↔
      (p : ℤ) ^ (s + 1) ∣ normEval d ((z % p ^ s : ℕ) : ℤ) := by
  -- `z = x + p^s·t` with `x = z mod p^s`, `t = z / p^s`
  have hz : (z : ℤ) = ((z % p ^ s : ℕ) : ℤ) + (p : ℤ) ^ s * ((z / p ^ s : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div z (p ^ s)).symm
  -- (I3): `g(z) = g(x) + p^s·M` with `M = (2x − d)·t + p^s·t²`
  have hg : normEval d (z : ℤ) = normEval d ((z % p ^ s : ℕ) : ℤ) +
      (p : ℤ) ^ s * ((2 * ((z % p ^ s : ℕ) : ℤ) - d) * ((z / p ^ s : ℕ) : ℤ) +
        (p : ℤ) ^ s * ((z / p ^ s : ℕ) : ℤ) ^ 2) := by
    rw [hz, normEval_add]
    ring
  have hps : (p : ℤ) ∣ (p : ℤ) ^ s := dvd_pow_self _ (by omega)
  -- if `p ∣ g(x)` then `p ∣ 2x − d`, so `p ∣ M` and `p^{s+1} ∣ p^s·M`
  have hM : (p : ℤ) ∣ normEval d ((z % p ^ s : ℕ) : ℤ) →
      (p : ℤ) ^ (s + 1) ∣ (p : ℤ) ^ s * ((2 * ((z % p ^ s : ℕ) : ℤ) - d) *
        ((z / p ^ s : ℕ) : ℤ) + (p : ℤ) ^ s * ((z / p ^ s : ℕ) : ℤ) ^ 2) := fun hpx => by
    rw [pow_succ]
    exact mul_dvd_mul_left _ (dvd_add
      (Dvd.dvd.mul_right (dvd_two_mul_sub_of_dvd_normEval hp hd4 hpd hpx) _)
      (Dvd.dvd.mul_right hps _))
  constructor
  · intro h
    -- `p ∣ g(z)` and `g(z) ≡ g(x) (mod p^s)` give `p ∣ g(x)`
    have hpx : (p : ℤ) ∣ normEval d ((z % p ^ s : ℕ) : ℤ) := by
      have h1 : (p : ℤ) ∣ normEval d (z : ℤ) := (dvd_pow_self _ (Nat.succ_ne_zero s)).trans h
      rw [hg] at h1
      exact (dvd_add_left (Dvd.dvd.mul_right hps _)).mp h1
    rw [hg] at h
    exact (dvd_add_left (hM hpx)).mp h
  · intro h
    have hpx : (p : ℤ) ∣ normEval d ((z % p ^ s : ℕ) : ℤ) :=
      (dvd_pow_self _ (Nat.succ_ne_zero s)).trans h
    rw [hg]
    exact (dvd_add_left (hM hpx)).mpr h

/-! ### Lemma L -/

/-- **Lemma L** (`proofs/cor-3-1-3.md`, Step 3).  Let `p` be a prime dividing
`d ≡ 0, 1 (mod 4)` and let `s ≥ 1`.  Then `p·E_s + R(s+1) = p·R(s)`: the
parameters of invertible normal-form ideals at level `s` are the roots of `g`
modulo `p^s` that are not reductions of roots modulo `p^{s+1}`, and each
reduction has exactly `p` lifts. -/
theorem mul_invertibleRootCount_add_rootCountMod (hp : p.Prime)
    (hd4 : d % 4 = 0 ∨ d % 4 = 1) (hpd : (p : ℤ) ∣ d) (hs : 1 ≤ s) :
    p * invertibleRootCount d p s + rootCountMod d (p ^ (s + 1)) =
      p * rootCountMod d (p ^ s) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  -- (ii) `R(s+1) = p·L_s`, `L_s = #{x < p^s : p^{s+1} ∣ g(x)}`
  have hii : rootCountMod d (p ^ (s + 1)) =
      p * #{x ∈ range (p ^ s) | (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ)} := by
    rw [rootCountMod_eq_card_filter_range]
    simp only [Nat.cast_pow]
    rw [show p ^ (s + 1) = p ^ s * p from pow_succ p s]
    exact card_filter_range_mul_of_mod (p ^ s) p
      (fun z : ℕ => (p : ℤ) ^ (s + 1) ∣ normEval d (z : ℕ))
      (pow_succ_dvd_normEval_iff_mod hp hd4 hpd hs)
  -- (i) `R(s) = E_s + L_s`: split the roots `x` modulo `p^s` according to `p^{s+1} ∣ g(x)`
  have hi : rootCountMod d (p ^ s) = invertibleRootCount d p s +
      #{x ∈ range (p ^ s) | (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ)} := by
    rw [rootCountMod_eq_card_filter_range, invertibleRootCount_of_pos d p (by omega)]
    simp only [Nat.cast_pow]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := {x ∈ range (p ^ s) | (p : ℤ) ^ s ∣ normEval d (x : ℕ)})
      (fun x : ℕ => (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ))
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    -- the roots with `p^{s+1} ∤ g(x)` are those counted by `E_s`: `p ∣ 2x − d` is automatic
    have hE : {x ∈ range (p ^ s) | (p : ℤ) ^ s ∣ normEval d (x : ℕ) ∧
        ¬ (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ)} =
        {x ∈ range (p ^ s) | (p : ℤ) ^ s ∣ normEval d (x : ℕ) ∧
          ¬ ((p : ℤ) ∣ 2 * (x : ℕ) - d ∧ (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ))} :=
      Finset.filter_congr fun x _ => and_congr_right fun hx => not_congr
        (and_iff_right (dvd_two_mul_sub_of_dvd_normEval hp hd4 hpd
          ((dvd_pow_self (p : ℤ) (by omega)).trans hx))).symm
    -- `p^{s+1} ∣ g(x)` implies that `x` is a root modulo `p^s`
    have hL : {x ∈ range (p ^ s) | (p : ℤ) ^ s ∣ normEval d (x : ℕ) ∧
        (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ)} =
        {x ∈ range (p ^ s) | (p : ℤ) ^ (s + 1) ∣ normEval d (x : ℕ)} :=
      Finset.filter_congr fun x _ =>
        and_iff_right_of_imp fun h => (pow_dvd_pow (p : ℤ) (Nat.le_succ s)).trans h
    rw [hE, hL] at hsplit
    omega
  rw [hii, hi]
  ring

end QuadraticOrder
