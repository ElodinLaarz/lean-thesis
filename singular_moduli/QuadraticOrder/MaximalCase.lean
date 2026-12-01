import QuadraticOrder.RootCounting.Maximal
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Ideal counts in the maximal order (Proposition 3.1.1)

**Thesis.** Proposition 3.1.1: for the maximal order `O_K` (here:
`QuadraticOrder D` with `D` a fundamental discriminant) and a rational prime
`p`, the number of ideals of norm `p^m` is `m + 1` / `1` / `0` according to
the splitting of `p`.

**Human-readable companion.** `proofs/prop-3-1-1.md`.

**This file proves** (`p`-uniformly, via `kroneckerAtPrime`):

* `maximalIdealCount_split`    — `(D/p) = 1`:  count `= m + 1`
* `maximalIdealCount_inert`    — `(D/p) = −1`: count `= 1` if `m` even, `0` if odd
* `maximalIdealCount_ramified` — `(D/p) = 0`:  count `= 1`

**Proof strategy** (WP-E, route R2 of `WORKPLAN.md`).  The counting formula of
Lemma 3.2.4, proved for every prime in `CanonicalForm/Count.lean`, turns the
count into `Σ_k ρ(p^(2k−m))`, where `ρ(N)` is the number of roots of `g_D`
modulo `N`.  Step 5 of the companion reindexes this sum by the parity of `m`
(the private lemmas `idealCount_prime_pow_two_mul` and
`idealCount_prime_pow_two_mul_add_one`, display (5.1)):
`r(p^(2n)) = Σ_{j ≤ n} ρ(p^(2j))` and `r(p^(2n+1)) = Σ_{j ≤ n} ρ(p^(2j+1))`.
The root counts are Step 4 of the companion: `ρ(p^0) = 1`
(`RootCounting/IntegerRoots.lean`), and for `i ≥ 1`, `ρ(p^i)` is `2` (split),
`0` (inert), `1` for `i = 1` and `0` for `i ≥ 2` (ramified)
(`RootCounting/Maximal.lean`).  Each of the three theorems is the evaluation
of the two sums.

**Divergence from thesis.** Stated without `D < 0` — the proposition holds in
any quadratic field's maximal order (ERRATA E6.9); negativity is nowhere used.
The statements also admit the degenerate fundamental discriminant `D = 1`,
where `QuadraticOrder 1 ≅ ℤ × ℤ` is not a domain.  The thesis proves the
proposition by unique factorization of ideals in the Dedekind domain `O_K`,
which cannot cover `D = 1`; the root-count proof used here needs neither a
domain nor the splitting of `p` (companion, Remarks 1 and 2).

**Status.** WP-E proved (no `sorry`).  Statements frozen by WP-0, unchanged.
-/

namespace QuadraticOrder

variable {D : ℤ} {p : ℕ}

/-! ### Step 5 of the companion: reindexing the counting formula by parity -/

/-- Display (5.1), even exponent: for a prime `p` and every `d`, the number of
ideals of index `p^(2n)` is the sum of the root counts modulo the even powers
`p^0, p^2, …, p^(2n)`. -/
private lemma idealCount_prime_pow_two_mul (d : ℤ) (hp : p.Prime) (n : ℕ) :
    idealCount d (p ^ (2 * n)) =
      ∑ j ∈ Finset.range (n + 1), rootCountMod d (p ^ (2 * j)) := by
  -- the counting formula, with `⌈2n/2⌉ = n` and `k = n + j`, `0 ≤ j ≤ n`
  rw [idealCount_prime_pow_eq_sum_rootCount_of_prime d hp, show (2 * n + 1) / 2 = n by omega,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * n + 1 - n = n + 1 by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (n + j) - 2 * n = 2 * j by omega]

/-- Display (5.1), odd exponent: for a prime `p` and every `d`, the number of
ideals of index `p^(2n+1)` is the sum of the root counts modulo the odd powers
`p^1, p^3, …, p^(2n+1)`. -/
private lemma idealCount_prime_pow_two_mul_add_one (d : ℤ) (hp : p.Prime) (n : ℕ) :
    idealCount d (p ^ (2 * n + 1)) =
      ∑ j ∈ Finset.range (n + 1), rootCountMod d (p ^ (2 * j + 1)) := by
  -- the counting formula, with `⌈(2n+1)/2⌉ = n + 1` and `k = n + 1 + j`, `0 ≤ j ≤ n`
  rw [idealCount_prime_pow_eq_sum_rootCount_of_prime d hp,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * n + 1 + 1 - (n + 1) = n + 1 by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (n + 1 + j) - (2 * n + 1) = 2 * j + 1 by omega]

/-! ### The three cases of Proposition 3.1.1 -/

/-- **Proposition 3.1.1, split case.**  `D` fundamental, `(D/p) = 1`:
there are exactly `m + 1` ideals of norm `p^m` in the maximal order. -/
theorem maximalIdealCount_split [Fact p.Prime]
    (hD : IsFundamentalDiscriminant D) (h : kroneckerAtPrime D p = 1)
    (m : ℕ) :
    idealCount D (p ^ m) = m + 1 := by
  have hp : p.Prime := Fact.out
  have hD4 : D % 4 = 0 ∨ D % 4 = 1 := emod_four_of_isFundamentalDiscriminant hD
  -- Step 4, split row: `ρ(p^i) = 2` for every `i ≥ 1`
  have h2 : ∀ i, 1 ≤ i → rootCountMod D (p ^ i) = 2 := fun i hi =>
    rootCountMod_prime_pow_of_kroneckerAtPrime_eq_one hD4 h hi
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2n`: `ρ(1) + Σ_{j=1}^{n} ρ(p^(2j)) = 1 + 2n`
    have hs : ∑ j ∈ Finset.range n, rootCountMod D (p ^ (2 * (j + 1))) =
        ∑ _j ∈ Finset.range n, 2 := Finset.sum_congr rfl fun j _ => h2 _ (by omega)
    rw [idealCount_prime_pow_two_mul D hp, Finset.sum_range_succ', hs, Finset.sum_const,
      Finset.card_range, smul_eq_mul, Nat.mul_zero, rootCountMod_pow_zero]
    omega
  · -- `m = 2n + 1`: `Σ_{j=0}^{n} ρ(p^(2j+1)) = 2(n + 1)`
    have hs : ∑ j ∈ Finset.range (n + 1), rootCountMod D (p ^ (2 * j + 1)) =
        ∑ _j ∈ Finset.range (n + 1), 2 := Finset.sum_congr rfl fun j _ => h2 _ (by omega)
    rw [idealCount_prime_pow_two_mul_add_one D hp, hs, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    omega

/-- **Proposition 3.1.1, inert case.**  `D` fundamental, `(D/p) = −1`:
one ideal of norm `p^m` for even `m` (namely `(p)^{m/2}`), none for odd `m`. -/
theorem maximalIdealCount_inert [Fact p.Prime]
    (hD : IsFundamentalDiscriminant D) (h : kroneckerAtPrime D p = -1)
    (m : ℕ) :
    idealCount D (p ^ m) = if Even m then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hD4 : D % 4 = 0 ∨ D % 4 = 1 := emod_four_of_isFundamentalDiscriminant hD
  -- Step 4, inert row: `ρ(p^i) = 0` for every `i ≥ 1`
  have h0 : ∀ i, 1 ≤ i → rootCountMod D (p ^ i) = 0 := fun i hi =>
    rootCountMod_prime_pow_of_kroneckerAtPrime_eq_neg_one hD4 h hi
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2n`: `ρ(1) + 0 = 1`
    have hs : ∑ j ∈ Finset.range n, rootCountMod D (p ^ (2 * (j + 1))) = 0 :=
      Finset.sum_eq_zero fun j _ => h0 _ (by omega)
    rw [idealCount_prime_pow_two_mul D hp, Finset.sum_range_succ', hs, Nat.mul_zero,
      rootCountMod_pow_zero, if_pos (even_two_mul n)]
  · -- `m = 2n + 1`: every term vanishes
    have hs : ∑ j ∈ Finset.range (n + 1), rootCountMod D (p ^ (2 * j + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ => h0 _ (by omega)
    rw [idealCount_prime_pow_two_mul_add_one D hp, hs,
      if_neg (Nat.not_even_iff_odd.mpr ⟨n, rfl⟩)]

/-- **Proposition 3.1.1, ramified case.**  `D` fundamental, `(D/p) = 0`
(i.e. `p ∣ D`): exactly one ideal of norm `p^m`, namely `𝔭^m`. -/
theorem maximalIdealCount_ramified [Fact p.Prime]
    (hD : IsFundamentalDiscriminant D) (h : kroneckerAtPrime D p = 0)
    (m : ℕ) :
    idealCount D (p ^ m) = 1 := by
  have hp : p.Prime := Fact.out
  have hD4 : D % 4 = 0 ∨ D % 4 = 1 := emod_four_of_isFundamentalDiscriminant hD
  -- Step 4, ramified row: `ρ(p) = 1` and `ρ(p^i) = 0` for every `i ≥ 2`
  have h0 : ∀ i, 2 ≤ i → rootCountMod D (p ^ i) = 0 := fun i hi =>
    rootCountMod_prime_pow_of_kroneckerAtPrime_eq_zero hD h hi
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- `m = 2n`: `ρ(1) + 0 = 1`, all other exponents `2j` being `≥ 2`
    have hs : ∑ j ∈ Finset.range n, rootCountMod D (p ^ (2 * (j + 1))) = 0 :=
      Finset.sum_eq_zero fun j _ => h0 _ (by omega)
    rw [idealCount_prime_pow_two_mul D hp, Finset.sum_range_succ', hs, Nat.mul_zero,
      rootCountMod_pow_zero]
  · -- `m = 2n + 1`: `ρ(p) + 0 = 1`, all other exponents `2j + 1` being `≥ 3`
    have hs : ∑ j ∈ Finset.range n, rootCountMod D (p ^ (2 * (j + 1) + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ => h0 _ (by omega)
    rw [idealCount_prime_pow_two_mul_add_one D hp, Finset.sum_range_succ', hs, Nat.mul_zero,
      Nat.zero_add, pow_one, rootCountMod_prime_of_kroneckerAtPrime_eq_zero hD4 h]

end QuadraticOrder
