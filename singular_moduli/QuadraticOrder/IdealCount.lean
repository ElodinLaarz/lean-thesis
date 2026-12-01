import QuadraticOrder.CanonicalForm.Bijection
import QuadraticOrder.RootCounting.Order

/-!
# Theorem 3.1.2* — all ideals of norm `p^m` in `O_d`, `p ∣ f` (CORRECTED)

**Thesis.** Theorem 3.1.2 — **in the corrected, `p`-uniform form of
ERRATA E4**.  The thesis's separate five-case 2-adic display contains two
false cases (E1: 2-inert with `w ≥ 2`; E2: `D ≡ 4 (mod 8)` with `m` odd);
after correction the `p = 2` count coincides with the `p ≠ 2` formulas, so
this file states ONE statement per splitting type, valid for every `p ∣ f`.

**Do not "fix" these statements back toward the thesis text.**  Ground truth
is `ERRATA.md`; the numerical counterexamples live in
`Harness/Regression.lean` and will fail loudly if the statements drift.

**Human-readable companion.** `proofs/thm-3-1-2.md` — the full corrected
proof, including the boundary-regime analysis and the worked E1/E2 tables.

Notation: `w = v_p(f) = padicValNat p f`, `v = v_p(d/4) = valD4 d p`
(E6.8 convention), `ε = epsilonEven m` (`1` iff `m` even).  Geometric sums
are written `Σ_{i<k} p^i` to avoid division.

**This file states/proves:**

* `idealCount_prime_pow_eq_sum_range` — the reindexed summation formula
  `#{I : [O:I] = p^m} = Σ_{j ≤ ⌊m/2⌋} R(μ + 2j)`, `μ = m mod 2` (every prime)
* `idealCount_prime_pow_of_le`     — trivial branch `v ≥ m`: `Σ_{i≤⌊m/2⌋} p^i`
* `idealCount_prime_pow_ramified`  — `v < m`, `(D/p) = 0`:  `Σ_{i≤w} p^i`
* `idealCount_prime_pow_inert`     — `v < m`, `(D/p) = −1`: `Σ_{i<w+ε} p^i`
* `idealCount_prime_pow_split`     — `v < m`, `(D/p) = 1`:  `Σ_{i<w+ε} p^i + p^w(m+1−2w−ε)`

**Proof strategy** (WP-F), following the companion step by step.

* Step 1: the summation formula of Lemma 3.2.4
  (`idealCount_prime_pow_eq_sum_rootCount_of_prime`) is reindexed by
  `k = ⌈m/2⌉ + j`, so that the exponent `2k − m` becomes `μ + 2j` — companion
  (1.1), `idealCount_prime_pow_eq_sum_range`.
* Steps 2–5 live in `RootCounting/{CompleteSquare,ConductorValuation,Order}.lean`:
  completing the square, the valuation and unit part of the square class, the
  root-count table (Lemma T) and its `p`-uniform form (Corollary U).  The
  residual exponent of Lemma 3.2.6 is tracked there as `i − v`, NEVER `i`
  (ERRATA E3, the thesis's proof bug).
* Step 3: for `m ≤ v` every summand is `p^j` by table line T1.
* Step 6: for `v < m` the summand is `p^j` for `j < J` and a constant `c`
  beyond, with `(J, c) = (w + 1, 0)`, `(w + ε, 0)`, `(w + ε, 2p^w)` in the
  ramified, inert and split cases — companion (6.2), `sum_range_eq_geom_add` —
  the values being those of Corollary U.  The bounds `J ≤ ⌊m/2⌋ + 1` come from
  `v < m` and companion (4.2); `ℕ`-subtraction never truncates (companion
  (6.3)).

**Divergence from thesis.** The thesis sums over `k` with the threshold
`κ = (v + m)/2` and treats `p = 2` in a separate (partly false) display; the
proof here sums over `j` with the `p`-uniform table, so `p = 2` needs no
separate argument.  The companion tabulates the comparison.

**Status.** WP-F proved (no `sorry`).  Statements frozen by WP-0 against
ERRATA E4, unchanged.  Regression vectors: `Harness/Regression.lean`.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-! ### Step 1: the reindexed summation formula -/

/-- **The reindexed summation formula** (companion (1.1)), for every prime `p`
and every `d`: with `μ = m mod 2`, the number of ideals of `O_d` of index `p^m`
is `Σ_{j=0}^{⌊m/2⌋} R(μ + 2j)`, where `R(i)` is the number of roots of `g`
modulo `p^i`.  This is Lemma 3.2.4's formula with `k = ⌈m/2⌉ + j`. -/
theorem idealCount_prime_pow_eq_sum_range (d : ℤ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    idealCount d (p ^ m) =
      ∑ j ∈ Finset.range (m / 2 + 1), rootCountMod d (p ^ (m % 2 + 2 * j)) := by
  -- Lemma 3.2.4: the sum over `⌈m/2⌉ ≤ k ≤ m` of `R(2k − m)`.
  rw [idealCount_prime_pow_eq_sum_rootCount_of_prime d hp m,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  -- `k = ⌈m/2⌉ + j` with `0 ≤ j ≤ ⌊m/2⌋`, and `2k − m = μ + 2j`.
  have hlen : m + 1 - (m + 1) / 2 = m / 2 + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  omega

/-! ### Step 6: the shape of the sum -/

/-- Companion (6.2): if `R j = p^j` for `j < J` and `R j = c` for `J ≤ j < N`,
then `Σ_{j<N} R j = Σ_{j<J} p^j + (N − J)·c`. -/
private lemma sum_range_eq_geom_add {R : ℕ → ℕ} {p J N c : ℕ} (hJN : J ≤ N)
    (hlow : ∀ j < J, R j = p ^ j) (hhigh : ∀ j, J ≤ j → j < N → R j = c) :
    ∑ j ∈ Finset.range N, R j = ∑ j ∈ Finset.range J, p ^ j + (N - J) * c := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le hJN
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => hlow j (Finset.mem_range.mp hj)
  · rw [Finset.sum_congr rfl fun j hj => hhigh (J + j) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (Finset.mem_range.mp hj) J)]
    simp

/-- The thesis's parity flag is complementary to `m mod 2`: `ε + μ = 1`. -/
private lemma epsilonEven_add_mod_two (m : ℕ) : epsilonEven m + m % 2 = 1 := by
  unfold epsilonEven
  split_ifs with h <;> rw [Nat.even_iff] at h <;> omega

/-! ### Theorem 3.1.2* -/

/-- **Theorem 3.1.2*, trivial branch.**  For `m ≤ v = v_p(d/4)`:
`#{I : [O:I] = p^m} = 1 + p + ⋯ + p^{⌊m/2⌋}`.

(The thesis states this branch for `v ≥ m` and it is correct as stated; the
boundary `v = m` MUST stay in this branch — the split-case formula would
evaluate to a negative number there.  ERRATA E5 discussion.) -/
theorem idealCount_prime_pow_of_le [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (m : ℕ) (hm : m ≤ valD4 d p) :
    idealCount d (p ^ m) = ∑ i ∈ Finset.range (m / 2 + 1), p ^ i := by
  -- Companion Step 3: every index `μ + 2j ≤ m ≤ v`, so each summand is `p^j` (line T1).
  rw [idealCount_prime_pow_eq_sum_range d (Fact.out : p.Prime) m]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [rootCountMod_prime_pow_of_le_valD4 D f (i := m % 2 + 2 * j) (by omega)]
  congr 1
  omega

/-- **Theorem 3.1.2*, ramified case** (`p ∣ D`, i.e. `(D/p) = 0`), `v < m`:
`#{I : [O:I] = p^m} = 1 + p + ⋯ + p^{w}`.

Corrected: for `p = 2` this is the SAME formula (the thesis's
`D ≡ 4 (mod 8)`, `m` odd case claimed `2^w − 1`; false — ERRATA E2,
counterexample `d = −16`, `m = 3` has 3 ideals, not 1). -/
theorem idealCount_prime_pow_ramified [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (m : ℕ) (hv : valD4 d p < m) (hK : kroneckerAtPrime D p = 0) :
    idealCount d (p ^ m) = ∑ i ∈ Finset.range (padicValNat p f + 1), p ^ i := by
  -- Companion (6.1): `p` ramified gives `2w ≤ v < m`.
  have hvw := two_mul_padicValNat_le_valD4_of_ramified (d := d) (f := f) hK
  -- Companion Step 6, ramified: (6.2) with `J = w + 1` and `c = 0`.
  rw [idealCount_prime_pow_eq_sum_range d (Fact.out : p.Prime) m,
    sum_range_eq_geom_add (p := p) (J := padicValNat p f + 1) (N := m / 2 + 1) (c := 0)
      (by omega), mul_zero, add_zero]
  · -- `j ≤ w`: the summand is `p^j`, by (U0) if `μ + 2j ≤ 2w`, by (U1) if `μ + 2j = 2w + 1`.
    intro j hj
    rcases Nat.lt_or_ge (2 * padicValNat p f) (m % 2 + 2 * j) with h | h
    · have hjw : j = padicValNat p f := by omega
      have he : m % 2 + 2 * j = 2 * padicValNat p f + 1 := by omega
      rw [he, rootCountMod_prime_pow_two_mul_add_one_of_ramified hK, hjw]
    · rw [rootCountMod_prime_pow_of_le_two_mul D h]
      congr 1
      omega
  · -- `j ≥ w + 1`: `μ + 2j ≥ 2w + 2` and the summand vanishes, by (U1).
    intro j hj _
    exact rootCountMod_prime_pow_eq_zero_of_ramified (f := f) hK (by omega)

/-- **Theorem 3.1.2*, inert case** (`(D/p) = −1`), `v < m`:
`#{I : [O:I] = p^m} = 1 + p + ⋯ + p^{w+ε−1}`  (`ε = 1` iff `m` even).

Corrected: valid for ALL `w ≥ 1` including `p = 2` (the thesis claimed
`2^{w−1+ε} − 1` for `w ≠ 1`; false — ERRATA E1, counterexamples `d = −48`,
`m = 3, 4` and `d = −192`, `m = 5`). -/
theorem idealCount_prime_pow_inert [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (m : ℕ) (hv : valD4 d p < m) (hK : kroneckerAtPrime D p = -1) :
    idealCount d (p ^ m) =
      ∑ i ∈ Finset.range (padicValNat p f + epsilonEven m), p ^ i := by
  -- Companion (6.1): `2w − 2 ≤ v < m`; and `ε + μ = 1`.
  have hvw := two_mul_padicValNat_le_valD4_add_two (d := d) (f := f) (p := p) D
  have hε := epsilonEven_add_mod_two m
  -- Companion Step 6, inert: (6.2) with `J = w + ε` and `c = 0`.
  rw [idealCount_prime_pow_eq_sum_range d (Fact.out : p.Prime) m,
    sum_range_eq_geom_add (p := p) (J := padicValNat p f + epsilonEven m) (N := m / 2 + 1)
      (c := 0) (by omega), mul_zero, add_zero]
  · -- `j < w + ε`: `μ + 2j ≤ 2w` and the summand is `p^j`, by (U0).
    intro j hj
    rw [rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := m % 2 + 2 * j) (by omega)]
    congr 1
    omega
  · -- `j ≥ w + ε`: `μ + 2j > 2w` and the summand vanishes, by (U2).
    intro j hj _
    exact rootCountMod_prime_pow_eq_zero_of_inert (f := f) hK (by omega)

/-- **Theorem 3.1.2*, split case** (`(D/p) = 1`), `v < m`:
`#{I : [O:I] = p^m} = (1 + p + ⋯ + p^{w+ε−1}) + p^w·(m + 1 − 2w − ε)`.

In the regime `v < m` one has `m ≥ 2w − 1` (and `m ≥ 2w + 1` unless `p = 2`,
where `v = 2w − 2`), and `m + 1 − 2w − ε = 2·(⌊m/2⌋ + 1 − w − ε)`, so the
`ℕ`-subtraction `m + 1 − 2w − ε` never truncates; it is `0` at `m = 2w − 1` and
`m = 2w`, which occur only for `p = 2` (companion (6.1), (6.3)). -/
theorem idealCount_prime_pow_split [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (m : ℕ) (hv : valD4 d p < m) (hK : kroneckerAtPrime D p = 1) :
    idealCount d (p ^ m) =
      ∑ i ∈ Finset.range (padicValNat p f + epsilonEven m), p ^ i
        + p ^ padicValNat p f * (m + 1 - 2 * padicValNat p f - epsilonEven m) := by
  -- Companion (6.1): `2w − 2 ≤ v < m`; and `ε + μ = 1`.
  have hvw := two_mul_padicValNat_le_valD4_add_two (d := d) (f := f) (p := p) D
  have hε := epsilonEven_add_mod_two m
  -- Companion Step 6, split: (6.2) with `J = w + ε` and `c = 2p^w`.
  rw [idealCount_prime_pow_eq_sum_range d (Fact.out : p.Prime) m,
    sum_range_eq_geom_add (p := p) (J := padicValNat p f + epsilonEven m) (N := m / 2 + 1)
      (c := 2 * p ^ padicValNat p f) (by omega)]
  · -- Companion (6.3): the number `T` of tail terms satisfies `2T = m + 1 − 2w − ε`,
    -- with no truncation in `ℕ`.
    have hT : 2 * (m / 2 + 1 - (padicValNat p f + epsilonEven m)) =
        m + 1 - 2 * padicValNat p f - epsilonEven m := by omega
    rw [← hT]
    ring
  · -- `j < w + ε`: `μ + 2j ≤ 2w` and the summand is `p^j`, by (U0).
    intro j hj
    rw [rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := m % 2 + 2 * j) (by omega)]
    congr 1
    omega
  · -- `j ≥ w + ε`: `μ + 2j > 2w` and the summand is `2p^w`, by (U3).
    intro j hj _
    exact rootCountMod_prime_pow_of_split (f := f) hK (by omega)

end QuadraticOrder
