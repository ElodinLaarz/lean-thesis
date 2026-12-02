import QuadraticOrder.InvertibleCount.Uniform

/-!
# Corollary 3.1.3* — invertible ideals of norm `p^m` (CORRECTED)

**Thesis.** Corollary 3.1.3 — **in the corrected regime of ERRATA E5**, with
the two statement repairs of E6.1: the count is of INVERTIBLE (locally
principal) ideals — the thesis display omits the word — and the inert/odd
case (count `0`) is included.

The corrected regime (E5): the trivial branch applies iff `m < v` OR
(`m = v` and `v = 2w − 2`, i.e. `p = 2` with `D` odd); the case branch applies
iff `m > v` OR (`m = v ≥ 2w`, i.e. `p` odd or `4 ∣ D`).  The thesis's regime
(`>` / `≤`) is FALSE for `p = 2`, `D` odd: at `d = −112`, `m = 2` its split
formula yields `−2`.  The corrected regime also makes `m = 0` come out right
(count `1`) without a separate hypothesis.

**Do not harmonize the regime conditions with Theorem 3.1.2*'s** — the
asymmetry is forced; see ERRATA E5 and `proofs/cor-3-1-3.md`.

**Human-readable companion.** `proofs/cor-3-1-3.md`.

**This file states/proves:**

* `valD4_le_two_mul_add_one`, `kroneckerAtPrime_eq_zero_of_two_mul_lt_valD4` —
  (V3): `v ≤ 2w + 1`, and `v > 2w` only if `p` is ramified
* `invertibleIdealCount_prime_pow_trivial` — trivial branch:
  `p^{m/2}` (even `m`) or `0`
* `invertibleIdealCount_prime_pow_ramified` — case branch, `(D/p) = 0`: `p^w`
* `invertibleIdealCount_prime_pow_inert` — case branch, `(D/p) = −1`:
  `p^w + p^{w−1}` (even `m`) or `0`
* `invertibleIdealCount_prime_pow_split` — case branch, `(D/p) = 1`:
  `(p^w − p^{w−1})(m+1−2w)`

**Proof strategy** (WP-G), following the companion step by step.

* Step 1 — the invertibility criterion for normal-form ideals
  (`CanonicalForm/Invertible.lean`; route R3 of `WORKPLAN.md`): for
  `s = 2k − m ≥ 1`, `(p^k, p^{m−k}(τ − A))` is invertible iff
  `p^{s+1} ∤ g(A)`.  No localization: Lemmas 3.2.2, 3.2.7, 3.2.8 and
  `isInvertibleIdeal_iff_isLocallyPrincipal` are not used.
* Step 2 — the invertible summation formula
  `#{I invertible} = Σ_j E_{μ+2j}` (`InvertibleCount/Summation.lean`).
* Step 3 — Lemma L, `p·E_s + R(s+1) = p·R(s)` (`InvertibleCount/RootLift.lean`).
* Step 4 — the table of `E_s` from the `p`-uniform root counts
  (`InvertibleCount/Levels.lean`).
* Step 5 — Proposition P, the four sums against the threshold `m = 2w`
  (`InvertibleCount/Uniform.lean`).
* Step 6 — this file: the regimes of the statement, phrased with
  `v = valD4 d p`, are translated to the threshold `2w` with (V1) `2w ≤ v + 2`,
  (V2) `2w ≤ v` for ramified `p` (`RootCounting/ConductorValuation.lean`) and
  (V3).  In the case regime with `p` inert or split one can have `m = 2w − 1`
  (only for `p = 2`, `D` odd); then `m` is odd, the count is `0` by (P0), and
  both formulas give `0` — the `ℕ`-subtraction `m + 1 − 2w` is exactly `0`.

**Divergence from thesis.** The thesis proves the criterion by localization
and sums over `k` in the regimes `m ≶ v`, separately for `p = 2`; here the
criterion is elementary and the sums are `p`-uniform (companion, Remarks 1–3).

**Status.** WP-G proved (no `sorry`).  Statements frozen by WP-0 against
ERRATA E5, unchanged.  Regression vectors: `Harness/Regression.lean`.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-! ### Step 6: the valuation `v` against the threshold `2w` -/

/-- **(V3), first half.**  In every case `v_p(d/4) ≤ 2w + 1` (Lemma E of
`proofs/thm-3-1-2.md`: `v ∈ {2w − 2, 2w, 2w + 1}`).  (`D` is explicit: the
statement does not mention it.) -/
theorem valD4_le_two_mul_add_one (D : ℤ) [Fact p.Prime] [ConductorPrimeSetup d D f p] :
    valD4 d p ≤ 2 * padicValNat p f + 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rcases (ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)).emod_eight_cases
      with h | h | h
    · rw [valD4_two_of_odd (d := d) (f := f) h]; omega
    · rw [valD4_two_of_four_mod_eight (d := d) (f := f) h]; omega
    · rw [valD4_two_of_zero_mod_eight (d := d) (f := f) h]
  · by_cases hD : (p : ℤ) ∣ D
    · rw [valD4_of_ne_two_of_dvd (d := d) (f := f) hp2 hD]
    · rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD]; omega

/-- **(V3), second half.**  If `v_p(d/4) > 2w`, then `p` is ramified (splitting
symbol `0`): `v = 2w + 1` occurs only for `p ∣ D` odd, or `p = 2` with
`8 ∣ D`. -/
theorem kroneckerAtPrime_eq_zero_of_two_mul_lt_valD4 [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (h : 2 * padicValNat p f < valD4 d p) :
    kroneckerAtPrime D p = 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hfund := ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)
    rcases hfund.emod_eight_cases with h' | h' | h'
    · rw [valD4_two_of_odd (d := d) (f := f) h'] at h; omega
    · rw [valD4_two_of_four_mod_eight (d := d) (f := f) h'] at h; omega
    · exact (kroneckerAtPrime_two_eq_zero_iff hfund).mpr (by omega)
  · by_cases hD : (p : ℤ) ∣ D
    · exact (kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mpr hD
    · rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD] at h; omega

/-! ### Corollary 3.1.3* -/

/-- **Corollary 3.1.3*, trivial branch** (corrected regime, ERRATA E5):
if `m < v`, or `m = v` with `v = 2w − 2` (the `p = 2`, `D` odd boundary),
then the invertible ideals of index `p^m` number `p^{m/2}` for even `m` and
`0` for odd `m`.  At `m = 0` this gives `1`, fixing the thesis's `m = 0`
corner bug. -/
theorem invertibleIdealCount_prime_pow_trivial [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (m : ℕ)
    (hreg : m < valD4 d p ∨
      (m = valD4 d p ∧ valD4 d p = 2 * padicValNat p f - 2)) :
    invertibleIdealCount d (p ^ m) = if Even m then p ^ (m / 2) else 0 := by
  -- Companion Step 6, trivial regime.  If `m < 2w` this is (P0).
  rcases Nat.lt_or_ge m (2 * padicValNat p f) with hlt | hge
  · exact invertibleIdealCount_prime_pow_of_lt_two_mul D hlt
  · -- Otherwise `2w ≤ m < v ≤ 2w + 1` (the alternative `m = v = 2w − 2` is excluded),
    -- so `m = 2w`, `v = 2w + 1`, `p` is ramified by (V3), and (P1) gives `p^w = p^{m/2}`.
    have hv3 := valD4_le_two_mul_add_one (d := d) (f := f) (p := p) D
    have hw := ConductorPrimeSetup.padicValNat_pos d D f p
    have hK := kroneckerAtPrime_eq_zero_of_two_mul_lt_valD4 (d := d) (D := D) (f := f) (p := p)
      (by omega)
    obtain rfl : m = 2 * padicValNat p f := by omega
    rw [invertibleIdealCount_prime_pow_of_ramified hK le_rfl, if_pos (even_two_mul _),
      show 2 * padicValNat p f / 2 = padicValNat p f by omega]

/-- **Corollary 3.1.3*, ramified case** (corrected regime): if `m > v`, or
`m = v ≥ 2w`, and `(D/p) = 0`, the invertible count is `p^w` — for BOTH
parities of `m` (the thesis's total in the `D ≡ 4 (mod 8)`, `m` odd case was
smaller than this invertible count; the internal contradiction of ERRATA E2). -/
theorem invertibleIdealCount_prime_pow_ramified [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (m : ℕ)
    (hreg : valD4 d p < m ∨
      (m = valD4 d p ∧ 2 * padicValNat p f ≤ valD4 d p))
    (hK : kroneckerAtPrime D p = 0) :
    invertibleIdealCount d (p ^ m) = p ^ padicValNat p f := by
  -- Companion Step 6, ramified: (V2) gives `2w ≤ v ≤ m`, and (P1) applies.
  have hvw := two_mul_padicValNat_le_valD4_of_ramified (d := d) (f := f) hK
  exact invertibleIdealCount_prime_pow_of_ramified hK (by omega)

/-- **Corollary 3.1.3*, inert case** (corrected regime): count
`p^w + p^{w−1}` for even `m`, `0` for odd `m` (the odd case is missing from
the thesis display; ERRATA E6.1). -/
theorem invertibleIdealCount_prime_pow_inert [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (m : ℕ)
    (hreg : valD4 d p < m ∨
      (m = valD4 d p ∧ 2 * padicValNat p f ≤ valD4 d p))
    (hK : kroneckerAtPrime D p = -1) :
    invertibleIdealCount d (p ^ m) =
      if Even m then p ^ padicValNat p f + p ^ (padicValNat p f - 1) else 0 := by
  -- Companion Step 6, inert: (V1) gives `m ≥ 2w − 1`.
  have hvw := two_mul_padicValNat_le_valD4_add_two (d := d) (f := f) (p := p) D
  rcases Nat.lt_or_ge m (2 * padicValNat p f) with hlt | hge
  · -- `m = 2w − 1` is odd and `< 2w`: the count is `0` by (P0), as the formula says
    have hodd : ¬ Even m := by rw [Nat.even_iff]; omega
    rw [invertibleIdealCount_prime_pow_of_lt_two_mul D hlt, if_neg hodd, if_neg hodd]
  · exact invertibleIdealCount_prime_pow_of_inert hK hge

/-- **Corollary 3.1.3*, split case** (corrected regime): count
`(p^w − p^{w−1})·(m + 1 − 2w)`.  Regression anchor: `d = −112`, `m = 2` gives
`2` — the thesis's regime placed this datum in the case branch where the
formula evaluates to `−2` (ERRATA E5). -/
theorem invertibleIdealCount_prime_pow_split [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (m : ℕ)
    (hreg : valD4 d p < m ∨
      (m = valD4 d p ∧ 2 * padicValNat p f ≤ valD4 d p))
    (hK : kroneckerAtPrime D p = 1) :
    invertibleIdealCount d (p ^ m) =
      (p ^ padicValNat p f - p ^ (padicValNat p f - 1)) *
        (m + 1 - 2 * padicValNat p f) := by
  -- Companion Step 6, split: (V1) gives `m ≥ 2w − 1`.
  have hvw := two_mul_padicValNat_le_valD4_add_two (d := d) (f := f) (p := p) D
  rcases Nat.lt_or_ge m (2 * padicValNat p f) with hlt | hge
  · -- `m = 2w − 1` is odd and `< 2w`: the count is `0` by (P0), and `m + 1 − 2w = 0`
    have hodd : ¬ Even m := by rw [Nat.even_iff]; omega
    have hm : m + 1 - 2 * padicValNat p f = 0 := by omega
    rw [invertibleIdealCount_prime_pow_of_lt_two_mul D hlt, if_neg hodd, hm, mul_zero]
  · exact invertibleIdealCount_prime_pow_of_split hK hge

end QuadraticOrder
