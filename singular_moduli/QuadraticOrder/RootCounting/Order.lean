import QuadraticOrder.RootCounting.CompleteSquare
import QuadraticOrder.RootCounting.ConductorValuation
import QuadraticOrder.RootCounting.TwoPower

/-!
# The root-count table for `g` modulo `p^i`, `p ∣ f`

**Thesis.** §3.3, proof of Theorem 3.1.2 (pp. 18–21): the number of roots of
`g(x) = x² − d·x + (d² − d)/4` modulo `p^i` for a prime `p` dividing the
conductor — in the CORRECTED form of ERRATA E1–E3.  The thesis evaluates these
counts inline and, for `p = 2`, tests the residue conditions of Lemma 3.2.6
against `i` instead of `i − v` (E3); the lines T5 and T7 below are exactly the
terms it lost.

**Human-readable companion.** `proofs/thm-3-1-2.md`, Steps 2–5: (2.3)–(2.4),
Lemma T (the table) and Corollary U (its `p`-uniform form).

**This file states/proves**, with `v = valD4 d p`, `w = padicValNat p f` and
`R(i) = rootCountMod d (p ^ i)`:

* `exists_rootCountMod_eq_cardSqrts_pow_valD4_mul` — (2.3)–(2.4):
  `R(i) = #{y mod p^i : y² ≡ p^v·u₀}` for a fixed `u₀` prime to `p`
* the table, Lemma T:
  * T1 `rootCountMod_prime_pow_of_le_valD4` — `i ≤ v`: `p^⌊i/2⌋`
  * T2 `rootCountMod_prime_pow_eq_zero_of_odd_valD4` — `i > v`, `v` odd: `0`
  * T3 `rootCountMod_prime_pow_eq_zero_of_ne_two_of_inert` — `p` odd inert: `0`
  * T4 `rootCountMod_prime_pow_of_ne_two_of_split` — `p` odd split: `2p^w`
  * T5 `rootCountMod_two_pow_valD4_add_one_of_four_mod_eight` — `p = 2`,
    `D ≡ 4 (8)`, `i = v + 1`: `2^w` (the ERRATA E2 term)
  * T6 `rootCountMod_two_pow_eq_zero_of_four_mod_eight` — `i ≥ v + 2`: `0`
  * T7 `rootCountMod_two_pow_valD4_add_one_of_odd`,
    `rootCountMod_two_pow_valD4_add_two_of_odd` — `p = 2`, `D` odd,
    `i = v + 1`, `v + 2`: `2^{w−1}`, `2^w` (the ERRATA E1 terms)
  * T8 `rootCountMod_two_pow_eq_zero_of_five_mod_eight` — `D ≡ 5 (8)`,
    `i ≥ v + 3`: `0`
  * T9 `rootCountMod_two_pow_of_one_mod_eight` — `D ≡ 1 (8)`, `i ≥ v + 3`:
    `2^{w+1}`
* the `p`-uniform form, Corollary U:
  * U0 `rootCountMod_prime_pow_of_le_two_mul` — `i ≤ 2w`: `p^⌊i/2⌋`
  * U1 `rootCountMod_prime_pow_two_mul_add_one_of_ramified` (`R(2w+1) = p^w`),
    `rootCountMod_prime_pow_eq_zero_of_ramified` (`i ≥ 2w + 2`: `0`)
  * U2 `rootCountMod_prime_pow_eq_zero_of_inert` — `i > 2w`: `0`
  * U3 `rootCountMod_prime_pow_of_split` — `i > 2w`: `2p^w`

**Proof strategy.** As in the companion.  Completing the square
(`RootCounting/CompleteSquare.lean`) turns `R(i)` into a square-root count of
the square class `q` (`d` for odd `p`, `d/4` for `p = 2`); Lemma E
(`RootCounting/ConductorValuation.lean`) writes `q = p^v·u` and describes `u`;
Lemma 3.2.6 (`cardSqrts_zero`, `cardSqrts_odd_val_eq_zero`,
`cardSqrts_prime_pow_even_val`, `cardSqrts_two_pow_even_val`) evaluates the
count.  For `p = 2` the lemma is applied with `r = v/2`, so its residual
exponent is `i − v` — never `i`.  Corollary U is read off the table case by
case through Lemma E.

**Divergence from thesis.** The thesis has no table: it sums directly, and its
`p = 2` sums are wrong (ERRATA E1, E2).  Corollary U has no counterpart in the
thesis; it is ERRATA E4 at the level of root counts.  Arguments `D` and `f` are
explicit in the statements that do not mention them.

**Status.** WP-F (F2) proved.  New general lemmas; no frozen statement lives in
this file.  Regression rows: `Harness/Regression.lean`, one block per line.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-! ### Step 2 of the companion: `R(i)` as a square-root count -/

/-- Companion (2.3)–(2.4): there is an integer `u₀` prime to `p` such that, for
every `i`, the number of roots of `g` modulo `p^i` is the number of square
roots of `p^v·u₀` modulo `p^i`, `v = v_p(d/4)`.  (`p^v·u₀` is `d` for odd `p`
and `d/4` for `p = 2`.) -/
theorem exists_rootCountMod_eq_cardSqrts_pow_valD4_mul (D : ℤ) (f : ℕ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ ∀ i : ℕ, rootCountMod d (p ^ i) =
      cardSqrts (p ^ i) (((p : ℤ) ^ valD4 d p * u : ℤ) : ZMod (p ^ i)) := by
  have hd0 : d ≠ 0 := (ConductorPrimeSetup.d_neg (d := d) (D := D) (f := f) (p := p)).ne
  rcases eq_or_ne p 2 with rfl | hp2
  · -- `p = 2`: `4 ∣ d`, the square class is `d/4` (Lemma D (ii)).
    have h4 := ConductorPrimeSetup.four_dvd_of_two d D f
    obtain ⟨u, hu, hu2⟩ := exists_div_four_eq_pow_valD4_mul h4 hd0
    refine ⟨u, by simpa using hu2, fun i => ?_⟩
    rw [rootCountMod_two_pow_eq_cardSqrts h4 i, hu]
    simp
  · -- `p` odd: the square class is `d` (Lemma D (i)).
    obtain ⟨u, hu, hpu⟩ := exists_eq_pow_valD4_mul_of_ne_two hp2 hd0
    refine ⟨u, hpu, fun i => ?_⟩
    rw [rootCountMod_prime_pow_eq_cardSqrts (ConductorPrimeSetup.emod_four d D f p) p hp2 i,
      ← hu]

/-! ### Lemma T: lines T1 and T2 (every prime) -/

/-- **Table line T1.**  For `i ≤ v = v_p(d/4)` the square class vanishes modulo
`p^i`, so `g` has `p^⌊i/2⌋` roots modulo `p^i` (companion (3.1)). -/
theorem rootCountMod_prime_pow_of_le_valD4 (D : ℤ) (f : ℕ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] {i : ℕ} (hi : i ≤ valD4 d p) :
    rootCountMod d (p ^ i) = p ^ (i / 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- `i = 0`: the zero ring has one element, a root.
    simpa using rootCountMod_one d
  obtain ⟨u, -, hu⟩ := exists_rootCountMod_eq_cardSqrts_pow_valD4_mul (d := d) (p := p) D f
  -- `p^i ∣ p^v·u₀`, so the class is `0`; Lemma 3.2.6 (iii).
  have h0 : (((p : ℤ) ^ valD4 d p * u : ℤ) : ZMod (p ^ i)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ hi) u
  rw [hu i, h0]
  exact cardSqrts_zero p i hi0

/-- **Table line T2.**  If `v = v_p(d/4)` is odd and `i > v`, then `g` has no
root modulo `p^i`: a square has even valuation (Lemma 3.2.6 (ii)). -/
theorem rootCountMod_prime_pow_eq_zero_of_odd_valD4 (D : ℤ) (f : ℕ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (hv : Odd (valD4 d p)) {i : ℕ} (hi : valD4 d p < i) :
    rootCountMod d (p ^ i) = 0 := by
  obtain ⟨u, hpu, hu⟩ := exists_rootCountMod_eq_cardSqrts_pow_valD4_mul (d := d) (p := p) D f
  obtain ⟨r, hr⟩ := hv
  rw [hu i, hr]
  exact cardSqrts_odd_val_eq_zero p i r u (by omega) hpu

/-! ### Lemma T: lines T3 and T4 (`p` odd, `p ∤ D`; case (E1)) -/

/-- Case (E1): for `p` odd with `p ∤ D` and `i > v = 2w`, the root count is
`2p^w` or `0` according to the Legendre symbol `(D/p)` (Lemma 3.2.6 (i) with
`r = w`). -/
private lemma rootCountMod_prime_pow_of_ne_two_of_not_dvd [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (hp2 : p ≠ 2) (hD : ¬ (p : ℤ) ∣ D) {i : ℕ}
    (hi : valD4 d p < i) :
    rootCountMod d (p ^ i) = if legendreSym p D = 1 then 2 * p ^ padicValNat p f else 0 := by
  obtain ⟨u, hu, hpu, hleg⟩ := exists_eq_pow_mul_of_not_dvd (d := d) (f := f) hD
  rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD] at hi
  have h := cardSqrts_prime_pow_even_val p hp2 i (padicValNat p f) u hi hpu
  rw [← hu, hleg] at h
  rw [rootCountMod_prime_pow_eq_cardSqrts (ConductorPrimeSetup.emod_four d D f p) p hp2 i, h]

/-- **Table line T3.**  For `p` odd and inert (`(D/p) = −1`), `g` has no root
modulo `p^i` once `i > v`.  (`f` is explicit: the statement does not mention
it.) -/
theorem rootCountMod_prime_pow_eq_zero_of_ne_two_of_inert (f : ℕ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (hp2 : p ≠ 2) (hK : kroneckerAtPrime D p = -1) {i : ℕ}
    (hi : valD4 d p < i) : rootCountMod d (p ^ i) = 0 := by
  have hD : ¬ (p : ℤ) ∣ D := fun h => by
    rw [(kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mpr h] at hK
    norm_num at hK
  rw [kroneckerAtPrime_of_ne_two hp2] at hK
  rw [rootCountMod_prime_pow_of_ne_two_of_not_dvd (f := f) hp2 hD hi, if_neg (by omega)]

/-- **Table line T4.**  For `p` odd and split (`(D/p) = 1`), `g` has `2p^w`
roots modulo `p^i` for every `i > v`. -/
theorem rootCountMod_prime_pow_of_ne_two_of_split [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hp2 : p ≠ 2) (hK : kroneckerAtPrime D p = 1) {i : ℕ} (hi : valD4 d p < i) :
    rootCountMod d (p ^ i) = 2 * p ^ padicValNat p f := by
  have hD : ¬ (p : ℤ) ∣ D := fun h => by
    rw [(kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mpr h] at hK
    norm_num at hK
  rw [kroneckerAtPrime_of_ne_two hp2] at hK
  rw [rootCountMod_prime_pow_of_ne_two_of_not_dvd (f := f) hp2 hD hi, if_pos hK]

/-! ### Lemma T: lines T5–T9 (`p = 2`)

Lemma 3.2.6 is applied with `r = v/2`, so the residual exponent is `i − v`
(ERRATA E3). -/

/-- Lemma 3.2.6 (i) for `p = 2`, transported to the roots of `g`: if `4 ∣ d`
and `d/4 = 2^{2r}·u` with `u` odd, then for `i > 2r` the root count modulo
`2^i` is governed by the residual exponent `i − 2r`. -/
private lemma rootCountMod_two_pow_of_div_four_eq (h4 : (4 : ℤ) ∣ d) {r : ℕ} {u : ℤ}
    (hd : d / 4 = 2 ^ (2 * r) * u) (hu : ¬ (2 : ℤ) ∣ u) {i : ℕ} (hi : 2 * r < i) :
    rootCountMod d (2 ^ i) =
      if i - 2 * r = 1 then 2 ^ r
      else if i - 2 * r = 2 then (if u % 4 = 1 then 2 ^ (r + 1) else 0)
      else (if u % 8 = 1 then 2 ^ (r + 2) else 0) := by
  rw [rootCountMod_two_pow_eq_cardSqrts h4 i, hd]
  exact cardSqrts_two_pow_even_val i r u hi hu

/-- Case (E4), `p = 2`, `D ≡ 4 (mod 8)`: beyond `v = 2w` only the exponent
`i = v + 1` carries roots, because the unit part is `≡ 3 (mod 4)`. -/
private lemma rootCountMod_two_pow_of_four_mod_eight [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 4) {i : ℕ} (hi : valD4 d 2 < i) :
    rootCountMod d (2 ^ i) = if i = valD4 d 2 + 1 then 2 ^ padicValNat 2 f else 0 := by
  obtain ⟨u, hu, hu4⟩ := exists_div_four_eq_pow_mul_of_four_mod_eight (d := d) (f := f) hD
  rw [valD4_two_of_four_mod_eight (d := d) (f := f) hD] at hi ⊢
  rw [rootCountMod_two_pow_of_div_four_eq (ConductorPrimeSetup.four_dvd_of_two d D f) hu
    (by omega) hi]
  split_ifs <;> first | rfl | omega

/-- **Table line T5** (the ERRATA E2 term).  For `p = 2` and `D ≡ 4 (mod 8)`,
`g` has `2^w` roots modulo `2^{v+1}`. -/
theorem rootCountMod_two_pow_valD4_add_one_of_four_mod_eight [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 4) : rootCountMod d (2 ^ (valD4 d 2 + 1)) = 2 ^ padicValNat 2 f := by
  rw [rootCountMod_two_pow_of_four_mod_eight (f := f) hD (Nat.lt_succ_self _), if_pos rfl]

/-- **Table line T6.**  For `p = 2` and `D ≡ 4 (mod 8)`, `g` has no root modulo
`2^i` for `i ≥ v + 2`.  (`f` is explicit: the statement does not mention it.) -/
theorem rootCountMod_two_pow_eq_zero_of_four_mod_eight (f : ℕ) [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 4) {i : ℕ} (hi : valD4 d 2 + 2 ≤ i) : rootCountMod d (2 ^ i) = 0 := by
  have hne : i ≠ valD4 d 2 + 1 := by omega
  rw [rootCountMod_two_pow_of_four_mod_eight (f := f) hD (by omega), if_neg hne]

/-- Case (E3), `p = 2`, `D` odd: beyond `v = 2w − 2` the root count is
`2^{w−1}` at `i = v + 1`, `2^w` at `i = v + 2` (the unit part is `≡ 1 mod 4`),
and `2^{w+1}` or `0` from `i = v + 3` on, according as `D ≡ 1` or `5 (mod 8)`. -/
private lemma rootCountMod_two_pow_of_odd [ConductorPrimeSetup d D f 2] (hD : D % 2 = 1)
    {i : ℕ} (hi : valD4 d 2 < i) :
    rootCountMod d (2 ^ i) =
      if i = valD4 d 2 + 1 then 2 ^ (padicValNat 2 f - 1)
      else if i = valD4 d 2 + 2 then 2 ^ padicValNat 2 f
      else if D % 8 = 1 then 2 ^ (padicValNat 2 f + 1) else 0 := by
  obtain ⟨u, hu, hu8⟩ := exists_div_four_eq_pow_mul (d := d) (D := D) (f := f)
  -- A fundamental odd `D` is `≡ 1 (mod 4)`, hence so is `u ≡ D (mod 8)`.
  have hD4 : D % 4 = 1 := by
    rcases (ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)).emod_four with h | h <;>
      omega
  rw [valD4_two_of_odd (d := d) (f := f) hD] at hi ⊢
  obtain ⟨w, hw⟩ :=
    Nat.exists_eq_add_one_of_ne_zero (ConductorPrimeSetup.padicValNat_pos d D f 2).ne'
  rw [hw] at hi hu ⊢
  simp only [Nat.add_sub_cancel] at hu
  rw [rootCountMod_two_pow_of_div_four_eq (ConductorPrimeSetup.four_dvd_of_two d D f) hu
    (by omega) (by omega)]
  split_ifs <;> first | rfl | omega

/-- **Table line T7, first half** (an ERRATA E1 term).  For `p = 2` and `D`
odd, `g` has `2^{w−1}` roots modulo `2^{v+1}`. -/
theorem rootCountMod_two_pow_valD4_add_one_of_odd [ConductorPrimeSetup d D f 2]
    (hD : D % 2 = 1) : rootCountMod d (2 ^ (valD4 d 2 + 1)) = 2 ^ (padicValNat 2 f - 1) := by
  rw [rootCountMod_two_pow_of_odd (D := D) (f := f) hD (Nat.lt_succ_self _), if_pos rfl]

/-- **Table line T7, second half** (an ERRATA E1 term).  For `p = 2` and `D`
odd, `g` has `2^w` roots modulo `2^{v+2}`. -/
theorem rootCountMod_two_pow_valD4_add_two_of_odd [ConductorPrimeSetup d D f 2]
    (hD : D % 2 = 1) : rootCountMod d (2 ^ (valD4 d 2 + 2)) = 2 ^ padicValNat 2 f := by
  have hne : valD4 d 2 + 2 ≠ valD4 d 2 + 1 := by omega
  rw [rootCountMod_two_pow_of_odd (D := D) (f := f) hD (by omega), if_neg hne, if_pos rfl]

/-- **Table line T8.**  For `p = 2` and `D ≡ 5 (mod 8)` (`2` inert), `g` has no
root modulo `2^i` for `i ≥ v + 3`.  (`f` is explicit: the statement does not
mention it.) -/
theorem rootCountMod_two_pow_eq_zero_of_five_mod_eight (f : ℕ) [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 5) {i : ℕ} (hi : valD4 d 2 + 3 ≤ i) : rootCountMod d (2 ^ i) = 0 := by
  have h1 : i ≠ valD4 d 2 + 1 := by omega
  have h2 : i ≠ valD4 d 2 + 2 := by omega
  have h8 : D % 8 ≠ 1 := by omega
  rw [rootCountMod_two_pow_of_odd (D := D) (f := f) (by omega) (by omega), if_neg h1, if_neg h2,
    if_neg h8]

/-- **Table line T9.**  For `p = 2` and `D ≡ 1 (mod 8)` (`2` split), `g` has
`2^{w+1}` roots modulo `2^i` for every `i ≥ v + 3`. -/
theorem rootCountMod_two_pow_of_one_mod_eight [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 1) {i : ℕ} (hi : valD4 d 2 + 3 ≤ i) :
    rootCountMod d (2 ^ i) = 2 ^ (padicValNat 2 f + 1) := by
  have h1 : i ≠ valD4 d 2 + 1 := by omega
  have h2 : i ≠ valD4 d 2 + 2 := by omega
  rw [rootCountMod_two_pow_of_odd (D := D) (f := f) (by omega) (by omega), if_neg h1, if_neg h2,
    if_pos hD]

/-! ### Corollary U: the `p`-uniform form

Substituting the values of `v` from Lemma E removes `v` from the table; the
result is the same for `p = 2` and for `p` odd (ERRATA E4). -/

/-- **Corollary U, (U0).**  For every `i ≤ 2w`, `g` has `p^⌊i/2⌋` roots modulo
`p^i` — whatever the splitting of `p`.  (`D` is explicit: the statement does
not mention it.) -/
theorem rootCountMod_prime_pow_of_le_two_mul (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] {i : ℕ} (hi : i ≤ 2 * padicValNat p f) :
    rootCountMod d (p ^ i) = p ^ (i / 2) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rcases (ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)).emod_eight_cases
      with h | h | h
    · -- (E3): `v = 2w − 2`; lines T1 and T7.
      have hv := valD4_two_of_odd (d := d) (f := f) h
      have hw := ConductorPrimeSetup.padicValNat_pos d D f 2
      rcases Nat.lt_or_ge (valD4 d 2) i with hlt | hle
      · have hi' : i = valD4 d 2 + 1 ∨ i = valD4 d 2 + 2 := by omega
        rcases hi' with rfl | rfl
        · rw [rootCountMod_two_pow_valD4_add_one_of_odd (D := D) (f := f) h]
          congr 1
          omega
        · rw [rootCountMod_two_pow_valD4_add_two_of_odd (D := D) (f := f) h]
          congr 1
          omega
      · exact rootCountMod_prime_pow_of_le_valD4 D f hle
    · -- (E4): `v = 2w`; line T1.
      exact rootCountMod_prime_pow_of_le_valD4 D f
        (by rw [valD4_two_of_four_mod_eight (d := d) (f := f) h]; exact hi)
    · -- (E5): `v = 2w + 1`; line T1.
      exact rootCountMod_prime_pow_of_le_valD4 D f
        (by rw [valD4_two_of_zero_mod_eight (d := d) (f := f) h]; omega)
  · -- (E1), (E2): `v ≥ 2w`; line T1.
    refine rootCountMod_prime_pow_of_le_valD4 D f ?_
    by_cases hD : (p : ℤ) ∣ D
    · rw [valD4_of_ne_two_of_dvd (d := d) (f := f) hp2 hD]; omega
    · rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD]; exact hi

/-- **Corollary U, (U1), first half.**  If `p` is ramified (splitting symbol
`0`), then `g` has `p^w` roots modulo `p^{2w+1}`. -/
theorem rootCountMod_prime_pow_two_mul_add_one_of_ramified [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (hK : kroneckerAtPrime D p = 0) :
    rootCountMod d (p ^ (2 * padicValNat p f + 1)) = p ^ padicValNat p f := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hfund := ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)
    have h4 : D % 4 = 0 := (kroneckerAtPrime_two_eq_zero_iff hfund).mp hK
    rcases hfund.emod_eight_cases with h | h | h
    · omega
    · -- (E4): `2w + 1 = v + 1`; line T5.
      have h5 := rootCountMod_two_pow_valD4_add_one_of_four_mod_eight (d := d) (f := f) h
      rwa [valD4_two_of_four_mod_eight (d := d) (f := f) h] at h5
    · -- (E5): `2w + 1 = v`; line T1.
      rw [rootCountMod_prime_pow_of_le_valD4 D f
        (by rw [valD4_two_of_zero_mod_eight (d := d) (f := f) h])]
      congr 1
      omega
  · -- (E2): `2w + 1 = v`; line T1.
    have hD : (p : ℤ) ∣ D := (kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mp hK
    rw [rootCountMod_prime_pow_of_le_valD4 D f
      (by rw [valD4_of_ne_two_of_dvd (d := d) (f := f) hp2 hD])]
    congr 1
    omega

/-- **Corollary U, (U1), second half.**  If `p` is ramified, then `g` has no
root modulo `p^i` for `i ≥ 2w + 2`. -/
theorem rootCountMod_prime_pow_eq_zero_of_ramified [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 0) {i : ℕ} (hi : 2 * padicValNat p f + 2 ≤ i) :
    rootCountMod d (p ^ i) = 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hfund := ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)
    have h4 : D % 4 = 0 := (kroneckerAtPrime_two_eq_zero_iff hfund).mp hK
    rcases hfund.emod_eight_cases with h | h | h
    · omega
    · -- (E4): `i ≥ v + 2`; line T6.
      exact rootCountMod_two_pow_eq_zero_of_four_mod_eight f h
        (by rw [valD4_two_of_four_mod_eight (d := d) (f := f) h]; exact hi)
    · -- (E5): `v = 2w + 1` is odd and `i > v`; line T2.
      have hv := valD4_two_of_zero_mod_eight (d := d) (f := f) h
      exact rootCountMod_prime_pow_eq_zero_of_odd_valD4 D f ⟨_, hv⟩ (by omega)
  · -- (E2): `v = 2w + 1` is odd and `i > v`; line T2.
    have hv := valD4_of_ne_two_of_dvd (d := d) (f := f) hp2
      ((kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mp hK)
    exact rootCountMod_prime_pow_eq_zero_of_odd_valD4 D f ⟨_, hv⟩ (by omega)

/-- **Corollary U, (U2).**  If `p` is inert (splitting symbol `−1`), then `g`
has no root modulo `p^i` for `i > 2w`. -/
theorem rootCountMod_prime_pow_eq_zero_of_inert [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = -1) {i : ℕ} (hi : 2 * padicValNat p f < i) :
    rootCountMod d (p ^ i) = 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · -- (E3) with `D ≡ 5 (mod 8)`: `i ≥ 2w + 1 = v + 3`; line T8.
    have h5 : D % 8 = 5 := kroneckerAtPrime_two_eq_neg_one_iff.mp hK
    have hv := valD4_two_of_odd (d := d) (D := D) (f := f) (by omega)
    have hw := ConductorPrimeSetup.padicValNat_pos d D f 2
    exact rootCountMod_two_pow_eq_zero_of_five_mod_eight f h5 (by omega)
  · -- (E1) with `(D/p) = −1`: `v = 2w`; line T3.
    have hD : ¬ (p : ℤ) ∣ D := fun h => by
      rw [(kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mpr h] at hK
      norm_num at hK
    exact rootCountMod_prime_pow_eq_zero_of_ne_two_of_inert f hp2 hK
      (by rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD]; exact hi)

/-- **Corollary U, (U3).**  If `p` is split (splitting symbol `1`), then `g`
has `2p^w` roots modulo `p^i` for every `i > 2w`. -/
theorem rootCountMod_prime_pow_of_split [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 1) {i : ℕ} (hi : 2 * padicValNat p f < i) :
    rootCountMod d (p ^ i) = 2 * p ^ padicValNat p f := by
  rcases eq_or_ne p 2 with rfl | hp2
  · -- (E3) with `D ≡ 1 (mod 8)`: `i ≥ 2w + 1 = v + 3`; line T9, and `2^{w+1} = 2·2^w`.
    have h1 : D % 8 = 1 := kroneckerAtPrime_two_eq_one_iff.mp hK
    have hv := valD4_two_of_odd (d := d) (D := D) (f := f) (by omega)
    have hw := ConductorPrimeSetup.padicValNat_pos d D f 2
    rw [rootCountMod_two_pow_of_one_mod_eight (f := f) h1 (by omega), pow_succ']
  · -- (E1) with `(D/p) = 1`: `v = 2w`; line T4.
    have hD : ¬ (p : ℤ) ∣ D := fun h => by
      rw [(kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mpr h] at hK
      norm_num at hK
    exact rootCountMod_prime_pow_of_ne_two_of_split hp2 hK
      (by rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD]; exact hi)

end QuadraticOrder
