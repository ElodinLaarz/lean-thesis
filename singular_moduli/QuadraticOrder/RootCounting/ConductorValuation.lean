import QuadraticOrder.Defs.Setup

/-!
# The valuation `v_p(d/4)` and the unit part of `d/4` at a conductor prime

**Thesis.** §3.3, proof of Theorem 3.1.2 (pp. 18–21): the case distinction by
the valuation `v = v_p(d/4)` and by the residue of the unit part of `d/4`.  The
thesis carries this out inline and gets the `p = 2` bookkeeping wrong (ERRATA
E1–E3); here each case is a named statement.

**Human-readable companion.** `proofs/thm-3-1-2.md`, Step 4 (Lemma E), and the
"Dictionary with the splitting symbol" that follows it.

**This file states/proves**, with `w = padicValNat p f` and `f = p^w·f'`:

* the splitting symbol: `kroneckerAtPrime_of_ne_two`, `kroneckerAtPrime_two`,
  `kroneckerAtPrime_eq_zero_iff_of_ne_two`, `kroneckerAtPrime_two_eq_one_iff`,
  `kroneckerAtPrime_two_eq_neg_one_iff`, `kroneckerAtPrime_two_eq_zero_iff`
* fundamental discriminants: `IsFundamentalDiscriminant.emod_four`,
  `IsFundamentalDiscriminant.emod_eight_cases`,
  `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two`
* the setup: `ConductorPrimeSetup.emod_four` (`d ≡ 0, 1 mod 4`),
  `ConductorPrimeSetup.padicValNat_pos` (`w ≥ 1`),
  `ConductorPrimeSetup.exists_eq_pow_mul` (`d = p^{2w}·D·f'²`, companion (4.1)),
  `ConductorPrimeSetup.four_dvd_of_two` (`4 ∣ d` when `p = 2`)
* Lemma E, the unit part: `exists_eq_pow_mul_of_not_dvd` (E1),
  `exists_eq_pow_mul_of_ne_two_of_dvd` (E2), `exists_div_four_eq_pow_mul` (E3),
  `exists_div_four_eq_pow_mul_of_four_mod_eight` (E4),
  `exists_div_four_eq_pow_mul_of_zero_mod_eight` (E5)
* the two branches of the definition of `valD4`: `valD4_of_ne_two`, `valD4_two`
* companion (2.4), `q = p^v·u₀` with `p ∤ u₀`, without the setup:
  `exists_eq_pow_valD4_mul_of_ne_two`, `exists_div_four_eq_pow_valD4_mul`
* Lemma E, the valuation: `valD4_of_ne_two_of_not_dvd` (`2w`),
  `valD4_of_ne_two_of_dvd` (`2w + 1`), `valD4_two_of_odd` (`2w − 2`),
  `valD4_two_of_four_mod_eight` (`2w`), `valD4_two_of_zero_mod_eight` (`2w + 1`)
* the bounds (4.2): `two_mul_padicValNat_le_valD4_add_two`,
  `two_mul_padicValNat_le_valD4_of_ramified`

**Proof strategy.** As in the companion: write `f = p^w·f'` with `p ∤ f'`, so
`d = p^{2w}·D·f'²`, and read off the five cases from the shape of a fundamental
discriminant (`p² ∤ D` for odd `p`; `D ≡ 1 mod 4`, or `D = 4·D₀` with
`D₀ ≡ 2, 3 mod 4`).  The valuations follow from the decompositions, since
`v_p(p^n·u) = n` for `p ∤ u`.

**Divergence from thesis.** None in substance.  The `p = 2` statements are
phrased for the literal prime `2`; the cases are indexed by the residue of `D`
(`D` odd, `D ≡ 4 mod 8`, `D ≡ 0 mod 8`) and tied to `kroneckerAtPrime` by the
dictionary lemmas.  Two decompositions are stated slightly more generally than
the companion's table: (E1) for every prime `p ∤ D` (oddness of `p` is needed
only for the value of `v`), and (E3) for every `D` (oddness of `D` is what
makes the unit part odd).

**Status.** WP-F (F0) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-! ### The splitting symbol -/

/-- For an odd prime `p` the splitting symbol is the Legendre symbol `(D/p)`. -/
theorem kroneckerAtPrime_of_ne_two [Fact p.Prime] (hp2 : p ≠ 2) (D : ℤ) :
    kroneckerAtPrime D p = legendreSym p D :=
  if_neg hp2

/-- At `p = 2` the splitting symbol is `1`, `−1`, `0` according as
`D ≡ 1 (mod 8)`, `D ≡ 5 (mod 8)`, or neither. -/
theorem kroneckerAtPrime_two [Fact (Nat.Prime 2)] (D : ℤ) :
    kroneckerAtPrime D 2 = if D % 8 = 1 then 1 else if D % 8 = 5 then -1 else 0 :=
  if_pos rfl

/-- An odd prime `p` is ramified (splitting symbol `0`) exactly when `p ∣ D`. -/
theorem kroneckerAtPrime_eq_zero_iff_of_ne_two [Fact p.Prime] (hp2 : p ≠ 2) :
    kroneckerAtPrime D p = 0 ↔ (p : ℤ) ∣ D := by
  rw [kroneckerAtPrime_of_ne_two hp2, legendreSym.eq_zero_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The prime `2` is split (splitting symbol `1`) exactly when `D ≡ 1 (mod 8)`. -/
theorem kroneckerAtPrime_two_eq_one_iff [Fact (Nat.Prime 2)] :
    kroneckerAtPrime D 2 = 1 ↔ D % 8 = 1 := by
  rw [kroneckerAtPrime_two]
  split_ifs <;> simp [*]

/-- The prime `2` is inert (splitting symbol `−1`) exactly when `D ≡ 5 (mod 8)`. -/
theorem kroneckerAtPrime_two_eq_neg_one_iff [Fact (Nat.Prime 2)] :
    kroneckerAtPrime D 2 = -1 ↔ D % 8 = 5 := by
  rw [kroneckerAtPrime_two]
  split_ifs <;> simp [*]

/-! ### Fundamental discriminants -/

/-- A fundamental discriminant is `≡ 0` or `1 (mod 4)`. -/
theorem IsFundamentalDiscriminant.emod_four (hD : IsFundamentalDiscriminant D) :
    D % 4 = 0 ∨ D % 4 = 1 := by
  rcases hD with ⟨h, -⟩ | ⟨h, -, -⟩
  · exact Or.inr h
  · exact Or.inl h

/-- The three `2`-adic shapes of a fundamental discriminant: `D` is odd, or
`D ≡ 4 (mod 8)`, or `D ≡ 0 (mod 8)`. -/
theorem IsFundamentalDiscriminant.emod_eight_cases (hD : IsFundamentalDiscriminant D) :
    D % 2 = 1 ∨ D % 8 = 4 ∨ D % 8 = 0 := by
  rcases hD.emod_four with h | h <;> omega

/-- The square of an odd prime does not divide a fundamental discriminant. -/
theorem IsFundamentalDiscriminant.not_sq_dvd_of_ne_two (hD : IsFundamentalDiscriminant D)
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ^ 2 ∣ D := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h
  rcases hD with ⟨-, hsq⟩ | ⟨h4, hsq, -⟩
  · -- `D ≡ 1 (mod 4)`: `D` is squarefree.
    exact hpZ.not_unit (hsq (p : ℤ) (by rwa [← sq]))
  · -- `D = 4·D₀` with `D₀` squarefree: `p² ∣ 4·D₀` and `p ∤ 4` give `p² ∣ D₀`.
    have hp4 : ¬ (p : ℤ) ∣ 4 := by
      intro h'
      have h4' : p ∣ 2 ^ 2 := by exact_mod_cast h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
    rw [← Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h4)] at h
    exact hpZ.not_unit (hsq (p : ℤ) (by rw [← sq]; exact hpZ.pow_dvd_of_dvd_mul_left 2 hp4 h))

/-- The prime `2` is ramified (splitting symbol `0`) in the field of a
fundamental discriminant `D` exactly when `4 ∣ D`. -/
theorem kroneckerAtPrime_two_eq_zero_iff [Fact (Nat.Prime 2)]
    (hD : IsFundamentalDiscriminant D) : kroneckerAtPrime D 2 = 0 ↔ D % 4 = 0 := by
  rw [kroneckerAtPrime_two]
  have h8 : D % 4 = 0 ∨ D % 8 = 1 ∨ D % 8 = 5 := by
    rcases hD.emod_four with h | h <;> omega
  rcases h8 with h | h | h
  · have h1 : D % 8 ≠ 1 := by omega
    have h5 : D % 8 ≠ 5 := by omega
    simp [h, h1, h5]
  · have h0 : D % 4 ≠ 0 := by omega
    simp [h, h0]
  · have h0 : D % 4 ≠ 0 := by omega
    simp [h, h0]

/-! ### The standing setup: `d = p^{2w}·D·f'²` -/

/-- Under the standing setup, `d ≡ 0` or `1 (mod 4)`. -/
theorem ConductorPrimeSetup.emod_four (d D : ℤ) (f p : ℕ) [ConductorPrimeSetup d D f p] :
    d % 4 = 0 ∨ d % 4 = 1 := by
  have hD := (D_fund (d := d) (D := D) (f := f) (p := p)).emod_four
  have hf : (f : ℤ) ^ 2 % 4 = 0 ∨ (f : ℤ) ^ 2 % 4 = 1 := by
    have h : (f : ℤ) % 4 = 0 ∨ (f : ℤ) % 4 = 1 ∨ (f : ℤ) % 4 = 2 ∨ (f : ℤ) % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  rw [d_eq (d := d) (D := D) (f := f) (p := p), Int.mul_emod]
  rcases hD with h | h <;> rcases hf with h' | h' <;> simp [h, h']

/-- The conductor exponent `w = v_p(f)` is positive, since `p ∣ f`. -/
theorem ConductorPrimeSetup.padicValNat_pos (d D : ℤ) (f p : ℕ) [ConductorPrimeSetup d D f p] :
    0 < padicValNat p f := by
  haveI : Fact p.Prime := ⟨p_prime (d := d) (D := D) (f := f)⟩
  exact one_le_padicValNat_of_dvd (f_pos (d := d) (D := D) (f := f) (p := p)).ne'
    (p_dvd_f (d := d) (D := D))

/-- Companion (4.1): writing `f = p^w·f'` with `p ∤ f'`, the discriminant is
`d = p^{2w}·(D·f'²)`. -/
theorem ConductorPrimeSetup.exists_eq_pow_mul (d D : ℤ) (f p : ℕ) [ConductorPrimeSetup d D f p] :
    ∃ f' : ℕ, ¬ p ∣ f' ∧ d = (p : ℤ) ^ (2 * padicValNat p f) * (D * (f' : ℤ) ^ 2) := by
  haveI : Fact p.Prime := ⟨p_prime (d := d) (D := D) (f := f)⟩
  have hf0 : f ≠ 0 := (f_pos (d := d) (D := D) (f := f) (p := p)).ne'
  -- `p^w` divides `f` exactly.
  have hndvd : ¬ p ^ (padicValNat p f + 1) ∣ f := pow_succ_padicValNat_not_dvd hf0
  obtain ⟨f', hf'⟩ := pow_padicValNat_dvd (p := p) (n := f)
  generalize padicValNat p f = w at hf' hndvd ⊢
  refine ⟨f', fun ⟨c, hc⟩ => hndvd ⟨c, by rw [hf', hc]; ring⟩, ?_⟩
  have hfZ : (f : ℤ) = (p : ℤ) ^ w * (f' : ℤ) := by exact_mod_cast hf'
  rw [d_eq (d := d) (D := D) (f := f) (p := p), hfZ]
  ring

/-- When `p = 2` divides the conductor, `4 ∣ d`. -/
theorem ConductorPrimeSetup.four_dvd_of_two (d D : ℤ) (f : ℕ) [ConductorPrimeSetup d D f 2] :
    (4 : ℤ) ∣ d := by
  obtain ⟨f', -, hd⟩ := ConductorPrimeSetup.exists_eq_pow_mul d D f 2
  obtain ⟨w, hw⟩ :=
    Nat.exists_eq_add_one_of_ne_zero (ConductorPrimeSetup.padicValNat_pos d D f 2).ne'
  rw [hw] at hd
  exact ⟨2 ^ (2 * w) * (D * (f' : ℤ) ^ 2), by rw [hd]; push_cast; ring⟩

/-- The square of an odd natural number is `≡ 1 (mod 8)`. -/
private lemma sq_emod_eight_of_not_two_dvd {n : ℕ} (hn : ¬ 2 ∣ n) : (n : ℤ) ^ 2 % 8 = 1 := by
  have h : (n : ℤ) % 8 = 1 ∨ (n : ℤ) % 8 = 3 ∨ (n : ℤ) % 8 = 5 ∨ (n : ℤ) % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-! ### Lemma E: the unit part of the square class -/

/-- **Lemma E, case (E1).**  If `p ∤ D`, then `d = p^{2w}·u` with `p ∤ u` and
`(u/p) = (D/p)`; indeed `u = D·f'²`. -/
theorem exists_eq_pow_mul_of_not_dvd [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hD : ¬ (p : ℤ) ∣ D) :
    ∃ u : ℤ, d = (p : ℤ) ^ (2 * padicValNat p f) * u ∧ ¬ (p : ℤ) ∣ u ∧
      legendreSym p u = legendreSym p D := by
  obtain ⟨f', hf', hd⟩ := ConductorPrimeSetup.exists_eq_pow_mul d D f p
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hf'Z : ¬ (p : ℤ) ∣ (f' : ℤ) := fun h => hf' (Int.natCast_dvd_natCast.mp h)
  refine ⟨D * (f' : ℤ) ^ 2, hd, fun h => ?_, ?_⟩
  · -- `p ∤ D` and `p ∤ f'`, so `p ∤ D·f'²`.
    rcases hpZ.dvd_or_dvd h with h | h
    · exact hD h
    · exact hf'Z (hpZ.dvd_of_dvd_pow h)
  · -- The Legendre symbol is multiplicative and `(f'²/p) = 1`.
    rw [legendreSym.mul, legendreSym.sq_one' p (a := (f' : ℤ)), mul_one]
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Lemma E, case (E2).**  If `p` is odd and `p ∣ D`, then `d = p^{2w+1}·u`
with `p ∤ u`; indeed `u = (D/p)·f'²`, and `p² ∤ D` because `D` is fundamental. -/
theorem exists_eq_pow_mul_of_ne_two_of_dvd [ConductorPrimeSetup d D f p]
    (hp2 : p ≠ 2) (hD : (p : ℤ) ∣ D) :
    ∃ u : ℤ, d = (p : ℤ) ^ (2 * padicValNat p f + 1) * u ∧ ¬ (p : ℤ) ∣ u := by
  obtain ⟨f', hf', hd⟩ := ConductorPrimeSetup.exists_eq_pow_mul d D f p
  have hp : p.Prime := ConductorPrimeSetup.p_prime (d := d) (D := D) (f := f)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hf'Z : ¬ (p : ℤ) ∣ (f' : ℤ) := fun h => hf' (Int.natCast_dvd_natCast.mp h)
  have hsq := (ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := p)).not_sq_dvd_of_ne_two
    hp hp2
  obtain ⟨D', rfl⟩ := hD
  refine ⟨D' * (f' : ℤ) ^ 2, by rw [hd]; ring, fun h => ?_⟩
  rcases hpZ.dvd_or_dvd h with h | h
  · -- `p ∣ D'` would give `p² ∣ D`.
    exact hsq (by rw [sq]; exact mul_dvd_mul_left _ h)
  · exact hf'Z (hpZ.dvd_of_dvd_pow h)

/-- **Lemma E, case (E3).**  If `p = 2`, then `d/4 = 2^{2(w−1)}·u` with
`u ≡ D (mod 8)`; indeed `u = D·f'²` and odd squares are `≡ 1 (mod 8)`.  The
identity holds for every `D`; it exhibits the unit part of `d/4` when `D` is
odd. -/
theorem exists_div_four_eq_pow_mul [ConductorPrimeSetup d D f 2] :
    ∃ u : ℤ, d / 4 = 2 ^ (2 * (padicValNat 2 f - 1)) * u ∧ u % 8 = D % 8 := by
  obtain ⟨f', hf', hd⟩ := ConductorPrimeSetup.exists_eq_pow_mul d D f 2
  obtain ⟨w, hw⟩ :=
    Nat.exists_eq_add_one_of_ne_zero (ConductorPrimeSetup.padicValNat_pos d D f 2).ne'
  rw [hw] at hd ⊢
  refine ⟨D * (f' : ℤ) ^ 2, ?_, ?_⟩
  · have h4 : d = 4 * (2 ^ (2 * w) * (D * (f' : ℤ) ^ 2)) := by rw [hd]; push_cast; ring
    rw [h4, Int.mul_ediv_cancel_left _ (by norm_num), Nat.add_sub_cancel]
  · rw [Int.mul_emod, sq_emod_eight_of_not_two_dvd hf', mul_one, Int.emod_emod_of_dvd _ dvd_rfl]

/-- **Lemma E, case (E4).**  If `p = 2` and `D ≡ 4 (mod 8)`, then
`d/4 = 2^{2w}·u` with `u ≡ 3 (mod 4)`; indeed `u = (D/4)·f'²` and
`D/4 ≡ 3 (mod 4)`. -/
theorem exists_div_four_eq_pow_mul_of_four_mod_eight [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 4) :
    ∃ u : ℤ, d / 4 = 2 ^ (2 * padicValNat 2 f) * u ∧ u % 4 = 3 := by
  obtain ⟨f', hf', hd⟩ := ConductorPrimeSetup.exists_eq_pow_mul d D f 2
  -- `D = 4·D₀` with `D₀ ≡ 3 (mod 4)`, as `D₀ ≡ 2, 3 (mod 4)` and `D₀` is odd.
  obtain ⟨D₀, hD₀, hD₀'⟩ : ∃ D₀ : ℤ, D = 4 * D₀ ∧ D₀ % 4 = 3 := by
    rcases ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2) with
      ⟨h, -⟩ | ⟨-, -, h⟩
    · omega
    · exact ⟨D / 4, by omega, by omega⟩
  have hsq : (f' : ℤ) ^ 2 % 4 = 1 := by
    have := sq_emod_eight_of_not_two_dvd hf'
    omega
  refine ⟨D₀ * (f' : ℤ) ^ 2, ?_, ?_⟩
  · have h4 : d = 4 * (2 ^ (2 * padicValNat 2 f) * (D₀ * (f' : ℤ) ^ 2)) := by
      rw [hd, hD₀]; push_cast; ring
    rw [h4, Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [Int.mul_emod, hD₀', hsq]
    norm_num

/-- **Lemma E, case (E5).**  If `p = 2` and `D ≡ 0 (mod 8)`, then
`d/4 = 2^{2w+1}·u` with `u` odd; indeed `u = (D/8)·f'²` and `D/8` is odd. -/
theorem exists_div_four_eq_pow_mul_of_zero_mod_eight [ConductorPrimeSetup d D f 2]
    (hD : D % 8 = 0) :
    ∃ u : ℤ, d / 4 = 2 ^ (2 * padicValNat 2 f + 1) * u ∧ ¬ (2 : ℤ) ∣ u := by
  obtain ⟨f', hf', hd⟩ := ConductorPrimeSetup.exists_eq_pow_mul d D f 2
  -- `D = 8·D₁` with `D₁` odd, as `D/4 ≡ 2, 3 (mod 4)` and `D/4` is even.
  obtain ⟨D₁, hD₁, hD₁'⟩ : ∃ D₁ : ℤ, D = 8 * D₁ ∧ D₁ % 2 = 1 := by
    rcases ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2) with
      ⟨h, -⟩ | ⟨-, -, h⟩
    · omega
    · exact ⟨D / 8, by omega, by omega⟩
  have hsq : (f' : ℤ) ^ 2 % 2 = 1 := by
    have := sq_emod_eight_of_not_two_dvd hf'
    omega
  refine ⟨D₁ * (f' : ℤ) ^ 2, ?_, fun h => ?_⟩
  · have h4 : d = 4 * (2 ^ (2 * padicValNat 2 f + 1) * (D₁ * (f' : ℤ) ^ 2)) := by
      rw [hd, hD₁]; push_cast; ring
    rw [h4, Int.mul_ediv_cancel_left _ (by norm_num)]
  · have h0 := Int.emod_eq_zero_of_dvd h
    rw [Int.mul_emod, hD₁', hsq] at h0
    norm_num at h0

/-! ### Lemma E: the valuation `v = v_p(d/4)` -/

/-- For an odd prime, `valD4 d p` is the `p`-adic valuation of `d`. -/
theorem valD4_of_ne_two (hp2 : p ≠ 2) (d : ℤ) : valD4 d p = padicValInt p d :=
  if_neg hp2

/-- At `p = 2`, `valD4 d 2` is `v₂(d) − 2`. -/
theorem valD4_two (d : ℤ) : valD4 d 2 = padicValInt 2 d - 2 :=
  if_pos rfl

/-- `v_p(p^n·u) = n` for `p ∤ u`. -/
private lemma padicValInt_pow_mul [Fact p.Prime] (n : ℕ) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    padicValInt p ((p : ℤ) ^ n * u) = n := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  rw [padicValInt.mul (pow_ne_zero n hp0) hu0, padicValInt.eq_zero_of_not_dvd hu, add_zero,
    ← Nat.cast_pow, padicValInt.of_nat, padicValNat.prime_pow]

/-- If `4 ∣ d` and `d/4 = 2^n·u` with `u` odd, then `valD4 d 2 = n`. -/
private lemma valD4_two_eq (h4 : (4 : ℤ) ∣ d) {n : ℕ} {u : ℤ} (hd : d / 4 = 2 ^ n * u)
    (hu : ¬ (2 : ℤ) ∣ u) : valD4 d 2 = n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd' : d = ((2 : ℕ) : ℤ) ^ (n + 2) * u := by
    calc d = 4 * (d / 4) := (Int.mul_ediv_cancel' h4).symm
      _ = ((2 : ℕ) : ℤ) ^ (n + 2) * u := by rw [hd]; push_cast; ring
  rw [valD4_two, hd', padicValInt_pow_mul (p := 2) _ (by simpa using hu), Nat.add_sub_cancel]

/-- A nonzero integer is `p^{v_p(a)}` times an integer prime to `p`. -/
private lemma exists_eq_pow_padicValInt_mul [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) :
    ∃ u : ℤ, a = (p : ℤ) ^ padicValInt p a * u ∧ ¬ (p : ℤ) ∣ u := by
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := p) a
  refine ⟨u, hu, fun ⟨c, hc⟩ => ?_⟩
  -- If `p ∣ u` then `p^{v+1} ∣ a`, contradicting the definition of the valuation.
  have h : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := ⟨c, hu.trans (by rw [hc]; ring)⟩
  rcases (padicValInt_dvd_iff _ a).mp h with h | h
  · exact ha h
  · omega

/-- Companion (2.4), odd `p`: a nonzero `d` is `p^v·u` with `v = v_p(d/4)` (which
is `v_p(d)` for odd `p`) and `p ∤ u`. -/
theorem exists_eq_pow_valD4_mul_of_ne_two [Fact p.Prime] (hp2 : p ≠ 2) (hd : d ≠ 0) :
    ∃ u : ℤ, d = (p : ℤ) ^ valD4 d p * u ∧ ¬ (p : ℤ) ∣ u := by
  rw [valD4_of_ne_two hp2]
  exact exists_eq_pow_padicValInt_mul hd

/-- Companion (2.4), `p = 2`: if `4 ∣ d` and `d ≠ 0`, then `d/4 = 2^v·u` with
`v = v₂(d/4) = v₂(d) − 2` and `u` odd. -/
theorem exists_div_four_eq_pow_valD4_mul (h4 : (4 : ℤ) ∣ d) (hd : d ≠ 0) :
    ∃ u : ℤ, d / 4 = 2 ^ valD4 d 2 * u ∧ ¬ (2 : ℤ) ∣ u := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : d / 4 ≠ 0 := by
    obtain ⟨c, rfl⟩ := h4
    omega
  obtain ⟨u, hu, hu2⟩ := exists_eq_pow_padicValInt_mul (p := 2) hq
  have hu2' : ¬ (2 : ℤ) ∣ u := by simpa using hu2
  have hu' : d / 4 = 2 ^ padicValInt 2 (d / 4) * u := by simpa using hu
  exact ⟨u, by rw [valD4_two_eq h4 hu' hu2']; exact hu', hu2'⟩

/-- **Lemma E, case (E1).**  For `p` odd with `p ∤ D`: `v_p(d/4) = 2w`. -/
theorem valD4_of_ne_two_of_not_dvd [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hp2 : p ≠ 2) (hD : ¬ (p : ℤ) ∣ D) : valD4 d p = 2 * padicValNat p f := by
  obtain ⟨u, hu, hpu, -⟩ := exists_eq_pow_mul_of_not_dvd (d := d) (f := f) hD
  rw [valD4_of_ne_two hp2, hu, padicValInt_pow_mul _ hpu]

/-- **Lemma E, case (E2).**  For `p` odd with `p ∣ D`: `v_p(d/4) = 2w + 1`. -/
theorem valD4_of_ne_two_of_dvd [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hp2 : p ≠ 2) (hD : (p : ℤ) ∣ D) : valD4 d p = 2 * padicValNat p f + 1 := by
  obtain ⟨u, hu, hpu⟩ := exists_eq_pow_mul_of_ne_two_of_dvd (d := d) (f := f) hp2 hD
  rw [valD4_of_ne_two hp2, hu, padicValInt_pow_mul _ hpu]

/-- **Lemma E, case (E3).**  For `p = 2` and `D` odd: `v₂(d/4) = 2w − 2`. -/
theorem valD4_two_of_odd [ConductorPrimeSetup d D f 2] (hD : D % 2 = 1) :
    valD4 d 2 = 2 * padicValNat 2 f - 2 := by
  obtain ⟨u, hu, hu8⟩ := exists_div_four_eq_pow_mul (d := d) (D := D) (f := f)
  rw [valD4_two_eq (ConductorPrimeSetup.four_dvd_of_two d D f) hu (by omega)]
  omega

/-- **Lemma E, case (E4).**  For `p = 2` and `D ≡ 4 (mod 8)`: `v₂(d/4) = 2w`. -/
theorem valD4_two_of_four_mod_eight [ConductorPrimeSetup d D f 2] (hD : D % 8 = 4) :
    valD4 d 2 = 2 * padicValNat 2 f := by
  obtain ⟨u, hu, hu4⟩ := exists_div_four_eq_pow_mul_of_four_mod_eight (d := d) (f := f) hD
  exact valD4_two_eq (ConductorPrimeSetup.four_dvd_of_two d D f) hu (by omega)

/-- **Lemma E, case (E5).**  For `p = 2` and `D ≡ 0 (mod 8)`: `v₂(d/4) = 2w + 1`. -/
theorem valD4_two_of_zero_mod_eight [ConductorPrimeSetup d D f 2] (hD : D % 8 = 0) :
    valD4 d 2 = 2 * padicValNat 2 f + 1 := by
  obtain ⟨u, hu, hu2⟩ := exists_div_four_eq_pow_mul_of_zero_mod_eight (d := d) (f := f) hD
  exact valD4_two_eq (ConductorPrimeSetup.four_dvd_of_two d D f) hu hu2

/-! ### The bounds (4.2) -/

/-- Companion (4.2): in every case `2w − 2 ≤ v_p(d/4)`, i.e. `2w ≤ v + 2`.  (`D`
is explicit because the statement does not mention it.) -/
theorem two_mul_padicValNat_le_valD4_add_two (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] : 2 * padicValNat p f ≤ valD4 d p + 2 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rcases (ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)).emod_eight_cases
      with h | h | h
    · rw [valD4_two_of_odd (d := d) (f := f) h]; omega
    · rw [valD4_two_of_four_mod_eight (d := d) (f := f) h]; omega
    · rw [valD4_two_of_zero_mod_eight (d := d) (f := f) h]; omega
  · by_cases hD : (p : ℤ) ∣ D
    · rw [valD4_of_ne_two_of_dvd (d := d) (f := f) hp2 hD]; omega
    · rw [valD4_of_ne_two_of_not_dvd (d := d) (f := f) hp2 hD]; omega

/-- Companion (4.2): if `p` is ramified (splitting symbol `0`), then
`2w ≤ v_p(d/4)`. -/
theorem two_mul_padicValNat_le_valD4_of_ramified [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 0) : 2 * padicValNat p f ≤ valD4 d p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hfund := ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := 2)
    have h4 : D % 4 = 0 := (kroneckerAtPrime_two_eq_zero_iff hfund).mp hK
    rcases hfund.emod_eight_cases with h | h | h
    · omega
    · rw [valD4_two_of_four_mod_eight (d := d) (f := f) h]
    · rw [valD4_two_of_zero_mod_eight (d := d) (f := f) h]; omega
  · rw [valD4_of_ne_two_of_dvd (d := d) (f := f) hp2
      ((kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mp hK)]
    omega

end QuadraticOrder
