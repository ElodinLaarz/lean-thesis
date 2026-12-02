import QuadraticOrder.Defs.Setup

/-!
# The splitting symbol at a prime, and the shape of a fundamental discriminant

**Thesis.** §1.2 (Notation): the symbol `(D/p)` that sorts a prime `p` into
split, inert and ramified in the field of a fundamental discriminant `D`, and
the definition of a fundamental discriminant.  The thesis uses the facts below
silently throughout §3.1 and §3.3; here each one is a named statement, proved
once and used by every root count.

**Human-readable companion.** `proofs/notation.md`, (N11);
`proofs/thm-3-1-2.md`, Step 4 — the "Dictionary with the splitting symbol" and
the proof of case (E2) of Lemma E (`p² ∤ D`); `proofs/prop-3-1-1.md`, Step 1
and Step 3 (c), which use the same facts.

**This file states/proves:**

* `IsRamified D p`, `IsInert D p`, `IsSplit D p` — the three values `0`, `−1`,
  `1` of the splitting symbol, as named hypotheses
* the dictionary: `kroneckerAtPrime_of_ne_two`, `kroneckerAtPrime_two`,
  `kroneckerAtPrime_eq_zero_iff_of_ne_two`, `kroneckerAtPrime_two_eq_one_iff`,
  `kroneckerAtPrime_two_eq_neg_one_iff`,
  `kroneckerAtPrime_two_eq_zero_iff_of_emod_four`,
  `kroneckerAtPrime_two_eq_zero_iff`
* an unramified prime does not divide `D`:
  `not_dvd_of_kroneckerAtPrime_ne_zero`, `IsInert.not_dvd`, `IsSplit.not_dvd`
* fundamental discriminants: `IsFundamentalDiscriminant.emod_four`,
  `IsFundamentalDiscriminant.emod_eight_cases`,
  `IsFundamentalDiscriminant.not_sq_dvd_of_ne_two`

**Proof strategy.** The symbol is defined by cases (`Defs/Setup.lean`): the
Legendre symbol for odd `p`, a residue of `D` modulo `8` for `p = 2`.  Every
dictionary lemma unfolds one branch of that definition.  The statements about
fundamental discriminants unfold the two alternatives of the definition
(`D ≡ 1 mod 4` squarefree, or `D = 4·D₀` with `D₀ ≡ 2, 3 mod 4` squarefree).

**Divergence from thesis.** None in substance.  The `p = 2` statements are
phrased for the literal prime `2`.  `IsRamified`, `IsInert`, `IsSplit` are
abbreviations: they unfold to the equations `kroneckerAtPrime D p = 0, −1, 1`
that the frozen statements display, so a hypothesis in either spelling is
accepted wherever the other is expected.

**Status.** WP-F (F0) and WP-E (E1) proved.  Shared by
`RootCounting/{ConductorValuation,Maximal,Order}.lean`; no frozen statement
lives in this file.
-/

namespace QuadraticOrder

variable {D : ℤ} {p : ℕ}

/-! ### The three splitting types -/

/-- The prime `p` is ramified in the field of discriminant `D`: the splitting
symbol `(D/p)` is `0`. -/
abbrev IsRamified (D : ℤ) (p : ℕ) [Fact p.Prime] : Prop := kroneckerAtPrime D p = 0

/-- The prime `p` is inert in the field of discriminant `D`: the splitting
symbol `(D/p)` is `−1`. -/
abbrev IsInert (D : ℤ) (p : ℕ) [Fact p.Prime] : Prop := kroneckerAtPrime D p = -1

/-- The prime `p` is split in the field of discriminant `D`: the splitting
symbol `(D/p)` is `1`. -/
abbrev IsSplit (D : ℤ) (p : ℕ) [Fact p.Prime] : Prop := kroneckerAtPrime D p = 1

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

/-- For `D ≡ 0, 1 (mod 4)` the prime `2` is ramified (splitting symbol `0`)
exactly when `4 ∣ D`: the odd residues `1, 5 (mod 8)` are the ones with a
nonzero symbol. -/
theorem kroneckerAtPrime_two_eq_zero_iff_of_emod_four [Fact (Nat.Prime 2)]
    (hD : D % 4 = 0 ∨ D % 4 = 1) : kroneckerAtPrime D 2 = 0 ↔ D % 4 = 0 := by
  rw [kroneckerAtPrime_two]
  have h8 : D % 4 = 0 ∨ D % 8 = 1 ∨ D % 8 = 5 := by omega
  rcases h8 with h | h | h
  · have h1 : D % 8 ≠ 1 := by omega
    have h5 : D % 8 ≠ 5 := by omega
    simp [h, h1, h5]
  · have h0 : D % 4 ≠ 0 := by omega
    simp [h, h0]
  · have h0 : D % 4 ≠ 0 := by omega
    simp [h, h0]

/-- A prime with nonzero splitting symbol does not divide `D`: for odd `p` the
Legendre symbol of a multiple of `p` vanishes, and an even `D` is
`≢ 1, 5 (mod 8)`. -/
theorem not_dvd_of_kroneckerAtPrime_ne_zero [Fact p.Prime] (hK : kroneckerAtPrime D p ≠ 0) :
    ¬ (p : ℤ) ∣ D := by
  intro h
  refine hK ?_
  rcases eq_or_ne p 2 with rfl | hp2
  · have h2 : (2 : ℤ) ∣ D := by exact_mod_cast h
    rw [kroneckerAtPrime_two, if_neg (by omega), if_neg (by omega)]
  · exact (kroneckerAtPrime_eq_zero_iff_of_ne_two hp2).mpr h

/-- An inert prime does not divide `D`. -/
theorem IsInert.not_dvd [Fact p.Prime] (h : IsInert D p) : ¬ (p : ℤ) ∣ D :=
  not_dvd_of_kroneckerAtPrime_ne_zero (by rw [h]; norm_num)

/-- A split prime does not divide `D`. -/
theorem IsSplit.not_dvd [Fact p.Prime] (h : IsSplit D p) : ¬ (p : ℤ) ∣ D :=
  not_dvd_of_kroneckerAtPrime_ne_zero (by rw [h]; norm_num)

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
    (hD : IsFundamentalDiscriminant D) : kroneckerAtPrime D 2 = 0 ↔ D % 4 = 0 :=
  kroneckerAtPrime_two_eq_zero_iff_of_emod_four hD.emod_four

end QuadraticOrder
