import QuadraticOrder.InvertibleCount.Uniform
import QuadraticOrder.MaximalCase

/-!
# Invertible ideals at a conductor prime: the torus factor (thesis §3.4)

**Thesis.** §3.4 records an observation attributed to Bianca Viray: for `m ≥ 2w` the
number of invertible ideals of norm `p^m` in `𝒪_d` differs from the number of ideals of
norm `p^{m−2w}` in the maximal order by the number of points of `ℙ¹`, `𝔾_a` or `𝔾_m` over
`ℤ/p^w`, according as `p` is inert, ramified or split, and asks whether this is a
coincidence.  It is not: the factor is the index `[𝒪_{K,p}^× : 𝒪_p^×]`, the number of
points of the torus `T = R_{𝒪_K/ℤ}𝔾_m/𝔾_m` over `ℤ/p^w`.

**Human-readable companion.** `proofs/q-3-0-1.md`, Proposition E and Part 6.

**This file states/proves**, with `w = padicValNat p f`:

* `kroneckerAtPrime_trichotomy` — the splitting symbol is `0`, `−1` or `1`
* `torusCard D p w` — `#T(ℤ/p^w) = p^{w−1}(p − (D/p))`, as a natural number, with its
  three values `torusCard_of_ramified`, `torusCard_of_inert`, `torusCard_of_split` and
  the uniform formula `torusCard_cast`
* `invertibleIdealCount_prime_pow_eq_torusCard_mul` — for `m ≥ 2w`,
  `R_d(p^m) = #T(ℤ/p^w) · r_D(p^{m−2w})`

**Proof strategy.** The companion proves the product form structurally, through the
surjection `𝔟 ↦ p^{−w}𝔟𝒪_K` whose fibres are torsors under `𝒪_{K,p}^×/𝒪_p^×`.  Here it
is derived from counts that are already proved: the `p`-uniform invertible counts of
`InvertibleCount/Uniform.lean` on one side and Proposition 3.1.1
(`maximalIdealCount_*`) on the other, case by case in the splitting type.  The torsor
structure itself is not formalized.

**Divergence from thesis.** The thesis states the observation for the regime it had
computed and leaves the explanation open.  The statement here holds for every prime,
including `p = 2`, and for every `m ≥ 2w`; below the threshold the count is
`invertibleIdealCount_prime_pow_of_lt_two_mul`.

**Status.** Research layer (WP-L, item L3; WP-M).  Proved; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-- The splitting symbol of a prime takes one of the three values `0`, `−1`, `1`:
every prime is ramified, inert or split. -/
theorem kroneckerAtPrime_trichotomy (D : ℤ) (p : ℕ) [Fact p.Prime] :
    IsRamified D p ∨ IsInert D p ∨ IsSplit D p := by
  change kroneckerAtPrime D p = 0 ∨ kroneckerAtPrime D p = -1 ∨ kroneckerAtPrime D p = 1
  by_cases hp2 : p = 2
  · subst hp2
    rw [kroneckerAtPrime_two]
    split_ifs <;> simp
  · rw [kroneckerAtPrime_of_ne_two hp2]
    by_cases h0 : ((D : ℤ) : ZMod p) = 0
    · exact Or.inl ((legendreSym.eq_zero_iff p D).mpr h0)
    · rcases legendreSym.eq_one_or_neg_one p h0 with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)

/-- `#T(ℤ/p^w)` for the torus `T = R_{𝒪_K/ℤ}𝔾_m/𝔾_m` of the field of discriminant `D`:
the index `[𝒪_{K,p}^× : (ℤ_p + p^w𝒪_{K,p})^×] = p^{w−1}(p − (D/p))`.  It is the number
of points over `ℤ/p^w` of `𝔾_a` (`p` ramified), `ℙ¹` (inert) or `𝔾_m` (split). -/
noncomputable def torusCard (D : ℤ) (p : ℕ) [Fact p.Prime] (w : ℕ) : ℕ :=
  if kroneckerAtPrime D p = 0 then p ^ w
  else if kroneckerAtPrime D p = -1 then p ^ w + p ^ (w - 1)
  else p ^ w - p ^ (w - 1)

/-- Ramified `p`: `#T(ℤ/p^w) = p^w = #𝔾_a(ℤ/p^w)`. -/
theorem torusCard_of_ramified [Fact p.Prime] (hK : IsRamified D p) (w : ℕ) :
    torusCard D p w = p ^ w :=
  if_pos hK

/-- Inert `p`: `#T(ℤ/p^w) = p^w + p^{w−1} = #ℙ¹(ℤ/p^w)`. -/
theorem torusCard_of_inert [Fact p.Prime] (hK : IsInert D p) (w : ℕ) :
    torusCard D p w = p ^ w + p ^ (w - 1) := by
  have h0 : kroneckerAtPrime D p ≠ 0 := by rw [show kroneckerAtPrime D p = -1 from hK]; decide
  rw [torusCard, if_neg h0, if_pos hK]

/-- Split `p`: `#T(ℤ/p^w) = p^w − p^{w−1} = #𝔾_m(ℤ/p^w)`. -/
theorem torusCard_of_split [Fact p.Prime] (hK : IsSplit D p) (w : ℕ) :
    torusCard D p w = p ^ w - p ^ (w - 1) := by
  have h0 : kroneckerAtPrime D p ≠ 0 := by rw [show kroneckerAtPrime D p = 1 from hK]; decide
  have h1 : kroneckerAtPrime D p ≠ -1 := by rw [show kroneckerAtPrime D p = 1 from hK]; decide
  rw [torusCard, if_neg h0, if_neg h1]

/-- The uniform formula `#T(ℤ/p^w) = p^{w−1}·(p − (D/p))` for `w ≥ 1`, in `ℤ`. -/
theorem torusCard_cast [Fact p.Prime] (D : ℤ) {w : ℕ} (hw : 1 ≤ w) :
    (torusCard D p w : ℤ) = (p : ℤ) ^ (w - 1) * ((p : ℤ) - kroneckerAtPrime D p) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have hle : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  rcases kroneckerAtPrime_trichotomy D p with hK | hK | hK
  · rw [torusCard_of_ramified hK, show kroneckerAtPrime D p = 0 from hK]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [torusCard_of_inert hK, show kroneckerAtPrime D p = -1 from hK]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [torusCard_of_split hK, show kroneckerAtPrime D p = 1 from hK]
    simp only [Nat.add_sub_cancel]
    rw [Nat.cast_sub hle]
    push_cast
    ring

/-- **Proposition E, product form** (`proofs/q-3-0-1.md`; the observation of thesis
§3.4).  At a conductor prime `p`, with `w = v_p(f)`, and for `m ≥ 2w`: the number of
invertible ideals of `𝒪_d` of norm `p^m` is `#T(ℤ/p^w)` times the number of ideals of
the maximal order `𝒪_D` of norm `p^{m−2w}`.  Uniform in `p`, including `p = 2`. -/
theorem invertibleIdealCount_prime_pow_eq_torusCard_mul [Fact p.Prime]
    [ConductorPrimeSetup d D f p] {m : ℕ} (hm : 2 * padicValNat p f ≤ m) :
    invertibleIdealCount d (p ^ m) =
      torusCard D p (padicValNat p f) * idealCount D (p ^ (m - 2 * padicValNat p f)) := by
  have hD : IsFundamentalDiscriminant D :=
    ConductorPrimeSetup.D_fund (d := d) (D := D) (f := f) (p := p)
  rcases kroneckerAtPrime_trichotomy D p with hK | hK | hK
  · -- ramified: `p^w · 1`
    rw [invertibleIdealCount_prime_pow_of_ramified hK hm, torusCard_of_ramified hK,
      maximalIdealCount_ramified hD hK, mul_one]
  · -- inert: `(p^w + p^{w−1}) · [m − 2w even]`, and `m − 2w` is even iff `m` is
    have hev : Even (m - 2 * padicValNat p f) ↔ Even m := by
      rw [Nat.even_sub hm]
      simp
    rw [invertibleIdealCount_prime_pow_of_inert hK hm, torusCard_of_inert hK,
      maximalIdealCount_inert hD hK]
    by_cases he : Even m
    · rw [if_pos he, if_pos (hev.mpr he), mul_one]
    · rw [if_neg he, if_neg (fun h => he (hev.mp h)), mul_zero]
  · -- split: `(p^w − p^{w−1}) · (m − 2w + 1)`
    rw [invertibleIdealCount_prime_pow_of_split hK hm, torusCard_of_split hK,
      maximalIdealCount_split hD hK]
    congr 1
    omega

end QuadraticOrder
