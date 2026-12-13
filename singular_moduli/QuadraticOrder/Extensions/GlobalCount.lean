import QuadraticOrder.Extensions.GlobalFormula
import QuadraticOrder.Extensions.LatticeTree.Invariants

/-!
# The count of simultaneous optimal embeddings for two discriminants

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
`LatticeTree/Invariants.lean` counts the vertices of the lattice tree at which two matrices
over `ℤ_p` are both optimally embedded, when their discriminants are given in the form
`d_i = p^(2 w_i) D_i` with `D_i` of a known type at `p`.  This file produces that form
from `d_i` alone, with the functions `conductorExp`, `maximalDisc`, `localType` by which
`Extensions/GlobalFormula.lean` computes the right-hand side of Theorem F of
`proofs/q-3-0-1.md`, and restates the count with them.

**Human-readable companion.** `proofs/thm-global-count.md`: Proposition 1, Theorem 2,
Proposition 3 and Proposition 4.

**This file proves** (in the namespace `QuadraticOrder`):

* `conductorExpAux_le`, `conductorExpAux_spec`, `not_of_conductorExpAux_lt` — the function
  `conductorExpAux d p n` is the largest `k ≤ n` with `k = 0` or `d / p^(2k) ≡ 0, 1 (mod 4)`
* `two_mul_conductorExp_le`, `pow_conductorExp_dvd`, `eq_pow_mul_maximalDisc`,
  `maximalDisc_ne_zero`, `maximalDisc_emod_four` — Proposition 1 (1): `d = p^(2w) d̃`, and
  `d̃ ≡ 0, 1 (mod 4)` if `d` is
* `not_emod_four_of_maximalDisc_eq` — (1.1): if `d̃ = p² e` then `e ≢ 0, 1 (mod 4)`
* `exists_isFundamentalAtInt_maximalDisc`, `isFundamentalAtInt_maximalDisc` —
  Proposition 1 (2): `d̃` is of type `localType d p` at `p`
* `mul_sq_emod_four`, `conductorExp_eq_padicValNat` — Proposition 1 (3): for `d = D f²`
  with `D` a fundamental discriminant and `f ≠ 0`, `conductorExp d p = v_p(f)`
* `four_dvd_mul_sub_sq`, `four_mul_mInvariant`, `mInvariant_ne_zero`,
  `ne_zero_of_mem_admissibleX` — the number `m = (d₁ d₂ - x²)/4` of Theorem 2
* `HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX` — **Theorem 2**: the count
  is `localFactor p (localType d₁ p) (conductorExp d₁ p) (localType d₂ p)
  (conductorExp d₂ p) (primeVal p m)`
* `HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt` — the same count is
  `localFactorAt d₁ d₂ x p` when `hilbertSym p d₁ (-m) = 1`
* `sphere_zero`, `sideCount_zero`, `localFactor_zero` — Proposition 3: `localFactor` is `1`
  for `μ = 0`, except for two lines with `w₁ = w₂ = 0` at `p = 2`
* `localFactor_eq_one_of_not_dvd`, `HasInvariants.ncard_setOf_isOptimalAt_eq_one` — the
  last assertion of Theorem 2: the count is `1` when `p ∤ m`
* `sq_emod_eight_of_odd`, `sq_emod_four_of_odd`, `sq_sub_one_ediv_eight_emod_two`,
  `exists_eq_pow_mul_of_ne_zero`, `primeVal_natAbs_pow_mul`, `pow_mul_ediv_pow`,
  `legendreEuler_eq_one_or_neg_one`, `legendreEuler_mul_sq` — the arithmetic used for
  Propositions 1 and 4: squares of odd integers, the decomposition `a = p^k u`
* `hilbertSym_comm`, `hilbertSym_eq_one_or_neg_one`, `hilbertSym_mul_sq_left`,
  `hilbertSym_mul_sq_right`, `hilbertSym_eq_one_of_not_dvd` — Proposition 4: the formula
  `hilbertSym` is symmetric, takes the values `±1`, does not change when an argument is
  multiplied by a nonzero square, and is `1` at an odd prime dividing neither argument
* two instances of Theorem 2, as `example`s: one pair of integer matrices with a conductor,
  read at `p = 3` (which does not divide `m`) and at `p = 2` (which does)

**Proof strategy.** As in the companion.  Proposition 1 is read off the recursion
`conductorExpAux`: its value satisfies the congruence (`conductorExpAux_spec`) and no
larger `k` does (`not_of_conductorExpAux_lt`); (1.1) is the second statement applied to
`k = w + 1`.  The type of `d̃` is found as in the companion (odd `p`: `p² ∤ d̃`; `p = 2`:
`d̃` modulo `8` or `16`) and identified with `localType d p` through (8.5) of
`proofs/thm-tree-dictionary.md`.  Theorem 2 is `HasInvariants.ncard_setOf_isOptimalAt`
with these data.  Proposition 3 evaluates `localFactor` at `μ = 0`: its first branch
(`μ < 2 (w₁ + w₂) + e₁ + e₂`) is case (I) of the companion when `w₁ + w₂ > 0`, and for
`w₁ = w₂ = 0` the nine pairs of types are case (II).  Proposition 4 writes the arguments
as `p^α u` with `u` prime to `p` (`exists_eq_pow_mul_of_ne_zero`), which evaluates the
valuation and the quotient in the definition of `hilbertSym` (`primeVal_natAbs_pow_mul`,
`pow_mul_ediv_pow`), and then compares the formulas.

**Divergence from thesis.** Not in the thesis.  The Hilbert symbol is used only through
its formula `hilbertSym`; that the formula is the Hilbert symbol is not used.  The
hypotheses `d_i ≠ 0` of Theorem 2 are not needed: `x² < d₁ d₂` implies them.

**Status.** WP-N (N7c) proved.
-/

namespace QuadraticOrder

open Matrix

/-! ### The conductor exponent: Proposition 1 (1) -/

/-- The value of `conductorExpAux d p n` is at most `n`. -/
theorem conductorExpAux_le (d : ℤ) (p : ℕ) : ∀ n : ℕ, conductorExpAux d p n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    rw [conductorExpAux]
    split_ifs
    · exact le_rfl
    · exact (conductorExpAux_le d p n).trans (Nat.le_succ n)

/-- If `k = conductorExpAux d p n` is not zero, then `d / p^(2k)` is `0` or `1` modulo
`4`. -/
theorem conductorExpAux_spec (d : ℤ) (p : ℕ) : ∀ n : ℕ, conductorExpAux d p n ≠ 0 →
    d / ((p ^ (2 * conductorExpAux d p n) : ℕ) : ℤ) % 4 = 0 ∨
      d / ((p ^ (2 * conductorExpAux d p n) : ℕ) : ℤ) % 4 = 1
  | 0 => fun h => absurd rfl h
  | n + 1 => by
    rw [conductorExpAux]
    split_ifs with h
    · exact fun _ => h
    · exact conductorExpAux_spec d p n

/-- Maximality of `conductorExpAux d p n`: for `conductorExpAux d p n < k ≤ n` the number
`d / p^(2k)` is neither `0` nor `1` modulo `4`. -/
theorem not_of_conductorExpAux_lt (d : ℤ) (p : ℕ) : ∀ n k : ℕ, conductorExpAux d p n < k →
    k ≤ n → ¬(d / ((p ^ (2 * k) : ℕ) : ℤ) % 4 = 0 ∨ d / ((p ^ (2 * k) : ℕ) : ℤ) % 4 = 1)
  | 0 => fun k h hk => by omega
  | n + 1 => by
    intro k
    rw [conductorExpAux]
    split_ifs with h
    · intro h1 h2
      omega
    · intro h1 h2
      rcases Nat.lt_or_ge n k with h3 | h3
      · have hk : k = n + 1 := by omega
        rw [hk]
        exact h
      · exact not_of_conductorExpAux_lt d p n k h1 h3

/-- **Proposition 1 (1) of `proofs/thm-global-count.md`.**  If `d ≡ 0, 1 (mod 4)`, then
`d̃ = maximalDisc d p` is again `≡ 0, 1 (mod 4)`: for `w = 0` it is `d`, and for `w > 0`
this is the condition that defines `w`. -/
theorem maximalDisc_emod_four {d : ℤ} {p : ℕ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    maximalDisc d p % 4 = 0 ∨ maximalDisc d p % 4 = 1 := by
  by_cases h : conductorExp d p = 0
  · unfold maximalDisc
    rw [h]
    simpa using hd
  · exact conductorExpAux_spec d p _ h

variable {p : ℕ} [Fact p.Prime]

/-- Twice the conductor exponent is at most the valuation: `2 w ≤ v_p(d)`. -/
theorem two_mul_conductorExp_le (d : ℤ) :
    2 * conductorExp d p ≤ padicValNat p d.natAbs := by
  have h := conductorExpAux_le d p (primeVal p d.natAbs / 2)
  rw [primeVal_eq_padicValNat] at h
  unfold conductorExp
  rw [primeVal_eq_padicValNat]
  omega

/-- `p^(2w)` divides `d`, for `w = conductorExp d p`. -/
theorem pow_conductorExp_dvd (d : ℤ) : (p : ℤ) ^ (2 * conductorExp d p) ∣ d := by
  have h : p ^ (2 * conductorExp d p) ∣ d.natAbs :=
    (pow_dvd_pow p (two_mul_conductorExp_le d)).trans pow_padicValNat_dvd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact h

/-- **Proposition 1 (1) of `proofs/thm-global-count.md`.**  Every integer `d` is
`p^(2w) d̃` with `w = conductorExp d p` the conductor exponent and `d̃ = maximalDisc d p`. -/
theorem eq_pow_mul_maximalDisc (d : ℤ) :
    d = (p : ℤ) ^ (2 * conductorExp d p) * maximalDisc d p := by
  unfold maximalDisc
  rw [Nat.cast_pow, Int.mul_ediv_cancel' (pow_conductorExp_dvd d)]

/-- `d̃ = maximalDisc d p` is not zero when `d` is not. -/
theorem maximalDisc_ne_zero {d : ℤ} (hd : d ≠ 0) : maximalDisc d p ≠ 0 := by
  intro h
  apply hd
  rw [eq_pow_mul_maximalDisc (p := p) d, h, mul_zero]

/-- **(1.1) of `proofs/thm-global-count.md`: maximality.**  If `d̃ = maximalDisc d p` is
`p² e`, then `e` is neither `0` nor `1` modulo `4`: otherwise `w + 1` would be a larger
conductor exponent. -/
theorem not_emod_four_of_maximalDisc_eq {d e : ℤ} (hd : d ≠ 0)
    (he : maximalDisc d p = (p : ℤ) ^ 2 * e) : ¬(e % 4 = 0 ∨ e % 4 = 1) := by
  -- `d = p^(2(w+1)) e`
  have hde : d = ((p ^ (2 * (conductorExp d p + 1)) : ℕ) : ℤ) * e := by
    conv_lhs => rw [eq_pow_mul_maximalDisc (p := p) d, he]
    push_cast
    ring
  -- so `w + 1 ≤ v_p(d) / 2`
  have hle : conductorExp d p + 1 ≤ primeVal p d.natAbs / 2 := by
    have h1 : p ^ (2 * (conductorExp d p + 1)) ∣ d.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
      exact ⟨e, hde⟩
    have h2 := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hd)).mp h1
    rw [primeVal_eq_padicValNat]
    omega
  -- and `w + 1` fails the condition that defines `w`
  have hmax := not_of_conductorExpAux_lt d p (primeVal p d.natAbs / 2) (conductorExp d p + 1)
    (Nat.lt_succ_self _) hle
  have hq : d / ((p ^ (2 * (conductorExp d p + 1)) : ℕ) : ℤ) = e := by
    have h := Int.mul_ediv_cancel_left e
      (a := ((p ^ (2 * (conductorExp d p + 1)) : ℕ) : ℤ))
      (by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rwa [← hde] at h
  rwa [hq] at hmax

/-! ### The type of `d̃`: Proposition 1 (2) -/

omit [Fact p.Prime] in
/-- The square of an odd integer is `1` modulo `8`. -/
theorem sq_emod_eight_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have h2 : k * (k + 1) % 2 = 0 := Int.even_iff.mp (Int.even_mul_succ_self k)
  omega

omit [Fact p.Prime] in
/-- The square of an odd integer is `1` modulo `4`. -/
theorem sq_emod_four_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  have h := sq_emod_eight_of_odd ha
  omega

/-- **Proposition 1 (2) of `proofs/thm-global-count.md`, existence of a type.**  For
`d ≠ 0` with `d ≡ 0, 1 (mod 4)`, the integer `d̃ = maximalDisc d p` has a type at `p`.
For odd `p`: the Legendre symbol is `±1` if `p ∤ d̃`, and `p² ∤ d̃` if `p ∣ d̃`.  For
`p = 2`: `d̃` odd is `1` or `5` modulo `8`, and `d̃` even is `8` or `12` modulo `16`. -/
theorem exists_isFundamentalAtInt_maximalDisc {d : ℤ} (hd : d ≠ 0)
    (hd4 : d % 4 = 0 ∨ d % 4 = 1) : ∃ t, IsFundamentalAtInt p (maximalDisc d p) t := by
  have h4 := maximalDisc_emod_four (p := p) hd4
  have hmax := fun e => not_emod_four_of_maximalDisc_eq (p := p) (e := e) hd
  generalize maximalDisc d p = D at h4 hmax
  by_cases hp : p = 2
  · -- `p = 2`: `D` odd is `1` or `5` modulo `8`; `D` even is `4 e` with `e ≡ 2, 3 (mod 4)`
    have h : D % 8 = 1 ∨ D % 8 = 5 ∨ D % 16 = 8 ∨ D % 16 = 12 := by
      rcases h4 with h4 | h4
      · have := hmax (D / 4) (by rw [hp]; norm_num; omega)
        omega
      · omega
    rcases h with h | h | h
    · exact ⟨.line, by simpa only [IsFundamentalAtInt, if_pos hp] using h⟩
    · exact ⟨.vertex, by simpa only [IsFundamentalAtInt, if_pos hp] using h⟩
    · refine ⟨.edge, ?_⟩
      simp only [IsFundamentalAtInt, if_pos hp, Int.ModEq]
      omega
  · by_cases h0 : (D : ZMod p) = 0
    · -- `p ∣ D`: then `p² ∤ D`, because `D = p² e` gives `e ≡ D (mod 4)`, against (1.1)
      refine ⟨.edge, ?_⟩
      simp only [IsFundamentalAtInt, if_neg hp]
      refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0, ?_⟩
      rintro ⟨e, he⟩
      have hodd : (p : ℤ) % 2 = 1 := by
        have := (Fact.out : p.Prime).eq_two_or_odd
        omega
      have hsq := sq_emod_four_of_odd hodd
      apply hmax e he
      have : D % 4 = e % 4 := by
        rw [he, Int.mul_emod, hsq, one_mul, Int.emod_emod_of_dvd _ (dvd_refl 4)]
      omega
    · -- `p ∤ D`: the Legendre symbol is `1` or `-1`
      rcases legendreSym.eq_one_or_neg_one p h0 with h | h
      · exact ⟨.line, by simpa only [IsFundamentalAtInt, if_neg hp] using h⟩
      · exact ⟨.vertex, by simpa only [IsFundamentalAtInt, if_neg hp] using h⟩

/-- **Proposition 1 (2) of `proofs/thm-global-count.md`.**  For `d ≠ 0` with
`d ≡ 0, 1 (mod 4)`, the integer `d̃ = maximalDisc d p` is of type `localType d p` at `p`:
the type that `d̃` has is the one read off its symbol `χ_p(d̃)`. -/
theorem isFundamentalAtInt_maximalDisc {d : ℤ} (hd : d ≠ 0) (hd4 : d % 4 = 0 ∨ d % 4 = 1) :
    IsFundamentalAtInt p (maximalDisc d p) (localType d p) := by
  obtain ⟨t, ht⟩ := exists_isFundamentalAtInt_maximalDisc (p := p) hd hd4
  rw [localType_eq]
  cases t
  · -- vertex: the symbol is `-1`
    have h := (isFundamentalAtInt_vertex_iff _).mp ht
    rw [h]
    simpa using ht
  · -- edge: the symbol is `0`
    have h := ht.kroneckerAtPrime_eq_zero
    rw [h]
    simpa using ht
  · -- line: the symbol is `1`
    have h := (isFundamentalAtInt_line_iff _).mp ht
    rw [h]
    simpa using ht

/-! ### The conductor exponent of `D f²`: Proposition 1 (3) -/

omit [Fact p.Prime] in
/-- If `D ≡ 0, 1 (mod 4)`, then `D g² ≡ 0, 1 (mod 4)` for every integer `g`. -/
theorem mul_sq_emod_four {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (g : ℤ) :
    D * g ^ 2 % 4 = 0 ∨ D * g ^ 2 % 4 = 1 := by
  have hg : g ^ 2 % 4 = 0 ∨ g ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one g with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, g = 2 * k := ⟨g / 2, by omega⟩
      have : (2 * k) ^ 2 = 4 * (k * k) := by ring
      omega
    · exact Or.inr (sq_emod_four_of_odd h)
  rw [Int.mul_emod]
  rcases hD with h | h <;> rcases hg with h' | h' <;> rw [h, h'] <;> decide

/-- A nonzero integer is `p^k u` with `u` prime to `p`. -/
theorem exists_eq_pow_mul_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    ∃ (k : ℕ) (u : ℤ), a = (p : ℤ) ^ k * u ∧ ¬(p : ℤ) ∣ u := by
  have hfin : FiniteMultiplicity (p : ℤ) a := by
    rw [Int.finiteMultiplicity_iff]
    exact ⟨by simpa using (Fact.out : p.Prime).ne_one, ha⟩
  obtain ⟨u, hu, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, u, hu, hnd⟩

/-- The valuation of `p^k u`, for `u` prime to `p`, is `k`. -/
theorem primeVal_natAbs_pow_mul {u : ℤ} (hu : ¬(p : ℤ) ∣ u) (k : ℕ) :
    primeVal p ((p : ℤ) ^ k * u).natAbs = k := by
  have hp : p.Prime := Fact.out
  have hu0 : u.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    rintro rfl
    exact hu (dvd_zero _)
  have hu' : ¬p ∣ u.natAbs := fun h => hu (Int.natCast_dvd.mpr h)
  rw [primeVal_eq_padicValNat, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hu', add_zero]

/-- The quotient of `p^k u` by `p^k` is `u`. -/
theorem pow_mul_ediv_pow (u : ℤ) (k : ℕ) : (p : ℤ) ^ k * u / ((p ^ k : ℕ) : ℤ) = u := by
  rw [Nat.cast_pow]
  exact Int.mul_ediv_cancel_left u
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

/-- **Proposition 1 (3) of `proofs/thm-global-count.md`: the conductor exponent is the
valuation of the conductor.**  If `d = D f²` with `D` a fundamental discriminant and
`f ≠ 0`, then `conductorExp d p = v_p(f)`. -/
theorem conductorExp_eq_padicValNat {d D f : ℤ} (hD : IsFundamentalDiscriminant D)
    (hf : f ≠ 0) (hd : d = D * f ^ 2) : conductorExp d p = padicValNat p f.natAbs := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hD0 : D ≠ 0 := by
    rintro rfl
    rcases hD with ⟨h, -⟩ | ⟨-, -, h⟩ <;> norm_num at h
  have hd0 : d ≠ 0 := hd ▸ mul_ne_zero hD0 (pow_ne_zero 2 hf)
  have hd4 : d % 4 = 0 ∨ d % 4 = 1 := hd ▸ mul_sq_emod_four hD.emod_four f
  -- `f = p^a g` with `p ∤ g`, and `d = p^(2a) E` with `E = D g² ≡ 0, 1 (mod 4)`
  obtain ⟨a, g, rfl, hg⟩ := exists_eq_pow_mul_of_ne_zero (p := p) hf
  rw [← primeVal_eq_padicValNat, primeVal_natAbs_pow_mul hg]
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = D * g ^ 2 := ⟨_, rfl⟩
  have hE4 : E % 4 = 0 ∨ E % 4 = 1 := hE ▸ mul_sq_emod_four hD.emod_four g
  have hdE : d = (p : ℤ) ^ (2 * a) * E := by
    rw [hd, hE]
    ring
  -- `a ≤ w`: the number `a` satisfies the condition of which `w` is the largest solution
  have hle : a ≤ conductorExp d p := by
    by_contra hlt
    have h2 : a ≤ primeVal p d.natAbs / 2 := by
      have h1 : p ^ (2 * a) ∣ d.natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs, Nat.cast_pow]
        exact ⟨E, hdE⟩
      have h2 := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hd0)).mp h1
      rw [primeVal_eq_padicValNat]
      omega
    have hq : d / ((p ^ (2 * a) : ℕ) : ℤ) = E := by
      have h := pow_mul_ediv_pow (p := p) E (2 * a)
      rwa [← hdE] at h
    exact not_of_conductorExpAux_lt d p _ a (not_le.mp hlt) h2 (hq ▸ hE4)
  -- `w ≤ a`: otherwise `E = p² (p^(2j) d̃)`
  refine le_antisymm ?_ hle
  by_contra hlt
  obtain ⟨j, hj⟩ : ∃ j, conductorExp d p = a + 1 + j := ⟨conductorExp d p - a - 1, by omega⟩
  have hEeq : E = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * j) * maximalDisc d p) := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * a) hp0)
    calc (p : ℤ) ^ (2 * a) * E = d := hdE.symm
      _ = (p : ℤ) ^ (2 * conductorExp d p) * maximalDisc d p := eq_pow_mul_maximalDisc d
      _ = _ := by rw [hj]; ring
  by_cases hp2 : p = 2
  · -- `p = 2`: `E/4 = 4^j d̃ ≡ 0, 1 (mod 4)`, but `E/4 = (D/4) g² ≡ D/4 ≡ 2, 3 (mod 4)`
    have hg2 : g % 2 = 1 := by
      have : ¬(2 : ℤ) ∣ g := by simpa [hp2] using hg
      omega
    have hgsq := sq_emod_four_of_odd hg2
    have hE' : E = 4 * ((2 : ℤ) ^ (2 * j) * maximalDisc d p) := by
      rw [hEeq, hp2]
      norm_num
    have hr : (2 : ℤ) ^ (2 * j) * maximalDisc d p % 4 = 0 ∨
        (2 : ℤ) ^ (2 * j) * maximalDisc d p % 4 = 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using maximalDisc_emod_four (p := p) hd4
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h4 : (2 : ℤ) ^ (2 * (i + 1)) = 4 * 2 ^ (2 * i) := by ring
        rw [h4, mul_assoc]
        omega
    have hDeven : D % 2 = 0 := by
      have h1 : D * g ^ 2 % 2 = 0 := by
        rw [← hE, hE']
        omega
      rw [Int.mul_emod] at h1
      have h2 : g ^ 2 % 2 = 1 := by omega
      rw [h2] at h1
      omega
    rcases hD with ⟨h, -⟩ | ⟨h4, -, h23⟩
    · omega
    · have hl : D / 4 * g ^ 2 % 4 = D / 4 % 4 := by
        rw [Int.mul_emod, hgsq, mul_one, Int.emod_emod_of_dvd _ (dvd_refl 4)]
      have hDk : D * g ^ 2 = 4 * (D / 4 * g ^ 2) := by
        have : D = 4 * (D / 4) := by omega
        conv_lhs => rw [this]
        ring
      rw [hE, hDk] at hE'
      omega
  · -- odd `p`: `p² ∣ D g²` and `p ∤ g` give `p² ∣ D`
    have hdvd : (p : ℤ) ^ 2 ∣ D * g ^ 2 := ⟨_, hE ▸ hEeq⟩
    exact hD.not_sq_dvd_of_ne_two Fact.out hp2
      (hprime.pow_dvd_of_dvd_mul_right 2 (fun h => hg (hprime.dvd_of_dvd_pow h)) hdvd)

/-! ### The count for two discriminants: Theorem 2 -/

/-- For `d₁, d₂ ≡ 0, 1 (mod 4)` and `x ≡ d₁ d₂ (mod 2)`, the number `d₁ d₂ - x²` is
divisible by `4`: both terms are `1` modulo `4` if `d₁ d₂` is odd, and both are divisible
by `4` if it is even. -/
theorem four_dvd_mul_sub_sq {d₁ d₂ x : ℤ} (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x % 2 = d₁ * d₂ % 2) :
    (d₁ * d₂ - x * x) % 4 = 0 := by
  have h2 : d₁ * d₂ % 2 = d₁ % 4 * (d₂ % 4) % 2 := by
    rw [Int.mul_emod, ← Int.emod_emod_of_dvd d₁ (by norm_num : (2 : ℤ) ∣ 4),
      ← Int.emod_emod_of_dvd d₂ (by norm_num : (2 : ℤ) ∣ 4), ← Int.mul_emod]
  have h4 : (d₁ * d₂ - x * x) % 4 = (d₁ % 4 * (d₂ % 4) - x % 4 * (x % 4)) % 4 := by
    rw [Int.sub_emod, Int.mul_emod d₁, Int.mul_emod x, ← Int.sub_emod]
  have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rw [h4]
  rw [h2] at hx
  rcases hd₁ with h₁ | h₁ <;> rcases hd₂ with h₂ | h₂ <;>
    rcases hx4 with h | h | h | h <;> rw [h₁, h₂] at hx <;> rw [h₁, h₂, h] <;>
    first | rfl | omega

variable {d₁ d₂ x : ℤ}

/-- **Theorem 2 of `proofs/thm-global-count.md`, the number `m`.**  For
`d₁, d₂ ≡ 0, 1 (mod 4)` and `x` with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`, the natural number
`m = mInvariant d₁ d₂ x` satisfies `4 m = d₁ d₂ - x²`. -/
theorem four_mul_mInvariant (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) : 4 * (mInvariant d₁ d₂ x : ℤ) = d₁ * d₂ - x ^ 2 := by
  obtain ⟨hlt, hpar⟩ := mem_admissibleX.mp hx
  have h4 := four_dvd_mul_sub_sq hd₁ hd₂ hpar
  unfold mInvariant
  rw [sq]
  omega

/-- **Theorem 2 of `proofs/thm-global-count.md`, the number `m`.**  For
`d₁, d₂ ≡ 0, 1 (mod 4)` and `x` with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`, the number
`m = mInvariant d₁ d₂ x` is not zero. -/
theorem mInvariant_ne_zero (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) : mInvariant d₁ d₂ x ≠ 0 := by
  have h := four_mul_mInvariant hd₁ hd₂ hx
  obtain ⟨hlt, -⟩ := mem_admissibleX.mp hx
  intro h0
  rw [h0, sq] at h
  omega

/-- For `x` with `x² < d₁ d₂`, neither `d₁` nor `d₂` is zero. -/
theorem ne_zero_of_mem_admissibleX (hx : x ∈ admissibleX d₁ d₂) : d₁ ≠ 0 ∧ d₂ ≠ 0 := by
  obtain ⟨hlt, -⟩ := mem_admissibleX.mp hx
  have h0 : 0 ≤ x * x := mul_self_nonneg x
  constructor <;> rintro rfl <;> simp at hlt <;> omega

variable {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]}

/-- **Theorem 2 of `proofs/thm-global-count.md`: the count for two discriminants.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)` be integers and `x` an integer with `x² < d₁ d₂` and
`x ≡ d₁ d₂ (mod 2)`, and put `m = (d₁ d₂ - x²)/4`.  Let `τ₁, τ₂ ∈ M₂(ℤ_p)` be any two
matrices of discriminants `d₁, d₂` with `2 tr(τ₁ τ₂) - tr τ₁ tr τ₂ = x`.  Then the number of
vertices of the lattice tree at which `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded
is `N_p(t₁, w₁; t₂, w₂; v_p(m))`, where `w_i = conductorExp d_i p` is the conductor
exponent of `d_i` at `p` and `t_i = localType d_i p` its type. -/
theorem HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX
    (h : HasInvariants τ₁ τ₂ d₁ d₂ x) (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard =
      localFactor p (localType d₁ p) (conductorExp d₁ p) (localType d₂ p) (conductorExp d₂ p)
        (primeVal p (mInvariant d₁ d₂ x)) := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_mem_admissibleX hx
  -- Proposition 1 gives `d_i = p^(2 w_i) d̃_i` with `d̃_i` of type `t_i`; `4 m = d₁ d₂ - x²`
  rw [h.ncard_setOf_isOptimalAt (eq_pow_mul_maximalDisc d₁)
    (isFundamentalAtInt_maximalDisc h₁ hd₁) (eq_pow_mul_maximalDisc d₂)
    (isFundamentalAtInt_maximalDisc h₂ hd₂) (four_mul_mInvariant hd₁ hd₂ hx)
    (by exact_mod_cast mInvariant_ne_zero hd₁ hd₂ hx), padicValInt.of_nat,
    primeVal_eq_padicValNat]

/-- **Theorem 2 with the Hilbert condition: the count is the factor `N_p(m_x)` of
Definition 1 of `proofs/q-3-0-1.md`.**  In the situation of
`HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX`, if moreover
`hilbertSym p d₁ (-m) = 1`, the number of vertices at which both matrices are optimally
embedded is `localFactorAt d₁ d₂ x p`. -/
theorem HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt
    (h : HasInvariants τ₁ τ₂ d₁ d₂ x) (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂)
    (hs : hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard = localFactorAt d₁ d₂ x p := by
  rw [localFactorAt, if_pos hs, h.ncard_setOf_isOptimalAt_of_mem_admissibleX hd₁ hd₂ hx]

/-! ### The factor for `μ = 0`: Proposition 3 -/

omit [Fact p.Prime] in
/-- The sphere of radius `0` is a point: `σ_k(0) = 1`. -/
theorem sphere_zero (p k : ℕ) : sphere p k 0 = 1 := by
  simp [sphere]

omit [Fact p.Prime] in
/-- The terms `S_i` and `S'_i` of the closed form vanish when their first distance is
`0`. -/
theorem sideCount_zero (p : ℕ) (t : LocusType) (w b : ℕ) : sideCount p t w 0 b = 0 := by
  cases t <;> simp [sideCount]

omit [Fact p.Prime] in
/-- **Proposition 3 of `proofs/thm-global-count.md`: the local factor for `μ = 0`.**
`N_p(t₁, w₁; t₂, w₂; 0) = 1` for all types and all `w₁, w₂`, except when `p = 2`, both
types are lines and `w₁ = w₂ = 0` (where no position is defined and the value is `0`). -/
theorem localFactor_zero (p : ℕ) (t₁ t₂ : LocusType) (w₁ w₂ : ℕ)
    (h : ¬(p = 2 ∧ t₁ = .line ∧ t₂ = .line ∧ w₁ = 0 ∧ w₂ = 0)) :
    localFactor p t₁ w₁ t₂ w₂ 0 = 1 := by
  by_cases hw : w₁ + w₂ = 0
  · -- case (II): `w₁ = w₂ = 0`, the value is `σ_(a₁ + a₂)(0) = 1`
    obtain ⟨rfl, rfl⟩ : w₁ = 0 ∧ w₂ = 0 := by omega
    by_cases hl : t₁ = .line ∧ t₂ = .line
    · -- two lines: the hypothesis excludes `p = 2`
      obtain ⟨rfl, rfl⟩ := hl
      have hp : p ≠ 2 := fun hp => h ⟨hp, rfl, rfl, rfl, rfl⟩
      simp [localFactor, sphere_zero, hp]
    · cases t₁ <;> cases t₂ <;>
        simp [localFactor, sphere_zero, sideCount_zero, onLineCount] at hl ⊢
  · -- case (I) with `ξ = 0`: `B = 1` and `S₁ = S₂ = 0`
    have h1 : 0 < 2 * (w₁ + w₂) + (if t₁ = LocusType.edge then 1 else 0) +
        (if t₂ = LocusType.edge then 1 else 0) := by omega
    have h2 : ¬(0 / 2 = w₁ + w₂) := by omega
    simp only [localFactor]
    rw [if_pos h1, if_neg (by decide), if_neg (by omega), if_neg h2,
      if_pos ⟨by decide, by omega⟩]
    simp only [Nat.zero_div, sphere_zero, sideCount_zero, ite_self]

/-- **Theorem 2 of `proofs/thm-global-count.md`, last assertion, as a statement about the
closed form.**  For `d₁, d₂ ≡ 0, 1 (mod 4)` and `x` with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`:
if `p` does not divide `m = (d₁ d₂ - x²)/4`, the local factor with the data of `d₁`, `d₂`
at `p` is `1`.  The exception of Proposition 3 does not occur: `d₁ ≡ d₂ ≡ 1 (mod 8)` and
`x` odd make `m` even. -/
theorem localFactor_eq_one_of_not_dvd (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂)
    (hp : ¬p ∣ mInvariant d₁ d₂ x) :
    localFactor p (localType d₁ p) (conductorExp d₁ p) (localType d₂ p) (conductorExp d₂ p)
      (primeVal p (mInvariant d₁ d₂ x)) = 1 := by
  rw [primeVal_eq_padicValNat, padicValNat.eq_zero_of_not_dvd hp]
  apply localFactor_zero
  rintro ⟨rfl, h₁, h₂, hw₁, hw₂⟩
  -- two lines at `p = 2` with `w₁ = w₂ = 0`: `d₁ ≡ d₂ ≡ 1 (mod 8)`
  have key : ∀ d : ℤ, localType d 2 = .line → conductorExp d 2 = 0 → d % 8 = 1 := by
    intro d ht hw
    have hD : maximalDisc d 2 = d := by simp [maximalDisc, hw]
    by_contra hne
    have hk : kroneckerSym d 2 ≠ 1 := by
      simp only [kroneckerSym, if_pos, if_neg hne]
      split_ifs <;> decide
    rw [localType, hD, if_neg hk] at ht
    split_ifs at ht
  have e₁ := key d₁ h₁ hw₁
  have e₂ := key d₂ h₂ hw₂
  obtain ⟨-, hpar⟩ := mem_admissibleX.mp hx
  have h4 := four_mul_mInvariant hd₁ hd₂ hx
  -- `d₁ d₂ ≡ 1 (mod 8)`, `x` is odd and `x² ≡ 1 (mod 8)`, so `m` is even
  have h8 : d₁ * d₂ % 8 = 1 := by
    rw [Int.mul_emod, e₁, e₂]
    rfl
  have hx8 : x ^ 2 % 8 = 1 := sq_emod_eight_of_odd (by omega)
  exact hp (Nat.dvd_of_mod_eq_zero (by omega))

/-- **Theorem 2 of `proofs/thm-global-count.md`, last assertion.**  In the situation of
`HasInvariants.ncard_setOf_isOptimalAt_of_mem_admissibleX`, if `p` does not divide
`m = (d₁ d₂ - x²)/4`, there is exactly one vertex at which both matrices are optimally
embedded. -/
theorem HasInvariants.ncard_setOf_isOptimalAt_eq_one
    (h : HasInvariants τ₁ τ₂ d₁ d₂ x) (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂)
    (hp : ¬p ∣ mInvariant d₁ d₂ x) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard = 1 := by
  rw [h.ncard_setOf_isOptimalAt_of_mem_admissibleX hd₁ hd₂ hx,
    localFactor_eq_one_of_not_dvd hd₁ hd₂ hx hp]

/-! ### The Hilbert symbol, from its formula: Proposition 4 -/

omit [Fact p.Prime] in
/-- The parity of `ω(u) = (u² - 1)/8` depends only on `u` modulo `8`: if `u' = u + 8 k`,
then `ω(u') = ω(u) + 2 (k u + 4 k²)`. -/
theorem sq_sub_one_ediv_eight_emod_two {u u' : ℤ} (h : u' % 8 = u % 8) :
    (u' * u' - 1) / 8 % 2 = (u * u - 1) / 8 % 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, u' = u + 8 * k := ⟨(u' - u) / 8, by omega⟩
  have h1 : (u + 8 * k) * (u + 8 * k) = u * u + 16 * (k * u + 4 * (k * k)) := by ring
  rw [h1]
  omega

/-- The function `legendreEuler p` takes the values `1` and `-1` on the integers prime to
`p`. -/
theorem legendreEuler_eq_one_or_neg_one {v : ℤ} (hv : ¬(p : ℤ) ∣ v) :
    legendreEuler p v = 1 ∨ legendreEuler p v = -1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h0 : (v % (p : ℤ)).toNat ≠ 0 := by
    intro h
    have h1 := Int.emod_nonneg v hp0
    exact hv (Int.dvd_of_emod_eq_zero (by omega))
  unfold legendreEuler
  rw [if_neg h0]
  split_ifs <;> simp

/-- For odd `p`, the Legendre symbol `legendreEuler p` does not change when its argument is
multiplied by the square of an integer prime to `p`. -/
theorem legendreEuler_mul_sq (hp : p ≠ 2) (u : ℤ) {c : ℤ} (hc : ¬(p : ℤ) ∣ c) :
    legendreEuler p (u * c ^ 2) = legendreEuler p u := by
  have hc0 : (c : ZMod p) ≠ 0 := fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h)
  rw [legendreEuler_eq_legendreSym p hp, legendreEuler_eq_legendreSym p hp, legendreSym.mul,
    legendreSym.sq_one' p hc0, mul_one]

omit [Fact p.Prime] in
/-- **Proposition 4 (1) of `proofs/thm-global-count.md`: symmetry.**  The formula
`hilbertSym p a b` is unchanged when `a` and `b` are exchanged. -/
theorem hilbertSym_comm (p : ℕ) (a b : ℤ) : hilbertSym p a b = hilbertSym p b a := by
  simp only [hilbertSym]
  by_cases hp : p = 2
  · simp only [if_pos hp]
    rw [mul_comm ((a / _ - 1) / 2), add_right_comm]
  · simp only [if_neg hp]
    have e : (primeVal p a.natAbs % 2 = 1 ∧ primeVal p b.natAbs % 2 = 1 ∧ p % 4 = 3) ↔
        (primeVal p b.natAbs % 2 = 1 ∧ primeVal p a.natAbs % 2 = 1 ∧ p % 4 = 3) :=
      and_left_comm
    simp only [e]
    rw [mul_right_comm]

/-- **Proposition 4 (1) of `proofs/thm-global-count.md`: the values.**  For nonzero
integers `a`, `b` the formula `hilbertSym p a b` is `1` or `-1`: it is a product of
Legendre symbols of integers prime to `p` and of signs. -/
theorem hilbertSym_eq_one_or_neg_one {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym p a b = 1 ∨ hilbertSym p a b = -1 := by
  -- `a = p^α u`, `b = p^β v` with `u`, `v` prime to `p`
  obtain ⟨α, u, rfl, hu⟩ := exists_eq_pow_mul_of_ne_zero (p := p) ha
  obtain ⟨β, v, rfl, hv⟩ := exists_eq_pow_mul_of_ne_zero (p := p) hb
  simp only [hilbertSym, primeVal_natAbs_pow_mul hu, primeVal_natAbs_pow_mul hv,
    pow_mul_ediv_pow]
  rcases legendreEuler_eq_one_or_neg_one hu with h₁ | h₁ <;>
    rcases legendreEuler_eq_one_or_neg_one hv with h₂ | h₂ <;>
    rw [h₁, h₂] <;> split_ifs <;> simp

/-- **Proposition 4 (2) of `proofs/thm-global-count.md`, first argument.**  For nonzero
integers `a`, `c` and every integer `b`: `(a c², b)_p = (a, b)_p` for the formula
`hilbertSym`. -/
theorem hilbertSym_mul_sq_left {a c : ℤ} (ha : a ≠ 0) (hc : c ≠ 0) (b : ℤ) :
    hilbertSym p (a * c ^ 2) b = hilbertSym p a b := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨α, u, rfl, hu⟩ := exists_eq_pow_mul_of_ne_zero (p := p) ha
  obtain ⟨γ, c', rfl, hc'⟩ := exists_eq_pow_mul_of_ne_zero (p := p) hc
  -- `a c² = p^(α + 2γ) (u c'²)`, and `u c'²` is prime to `p`
  have e : (p : ℤ) ^ α * u * ((p : ℤ) ^ γ * c') ^ 2 =
      (p : ℤ) ^ (α + 2 * γ) * (u * c' ^ 2) := by
    ring
  have hu' : ¬(p : ℤ) ∣ u * c' ^ 2 := fun h =>
    (hprime.dvd_mul.mp h).elim hu fun h' => hc' (hprime.dvd_of_dvd_pow h')
  rw [e]
  simp only [hilbertSym, primeVal_natAbs_pow_mul hu', primeVal_natAbs_pow_mul hu,
    pow_mul_ediv_pow]
  by_cases hp : p = 2
  · -- `p = 2`: `u c'² ≡ u (mod 8)`, so `ε` and `ω` keep their parity, and so does `α + 2γ`
    simp only [if_pos hp]
    have hc2 : c' % 2 = 1 := by
      have : ¬(2 : ℤ) ∣ c' := by simpa [hp] using hc'
      omega
    have h8 : u * c' ^ 2 % 8 = u % 8 := by
      rw [Int.mul_emod, sq_emod_eight_of_odd hc2, mul_one, Int.emod_emod_of_dvd _ (dvd_refl 8)]
    have hε : (u * c' ^ 2 - 1) / 2 ≡ (u - 1) / 2 [ZMOD 2] := by
      unfold Int.ModEq
      omega
    have hω : (u * c' ^ 2 * (u * c' ^ 2) - 1) / 8 ≡ (u * u - 1) / 8 [ZMOD 2] :=
      sq_sub_one_ediv_eight_emod_two h8
    have hα : ((α + 2 * γ : ℕ) : ℤ) ≡ (α : ℤ) [ZMOD 2] := by
      unfold Int.ModEq
      omega
    rw [((hε.mul_right _).add (hα.mul_right _)).add (hω.mul_left _)]
  · -- odd `p`: `α` matters only modulo `2`, and the Legendre symbol of `u c'²` is that of `u`
    simp only [if_neg hp]
    rw [legendreEuler_mul_sq hp u hc', Nat.add_mul_mod_self_left]

/-- **Proposition 4 (2) of `proofs/thm-global-count.md`, second argument.**  For nonzero
integers `b`, `c` and every integer `a`: `(a, b c²)_p = (a, b)_p` for the formula
`hilbertSym`. -/
theorem hilbertSym_mul_sq_right (a : ℤ) {b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertSym p a (b * c ^ 2) = hilbertSym p a b := by
  rw [hilbertSym_comm, hilbertSym_mul_sq_left hb hc, hilbertSym_comm]

/-- **Proposition 4 (3) of `proofs/thm-global-count.md`.**  At an odd prime `p` dividing
neither `a` nor `b`, the formula `hilbertSym p a b` is `1`. -/
theorem hilbertSym_eq_one_of_not_dvd (hp : p ≠ 2) {a b : ℤ} (ha : ¬(p : ℤ) ∣ a)
    (hb : ¬(p : ℤ) ∣ b) : hilbertSym p a b = 1 := by
  have h₁ : primeVal p a.natAbs = 0 := by simpa using primeVal_natAbs_pow_mul ha 0
  have h₂ : primeVal p b.natAbs = 0 := by simpa using primeVal_natAbs_pow_mul hb 0
  simp [hilbertSym, hp, h₁, h₂]

/-! ### Two instances of Theorem 2

The integer matrices `τ₁ = !![0, -9; -8, 0]` and `τ₂ = !![0, -1; 0, 1]` have discriminants
`d₁ = 288` and `d₂ = 1` and invariant `x = 16`, so `m = (288 - 256)/4 = 8`.  They are read
in `M₂(ℤ_3)` and in `M₂(ℤ_2)`. -/

/-- The local data of `d₁ = 288` and `d₂ = 1`.  At `3`: `288 = 3² · 32` with
`(32/3) = -1`, a vertex at distance `1`; and `1` is split.  At `2`: `288 = 2² · 72` with
`72 ≡ 8 (mod 16)`, an edge at distance `1`; and `1 ≡ 1 (mod 8)` is split. -/
example : (conductorExp 288 3 = 1 ∧ maximalDisc 288 3 = 32 ∧ localType 288 3 = .vertex ∧
    conductorExp 1 3 = 0 ∧ localType 1 3 = .line) ∧
    (conductorExp 288 2 = 1 ∧ maximalDisc 288 2 = 72 ∧ localType 288 2 = .edge ∧
    conductorExp 1 2 = 0 ∧ localType 1 2 = .line) := by
  decide

/-- **An instance with a conductor, at a prime not dividing `m`** (`p = 3`).  The pair
`(τ₁, τ₂)` has invariants `(288, 1, 16)` and `3 ∤ m = 8`: there is exactly one vertex at
which both matrices are optimally embedded. -/
example :
    {v : LatticeVertex 3 | IsOptimalAt (!![0, -9; -8, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v ∧
      IsOptimalAt (!![0, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v}.ncard = 1 := by
  have h : HasInvariants (!![0, -9; -8, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) !![0, -1; 0, 1]
      288 1 16 :=
    ⟨by norm_num [matrixDisc, trace_fin_two, det_fin_two],
      by norm_num [matrixDisc, trace_fin_two, det_fin_two],
      by norm_num [pairInvariant, trace_fin_two]⟩
  exact h.ncard_setOf_isOptimalAt_eq_one (by decide) (by decide)
    (mem_admissibleX.mpr (by decide)) (by decide)

/-- **An instance with a conductor, at a prime dividing `m`** (`p = 2`).  The same pair
has `v_2(m) = 3`, and the count is `localFactor 2 .edge 1 .line 0 3 = 2`. -/
example :
    {v : LatticeVertex 2 | IsOptimalAt (!![0, -9; -8, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v ∧
      IsOptimalAt (!![0, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v}.ncard = 2 := by
  have h : HasInvariants (!![0, -9; -8, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) !![0, -1; 0, 1]
      288 1 16 :=
    ⟨by norm_num [matrixDisc, trace_fin_two, det_fin_two],
      by norm_num [matrixDisc, trace_fin_two, det_fin_two],
      by norm_num [pairInvariant, trace_fin_two]⟩
  rw [h.ncard_setOf_isOptimalAt_of_mem_admissibleX (by decide) (by decide)
    (mem_admissibleX.mpr (by decide))]
  decide

end QuadraticOrder
