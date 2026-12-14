import QuadraticOrder.Extensions.SupersingularIndex

/-!
# The valuation of `m̃` at a supersingular index

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
In the sum of Theorem F of `proofs/q-3-0-1.md`, the factor `I_ℓ` of an index `x̃` is
evaluated at `μ = v_ℓ(m̃)`, where `d̃_i = maximalDisc d_i ℓ` and `m̃ = (d̃₁ d̃₂ - x̃²)/4`.
This file proves which values `μ` takes when `(d̃₁, -m̃)_ℓ = -1`, as is the case at a
supersingular index (`IsSupersingularIndex` of `Extensions/TheoremF.lean`): `ℓ ∣ m̃`; `μ` is
odd if `ℓ` is inert in one of the two fields; `μ = 1` if `ℓ` is inert in one field and
ramified in the other; `μ ≥ 2` if `ℓ` is ramified in both.

**Human-readable companion.** `proofs/thm-global-count.md`: Corollary 8.

**This file proves** (in the namespace `QuadraticOrder`):

* `not_four_dvd_of_emod_four` — a congruence modulo `4` for `m = e D - y²`
* `primeVal_odd_of_vertex`, `not_sq_dvd_of_edge_of_vertex`, `sq_dvd_of_edge_of_edge` —
  Corollary 8 for integers `D, D', x, m` with `4 m = D D' - x²`
* `dvd_mInvariant_of_hilbertSym_eq_neg_one`, `primeVal_mInvariant_odd_of_vertex`,
  `primeVal_mInvariant_eq_one`, `two_le_primeVal_mInvariant` — Corollary 8 (1), (2), (3)
* `IsSupersingularIndex.hilbertSym_eq_neg_one`, `IsSupersingularIndex.primeVal_cases` —
  **Corollary 8** at a supersingular index: the three cases for the types and `v_ℓ(m̃)`

**Proof strategy.** As in the companion.  The three assertions are first proved for
integers `D, D', x, m` with `4 m = D D' - x²` and types of `D`, `D'` at `p`, then
specialized to `D = maximalDisc d₁ ℓ`, `D' = maximalDisc d₂ ℓ` and `m = mInvariant D D' x`,
where the types are `localType d_i ℓ` (`isFundamentalAtInt_maximalDisc`).  For (1), write
`-m = p^(2k) v` with `p ∤ v` if `v_p(m)` is even: the symbol `(D, -m)_p` is then
`(D, v)_p` (`hilbertSym_mul_sq_right`), which is `1` for a vertex `D`
(`hilbertSym_eq_one_of_vertex_of_not_dvd`); if the vertex is the second field, Corollary 7
(`hilbertSym_neg_mInvariant_comm`) exchanges the two fields.  (2) and (3) are statements
on divisibility in `ℤ`: for odd `p` they follow from `p ∣ x`, and for `p = 2` from
`x = 2 y` and `m = e D' - y²` (`exists_eq_two_mul_of_four_mul`) by `omega`.  That `ℓ ∣ m̃`
is Proposition 6 (2) (`hilbertSym_eq_one_of_not_dvd_mInvariant`).  The valuation `v_ℓ(m̃)`
is `primeVal ℓ m̃`, the form in which `ellFactor` receives it in `intersectionTerm` and in
`TheoremFInputs`.

**Divergence from thesis.** Not in the thesis.  Corollary 8 (1) is proved when one of the
two types is a vertex, and Corollary 8 (1)–(3) under the hypothesis
`(d̃₁, -m̃)_ℓ = -1` alone, which a supersingular index satisfies.

**Status.** WP-N (N8a) proved.
-/

namespace QuadraticOrder

/-! ### Corollary 8, for integers with `4 m = D D' - x²` -/

/-- Let `m = e D - y²` with `e ≡ 2, 3 (mod 4)` and `D ≡ 1 (mod 4)`.  Then `4 ∤ m`: modulo
`4`, `m ≡ e - y²` and `y² ≡ 0, 1`. -/
theorem not_four_dvd_of_emod_four {e D y m : ℤ} (hm : m = e * D - y ^ 2)
    (he : e % 4 = 2 ∨ e % 4 = 3) (hD : D % 4 = 1) : ¬(4 : ℤ) ∣ m := by
  have hy := sq_emod_eight y
  obtain ⟨i, rfl⟩ : ∃ i, D = 4 * i + 1 := ⟨D / 4, by omega⟩
  have h1 : m = 4 * (e * i) + e - y ^ 2 := by rw [hm]; ring
  omega

variable {p : ℕ} [Fact p.Prime]

/-- **Corollary 8 (1) of `proofs/thm-global-count.md`, for integers.**  Let `D` be of type
vertex at `p` and `m ≠ 0` a natural number with `(D, -m)_p = -1`.  Then `v_p(m)` is odd:
for `m = m' (p^k)²` with `p ∤ m'`, the symbol is `(D, -m')_p = 1`. -/
theorem primeVal_odd_of_vertex {D : ℤ} {m : ℕ} (hF : IsFundamentalAtInt p D .vertex)
    (hm : m ≠ 0) (hs : hilbertSym p D (-(m : ℤ)) = -1) : primeVal p m % 2 = 1 := by
  by_contra hodd
  -- `-m = p^(2k) v` with `p ∤ v`
  have hb0 : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hm)
  have hval : primeVal p (-(m : ℤ)).natAbs = primeVal p m := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hbv := eq_pow_primeVal_mul (p := p) (-(m : ℤ))
  have hv := not_dvd_div_pow_primeVal (p := p) hb0
  obtain ⟨k, hk⟩ : ∃ k, primeVal p m = 2 * k := ⟨primeVal p m / 2, by omega⟩
  rw [hval, hk] at hbv hv
  generalize -(m : ℤ) / ((p ^ (2 * k) : ℕ) : ℤ) = v at hbv hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (dvd_zero _)
  have hp0 : (p : ℤ) ^ k ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  -- Proposition 4 (2): the symbol is `(D, v)_p`
  have hsym : hilbertSym p D (-(m : ℤ)) = hilbertSym p D v := by
    rw [hbv, show (p : ℤ) ^ (2 * k) * v = v * ((p : ℤ) ^ k) ^ 2 by ring]
    exact hilbertSym_mul_sq_right D hv0 hp0
  -- and `(D, v)_p = 1` for the units `D`, `v`
  rw [hsym, hilbertSym_eq_one_of_vertex_of_not_dvd hF hv] at hs
  exact absurd hs (by norm_num)

/-- **Corollary 8 (2) of `proofs/thm-global-count.md`, for integers.**  Let
`4 m = D D' - x²` with `D` of type edge and `D'` of type vertex at `p`.  Then `p² ∤ m`. -/
theorem not_sq_dvd_of_edge_of_vertex {D D' x m : ℤ} (hE : IsFundamentalAtInt p D .edge)
    (hV : IsFundamentalAtInt p D' .vertex) (hm : 4 * m = D * D' - x ^ 2) :
    ¬(p : ℤ) ^ 2 ∣ m := by
  by_cases hp : p = 2
  · -- `p = 2`: `D = 4 e` with `e ≡ 2, 3 (mod 4)`, `D' ≡ 1 (mod 4)`, `m = e D' - y²`
    subst hp
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at hE
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq] at hV
    obtain ⟨e, rfl⟩ : ∃ e, D = 4 * e := ⟨D / 4, by omega⟩
    obtain ⟨y, -, hmy⟩ := exists_eq_two_mul_of_four_mul hm
    have h4 := not_four_dvd_of_emod_four hmy (by omega) (by omega)
    intro hd
    apply h4
    norm_num at hd
    exact hd
  · -- odd `p`: `p ∣ D`, `p² ∤ D`, `p ∤ D'`
    rw [IsFundamentalAtInt, if_neg hp] at hE
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have hD' : ¬(p : ℤ) ∣ D' := hV.not_dvd hp (by decide)
    obtain ⟨⟨a, rfl⟩, hE2⟩ := hE
    rintro ⟨k, rfl⟩
    -- `p` divides `x² = D D' - 4 m`, so `p ∣ x`
    have hx : (p : ℤ) ∣ x :=
      hprime.dvd_of_dvd_pow (n := 2) ⟨a * D' - 4 * p * k, by linear_combination hm⟩
    obtain ⟨z, rfl⟩ := hx
    -- then `p² ∣ D D'`, and `p ∤ D'` gives `p² ∣ D`
    have h1 : (p : ℤ) * z ^ 2 = a * D' - 4 * p * k := by
      apply mul_left_cancel₀ hprime.ne_zero
      linear_combination hm
    have h2 : (p : ℤ) ∣ a * D' := ⟨z ^ 2 + 4 * k, by linear_combination -h1⟩
    rcases hprime.dvd_or_dvd h2 with h | h
    · obtain ⟨a', rfl⟩ := h
      exact hE2 ⟨a', by ring⟩
    · exact hD' h

/-- **Corollary 8 (3) of `proofs/thm-global-count.md`, for integers.**  Let
`4 m = D D' - x²` with `D` and `D'` of type edge at `p`.  If `p ∣ m`, then `p² ∣ m`. -/
theorem sq_dvd_of_edge_of_edge {D D' x m : ℤ} (hE : IsFundamentalAtInt p D .edge)
    (hE' : IsFundamentalAtInt p D' .edge) (hm : 4 * m = D * D' - x ^ 2)
    (hpm : (p : ℤ) ∣ m) : (p : ℤ) ^ 2 ∣ m := by
  by_cases hp : p = 2
  · -- `p = 2`: `D = 4 e`, `D' = 4 e'`, `m = 4 e e' - y²` is even, so `y` is even
    subst hp
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at hE hE'
    obtain ⟨e, rfl⟩ : ∃ e, D = 4 * e := ⟨D / 4, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', D' = 4 * e' := ⟨D' / 4, by omega⟩
    obtain ⟨y, -, hmy⟩ := exists_eq_two_mul_of_four_mul hm
    have hy := sq_emod_eight y
    have h1 : m = 4 * (e * e') - y ^ 2 := by rw [hmy]; ring
    rw [Nat.cast_ofNat] at hpm ⊢
    have h4 : (4 : ℤ) ∣ m := by omega
    norm_num
    exact h4
  · -- odd `p`: `p ∣ D`, `p ∣ D'`, `p ∣ m`
    rw [IsFundamentalAtInt, if_neg hp] at hE hE'
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    obtain ⟨a, rfl⟩ := hE.1
    obtain ⟨a', rfl⟩ := hE'.1
    obtain ⟨k, rfl⟩ := hpm
    -- `p` divides `x² = D D' - 4 m`, so `p ∣ x`
    have hx : (p : ℤ) ∣ x :=
      hprime.dvd_of_dvd_pow (n := 2) ⟨p * a * a' - 4 * k, by linear_combination hm⟩
    obtain ⟨z, rfl⟩ := hx
    -- then `p² ∣ 4 m`, that is, `p ∣ 4 k`
    have h1 : 4 * k = p * (a * a' - z ^ 2) := by
      apply mul_left_cancel₀ hprime.ne_zero
      linear_combination hm
    have h4 : ¬(p : ℤ) ∣ 4 := by
      intro h
      have h' : (p : ℤ) ∣ 2 := hprime.dvd_of_dvd_pow (n := 2) (by norm_num; exact h)
      have h'' : p ∣ 2 := by exact_mod_cast h'
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h'')
    obtain ⟨k', rfl⟩ := (hprime.dvd_or_dvd ⟨_, h1⟩).resolve_left h4
    exact ⟨k', by ring⟩

/-! ### Corollary 8 -/

section Valuation

variable {d₁ d₂ x : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Corollary 8 of `proofs/thm-global-count.md`, first assertion.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1`, then `ℓ ∣ m̃`. -/
theorem dvd_mInvariant_of_hilbertSym_eq_neg_one (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1) :
    ℓ ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := by
  by_contra hℓ
  rw [hilbertSym_eq_one_of_not_dvd_mInvariant hd₁ hd₂ hx hℓ] at hs
  exact absurd hs (by norm_num)

/-- **Corollary 8 (1) of `proofs/thm-global-count.md`.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1` and `ℓ` is inert in one
of the two fields, then `v_ℓ(m̃)` is odd. -/
theorem primeVal_mInvariant_odd_of_vertex (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1)
    (hv : localType d₁ ℓ = .vertex ∨ localType d₂ ℓ = .vertex) :
    primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) % 2 = 1 := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 := mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have hF₁ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  have hF₂ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  rcases hv with hv | hv
  · rw [hv] at hF₁
    exact primeVal_odd_of_vertex hF₁ hm0 hs
  · -- by Corollary 7 the symbol with `d̃₂` is `-1` as well
    rw [hv] at hF₂
    rw [hilbertSym_neg_mInvariant_comm ℓ (maximalDisc_emod_four hd₁)
      (maximalDisc_emod_four hd₂) hx] at hs
    exact primeVal_odd_of_vertex hF₂ hm0 hs

/-- **Corollary 8 (2) of `proofs/thm-global-count.md`.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1` and `ℓ` is inert in one
of the two fields and ramified in the other, then `v_ℓ(m̃) = 1`. -/
theorem primeVal_mInvariant_eq_one (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1)
    (ht : (localType d₁ ℓ = .vertex ∧ localType d₂ ℓ = .edge) ∨
      (localType d₁ ℓ = .edge ∧ localType d₂ ℓ = .vertex)) :
    primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) = 1 := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 := mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have h4 := four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have hF₁ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  have hF₂ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  -- `ℓ ∣ m̃` by Proposition 6 (2)
  have hdvd := dvd_mInvariant_of_hilbertSym_eq_neg_one hd₁ hd₂ hx hs
  -- `ℓ² ∤ m̃`
  have hsq : ¬(ℓ : ℤ) ^ 2 ∣ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ) := by
    rcases ht with ⟨t₁, t₂⟩ | ⟨t₁, t₂⟩
    · rw [t₁] at hF₁
      rw [t₂] at hF₂
      exact not_sq_dvd_of_edge_of_vertex (x := x) hF₂ hF₁ (by linear_combination h4)
    · rw [t₁] at hF₁
      rw [t₂] at hF₂
      exact not_sq_dvd_of_edge_of_vertex hF₁ hF₂ h4
  have hsq' : ¬ℓ ^ 2 ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := fun h =>
    hsq (by exact_mod_cast Int.natCast_dvd_natCast.mpr h)
  rw [padicValNat_dvd_iff_le hm0] at hsq'
  have h1 := one_le_padicValNat_of_dvd hm0 hdvd
  rw [primeVal_eq_padicValNat]
  omega

/-- **Corollary 8 (3) of `proofs/thm-global-count.md`.**  In the situation of
`isSupersingularIndex_iff_hilbertNegOnlyAt`: if `(d̃₁, -m̃)_ℓ = -1` and `ℓ` is ramified in
both fields, then `v_ℓ(m̃) ≥ 2`. -/
theorem two_le_primeVal_mInvariant (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ))
    (hs : hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1)
    (t₁ : localType d₁ ℓ = .edge) (t₂ : localType d₂ ℓ = .edge) :
    2 ≤ primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) := by
  obtain ⟨hD₁, hD₂⟩ := ne_zero_of_mem_admissibleX hx
  have hm0 := mInvariant_ne_zero (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have h4 := four_mul_mInvariant (maximalDisc_emod_four hd₁) (maximalDisc_emod_four hd₂) hx
  have hF₁ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₁) hd₁
  have hF₂ := isFundamentalAtInt_maximalDisc (p := ℓ) (ne_zero_of_maximalDisc_ne_zero hD₂) hd₂
  rw [t₁] at hF₁
  rw [t₂] at hF₂
  -- `ℓ ∣ m̃` by Proposition 6 (2), hence `ℓ² ∣ m̃`
  have hdvd := dvd_mInvariant_of_hilbertSym_eq_neg_one hd₁ hd₂ hx hs
  have hsq := sq_dvd_of_edge_of_edge hF₁ hF₂ h4 (Int.natCast_dvd_natCast.mpr hdvd)
  have hsq' : ℓ ^ 2 ∣ mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x := by
    exact_mod_cast hsq
  rw [primeVal_eq_padicValNat]
  exact (padicValNat_dvd_iff_le hm0).mp hsq'

omit [Fact ℓ.Prime] in
/-- At a supersingular index the symbol `(d̃₁, -m̃)_ℓ` is `-1`. -/
theorem IsSupersingularIndex.hilbertSym_eq_neg_one (h : IsSupersingularIndex d₁ d₂ ℓ x) :
    hilbertSym ℓ (maximalDisc d₁ ℓ)
      (-(mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x : ℤ)) = -1 :=
  h.2.1.1

/-- **Corollary 8 of `proofs/thm-global-count.md`: the valuation of `m̃` at a supersingular
index.**  Let `d₁, d₂ ≡ 0, 1 (mod 4)`, and let `x̃` be a supersingular index for
`(d₁, d₂, ℓ)`, with `μ = v_ℓ(m̃)`.  Then one of three cases holds: `ℓ` is inert in both
fields and `μ` is odd; `ℓ` is inert in one field and ramified in the other, and `μ = 1`;
`ℓ` is ramified in both fields and `μ ≥ 2`.  These are the arguments at which the factor
`ellFactor` is evaluated in `intersectionTerm` and in (F4). -/
theorem IsSupersingularIndex.primeVal_cases (h : IsSupersingularIndex d₁ d₂ ℓ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ)) :
    (localType d₁ ℓ = .vertex ∧ localType d₂ ℓ = .vertex ∧
        primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) % 2 = 1) ∨
      (((localType d₁ ℓ = .vertex ∧ localType d₂ ℓ = .edge) ∨
          (localType d₁ ℓ = .edge ∧ localType d₂ ℓ = .vertex)) ∧
        primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x) = 1) ∨
      (localType d₁ ℓ = .edge ∧ localType d₂ ℓ = .edge ∧
        2 ≤ primeVal ℓ (mInvariant (maximalDisc d₁ ℓ) (maximalDisc d₂ ℓ) x)) := by
  have hs := h.hilbertSym_eq_neg_one
  obtain ⟨-, -, hl₁, hl₂⟩ := h
  -- neither type is a line, so each is a vertex or an edge
  have key : ∀ t : LocusType, t ≠ .line → t = .vertex ∨ t = .edge := fun t ht => by
    cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl ht
  rcases key _ hl₁ with t₁ | t₁ <;> rcases key _ hl₂ with t₂ | t₂
  · exact Or.inl ⟨t₁, t₂, primeVal_mInvariant_odd_of_vertex hd₁ hd₂ hx hs (Or.inl t₁)⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨t₁, t₂⟩,
      primeVal_mInvariant_eq_one hd₁ hd₂ hx hs (Or.inl ⟨t₁, t₂⟩)⟩)
  · exact Or.inr (Or.inl ⟨Or.inr ⟨t₁, t₂⟩,
      primeVal_mInvariant_eq_one hd₁ hd₂ hx hs (Or.inr ⟨t₁, t₂⟩)⟩)
  · exact Or.inr (Or.inr ⟨t₁, t₂, two_le_primeVal_mInvariant hd₁ hd₂ hx hs t₁ t₂⟩)

end Valuation

end QuadraticOrder
