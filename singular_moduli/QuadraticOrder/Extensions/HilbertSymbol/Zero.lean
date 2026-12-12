import QuadraticOrder.Extensions.LatticeTree.Invariants
import QuadraticOrder.Extensions.GlobalFormula

/-!
# Zeros of `z² = a x² + b y²` in `ℤ_p`: formal properties, squares, the decomposition

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Sections 1 and 2 of `proofs/thm-local-pair.md`, and the first step of Section 5: the
tools for the classical description of the Hilbert symbol ([Serre, *A Course in
Arithmetic*, Ch. III, Thm. 1]).

**Human-readable companion.** `proofs/thm-local-pair.md`, Sections 1, 2 and 5.

**This file defines** (in the namespace `QuadraticOrder`):

* `HasZero a b` — for `a, b ∈ ℤ_p`: the equation `z² = a x² + b y²` has a solution
  `(x, y, z) ≠ (0, 0, 0)` in `ℤ_p`

**and proves:**

* `hasZero_comm`, `hasZero_mul_sq_left`, `hasZero_mul_sq_right`, `HasZero.neg_mul`,
  `hasZero_neg_mul_iff`, `HasZero.of_isSquare_left`, `HasZero.of_isSquare_right` —
  (1.1)–(1.4)
* `HasZero.exists_primitive` — (1.5): a zero can be taken primitive
* `two_ne_zero_zmod`, `isSquare_of_isSquare_toZMod` — (2.1): for odd `p`, a unit that is
  a square modulo `p` is a square
* `isSquare_of_eight_dvd_sub_one` — (2.2): an element of `ℤ_2` that is `≡ 1 (mod 8)` is a
  square
* `primeVal_natAbs_eq_padicValInt`, `eq_pow_primeVal_mul`, `not_dvd_div_pow_primeVal`,
  `isUnit_intCast_of_not_dvd`, `hasZero_intCast_iff` — Section 5, first step: a nonzero
  integer is `a = p^α u` with `u` prime to `p`, where `α` and `u` are the numbers that
  the function `hilbertSym` computes; and `(a, b)` has a zero if and only if
  `(p^(α mod 2) u, p^(β mod 2) v)` has one

**Proof strategy.** As in the companion.  (1.1)–(1.4) are explicit substitutions.  For
(1.5), `Nat.find` gives the least `n` such that `p^(n+1)` does not divide all three
coordinates; the bound comes from the valuation of a nonzero coordinate.  (2.1) and (2.2)
are Mathlib's `hensels_lemma` for the polynomial `T² - u`.  The decomposition uses
`primeVal_eq_padicValNat` and Mathlib's `padicValInt_dvd_iff`.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N7d) proved.
-/

namespace QuadraticOrder

variable {p : ℕ} [Fact p.Prime]

/-! ### Zeros: (1.1)–(1.5) -/

/-- The pair `(a, b)` of elements of `ℤ_p` **has a zero**
(`proofs/thm-local-pair.md`, Section 1): there are `x, y, z ∈ ℤ_p`, not all zero, with
`z² = a x² + b y²`. -/
def HasZero (a b : ℤ_[p]) : Prop :=
  ∃ x y z : ℤ_[p], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2

variable {a b c : ℤ_[p]}

/-- **(1.1).**  `(a, b)` has a zero if and only if `(b, a)` has one: exchange `x` and
`y`. -/
theorem hasZero_comm : HasZero a b ↔ HasZero b a := by
  constructor <;> rintro ⟨x, y, z, hne, h⟩ <;>
    exact ⟨y, x, z, by tauto, by linear_combination h⟩

/-- **(1.2).**  For `c ≠ 0`, `(a c², b)` has a zero if and only if `(a, b)` has one. -/
theorem hasZero_mul_sq_left (hc : c ≠ 0) : HasZero (a * c ^ 2) b ↔ HasZero a b := by
  constructor
  · -- `(x, y, z) ↦ (c x, y, z)`
    rintro ⟨x, y, z, hne, h⟩
    refine ⟨c * x, y, z, ?_, by linear_combination h⟩
    rcases hne with h | h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · -- `(x, y, z) ↦ (x, c y, c z)`
    rintro ⟨x, y, z, hne, h⟩
    refine ⟨x, c * y, c * z, ?_, by linear_combination c ^ 2 * h⟩
    rcases hne with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mul_ne_zero hc h))
    · exact Or.inr (Or.inr (mul_ne_zero hc h))

/-- **(1.2), second argument.**  For `c ≠ 0`, `(a, b c²)` has a zero if and only if
`(a, b)` has one. -/
theorem hasZero_mul_sq_right (hc : c ≠ 0) : HasZero a (b * c ^ 2) ↔ HasZero a b := by
  rw [hasZero_comm, hasZero_mul_sq_left hc, hasZero_comm]

/-- **(1.3), one implication.**  For `a ≠ 0`: from a zero `z² = a x² + b y²` of `(a, b)`
the triple `(z, y, a x)` is a zero of `(a, -ab)`, because `(a x)² = a z² - a b y²`. -/
theorem HasZero.neg_mul (ha : a ≠ 0) (h : HasZero a b) : HasZero a (-(a * b)) := by
  obtain ⟨x, y, z, hne, h⟩ := h
  refine ⟨z, y, a * x, ?_, by linear_combination -a * h⟩
  rcases hne with h | h | h
  · exact Or.inr (Or.inr (mul_ne_zero ha h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

/-- **(1.3).**  For `a ≠ 0`, `(a, -ab)` has a zero if and only if `(a, b)` has one. -/
theorem hasZero_neg_mul_iff (ha : a ≠ 0) : HasZero a (-(a * b)) ↔ HasZero a b := by
  refine ⟨fun h => ?_, HasZero.neg_mul ha⟩
  -- a zero of `(a, -ab)` gives one of `(a, -a(-ab)) = (a, b a²)`, then (1.2)
  have h' := h.neg_mul ha
  rwa [show -(a * -(a * b)) = b * a ^ 2 by ring, hasZero_mul_sq_right ha] at h'

/-- **(1.4).**  If `a` is a square in `ℤ_p`, then `(a, b)` has a zero: for `a = t²` take
`(1, 0, t)`. -/
theorem HasZero.of_isSquare_left (b : ℤ_[p]) (ha : IsSquare a) : HasZero a b := by
  obtain ⟨t, rfl⟩ := ha
  exact ⟨1, 0, t, Or.inl one_ne_zero, by ring⟩

/-- **(1.4), second argument.**  If `b` is a square in `ℤ_p`, then `(a, b)` has a
zero. -/
theorem HasZero.of_isSquare_right (a : ℤ_[p]) (hb : IsSquare b) : HasZero a b :=
  hasZero_comm.mp (HasZero.of_isSquare_left a hb)

/-- **(1.5).**  If `(a, b)` has a zero, it has a primitive one: a zero `(x, y, z)` such
that `p` does not divide all three of `x, y, z`. -/
theorem HasZero.exists_primitive (h : HasZero a b) :
    ∃ x y z : ℤ_[p], ¬ ((p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y ∧ (p : ℤ_[p]) ∣ z) ∧
      z ^ 2 = a * x ^ 2 + b * y ^ 2 := by
  obtain ⟨x, y, z, hne, h⟩ := h
  -- the powers of `p` dividing all three coordinates are bounded
  have hex : ∃ n : ℕ, ¬ ((p : ℤ_[p]) ^ (n + 1) ∣ x ∧ (p : ℤ_[p]) ^ (n + 1) ∣ y ∧
      (p : ℤ_[p]) ^ (n + 1) ∣ z) := by
    have key : ∀ w : ℤ_[p], w ≠ 0 → ¬ (p : ℤ_[p]) ^ (w.valuation + 1) ∣ w := fun w hw hd => by
      have := (pow_dvd_iff_le_valuation hw _).mp hd
      omega
    rcases hne with h | h | h
    · exact ⟨x.valuation, fun hd => key x h hd.1⟩
    · exact ⟨y.valuation, fun hd => key y h hd.2.1⟩
    · exact ⟨z.valuation, fun hd => key z h hd.2.2⟩
  classical
  -- let `n` be the largest exponent with `p^n ∣ x, y, z`
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, ¬ ((p : ℤ_[p]) ^ (n + 1) ∣ x ∧ (p : ℤ_[p]) ^ (n + 1) ∣ y ∧
      (p : ℤ_[p]) ^ (n + 1) ∣ z) ∧ ∀ k < n, (p : ℤ_[p]) ^ (k + 1) ∣ x ∧
        (p : ℤ_[p]) ^ (k + 1) ∣ y ∧ (p : ℤ_[p]) ^ (k + 1) ∣ z :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have hdvd : (p : ℤ_[p]) ^ n ∣ x ∧ (p : ℤ_[p]) ^ n ∣ y ∧ (p : ℤ_[p]) ^ n ∣ z := by
    cases n with
    | zero => simp
    | succ k => exact hmin k (Nat.lt_succ_self k)
  -- divide by `p^n`: the equation is homogeneous
  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := hdvd
  have hp0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ PadicInt.prime_p.ne_zero
  refine ⟨x', y', z', fun hd => hn ?_, ?_⟩
  · obtain ⟨⟨x'', rfl⟩, ⟨y'', rfl⟩, ⟨z'', rfl⟩⟩ := hd
    exact ⟨⟨x'', by ring⟩, ⟨y'', by ring⟩, ⟨z'', by ring⟩⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination h

/-! ### Squares in `ℤ_p`: (2.1), (2.2) -/

/-- `2` is not zero modulo an odd prime. -/
theorem two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

/-- **(2.1) of `proofs/thm-local-pair.md`.**  Let `p` be odd.  An element of `ℤ_p` whose
class modulo `p` is a nonzero square is a square in `ℤ_p` (Hensel's lemma for
`T² - u`). -/
theorem isSquare_of_isSquare_toZMod (hp : p ≠ 2) {u : ℤ_[p]} (h0 : PadicInt.toZMod u ≠ 0)
    (hsq : IsSquare (PadicInt.toZMod u)) : IsSquare u := by
  obtain ⟨s, hs⟩ := hsq
  have hs0 : s ≠ 0 := fun h => h0 (by rw [hs, h, mul_zero])
  -- the polynomial `F = T² - u` at a lift `t₀` of `s`
  set t₀ : ℤ_[p] := ((s.val : ℕ) : ℤ_[p]) with ht₀
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C u
  have h1 : Polynomial.aeval t₀ F = t₀ ^ 2 - u := by simp [F]
  have h2 : Polynomial.aeval t₀ (Polynomial.derivative F) = 2 * t₀ := by
    simp [F, one_add_one_eq_two]
  -- `F'(t₀) = 2 t₀` is a unit, because `p` is odd
  have hder : ‖2 * t₀‖ = 1 := by
    rw [← PadicInt.isUnit_iff, isUnit_iff_not_dvd, ← toZMod_eq_zero_iff_dvd, map_mul,
      toZMod_val, map_ofNat]
    exact mul_ne_zero (two_ne_zero_zmod hp) hs0
  -- `‖F(t₀)‖ < 1 = ‖F'(t₀)‖²`
  have hnorm : ‖Polynomial.aeval t₀ F‖ <
      ‖Polynomial.aeval t₀ (Polynomial.derivative F)‖ ^ 2 := by
    rw [h1, h2, hder, one_pow, PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff_dvd,
      map_sub, map_pow, toZMod_val, hs]
    ring
  obtain ⟨t, ht, -⟩ := hensels_lemma hnorm
  refine ⟨t, ?_⟩
  have : t ^ 2 - u = 0 := by simpa [F] using ht
  linear_combination -this

/-- **(2.2) of `proofs/thm-local-pair.md`.**  An element of `ℤ_2` that is `≡ 1 (mod 8)`
is a square (Hensel's lemma for `T² - u` at `1`: `‖1 - u‖ ≤ 1/8 < 1/4 = ‖2‖²`). -/
theorem isSquare_of_eight_dvd_sub_one {u : ℤ_[2]} (h : (8 : ℤ_[2]) ∣ u - 1) : IsSquare u := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C u
  have h1 : Polynomial.aeval (1 : ℤ_[2]) F = 1 - u := by simp [F]
  have h2 : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative F) = 2 := by
    simp [F, one_add_one_eq_two]
  have hder : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  have hval : ‖1 - u‖ ≤ 2⁻¹ ^ 3 := by
    have hmem : 1 - u ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 3} := by
      rw [Ideal.mem_span_singleton]
      obtain ⟨k, hk⟩ := h
      exact ⟨-k, by push_cast; linear_combination -hk⟩
    have := (PadicInt.norm_le_pow_iff_mem_span_pow (1 - u) 3).mpr hmem
    simpa using this
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[2]) F‖ <
      ‖Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [h1, h2, hder]
    refine lt_of_le_of_lt hval ?_
    norm_num
  obtain ⟨t, ht, -⟩ := hensels_lemma hnorm
  refine ⟨t, ?_⟩
  have : t ^ 2 - u = 0 := by simpa [F] using ht
  linear_combination -this

/-! ### The decomposition `a = p^α u` -/

/-- The exponent that `hilbertSym` computes for an integer `a` is its `p`-adic
valuation `padicValInt p a`. -/
theorem primeVal_natAbs_eq_padicValInt (a : ℤ) : primeVal p a.natAbs = padicValInt p a := by
  rw [primeVal_eq_padicValNat]
  rfl

/-- A nonzero integer `a` is `p^α u`, where `α = primeVal p |a|` and `u = a / p^α` are the
numbers that `hilbertSym` computes. -/
theorem eq_pow_primeVal_mul (a : ℤ) :
    a = (p : ℤ) ^ primeVal p a.natAbs * (a / ((p ^ primeVal p a.natAbs : ℕ) : ℤ)) := by
  rw [Nat.cast_pow, primeVal_natAbs_eq_padicValInt, Int.mul_ediv_cancel' (padicValInt_dvd a)]

/-- For `a ≠ 0`, the cofactor `u = a / p^α` of `eq_pow_primeVal_mul` is prime to `p`. -/
theorem not_dvd_div_pow_primeVal {a : ℤ} (ha : a ≠ 0) :
    ¬ (p : ℤ) ∣ a / ((p ^ primeVal p a.natAbs : ℕ) : ℤ) := by
  intro hd
  have h1 : (p : ℤ) ^ (primeVal p a.natAbs + 1) ∣ a := by
    conv_rhs => rw [eq_pow_primeVal_mul (p := p) a]
    rw [pow_succ]
    exact mul_dvd_mul_left _ hd
  rcases (padicValInt_dvd_iff _ a).mp h1 with h | h
  · exact ha h
  · rw [primeVal_natAbs_eq_padicValInt] at h
    omega

/-- An integer prime to `p` is a unit of `ℤ_p`. -/
theorem isUnit_intCast_of_not_dvd {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : IsUnit (u : ℤ_[p]) := by
  rwa [isUnit_iff_not_dvd, natCast_dvd_intCast_iff]

/-- **Section 5 of `proofs/thm-local-pair.md`, the reduction.**  Let `a = p^α u` and
`b = p^β v` be integers.  Then `(a, b)` has a zero in `ℤ_p` if and only if
`(p^(α mod 2) u, p^(β mod 2) v)` has one: by (1.2), since
`p^α = p^(α mod 2) (p^(α / 2))²`. -/
theorem hasZero_intCast_iff {a b u v : ℤ} {α β : ℕ} (ha : a = (p : ℤ) ^ α * u)
    (hb : b = (p : ℤ) ^ β * v) :
    HasZero (a : ℤ_[p]) (b : ℤ_[p]) ↔
      HasZero ((p : ℤ_[p]) ^ (α % 2) * (u : ℤ_[p])) ((p : ℤ_[p]) ^ (β % 2) * (v : ℤ_[p])) := by
  have hp0 : ∀ n : ℕ, (p : ℤ_[p]) ^ n ≠ 0 := fun n => pow_ne_zero _ PadicInt.prime_p.ne_zero
  have key : ∀ (n : ℕ) (w : ℤ), (((p : ℤ) ^ n * w : ℤ) : ℤ_[p]) =
      (p : ℤ_[p]) ^ (n % 2) * w * ((p : ℤ_[p]) ^ (n / 2)) ^ 2 := fun n w => by
    push_cast
    conv_lhs => rw [← Nat.mod_add_div n 2]
    ring
  rw [ha, hb, key, key, hasZero_mul_sq_left (hp0 _), hasZero_mul_sq_right (hp0 _)]

end QuadraticOrder
