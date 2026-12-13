import QuadraticOrder.Extensions.HilbertSymbol.Zero

/-!
# The Hilbert symbol at an odd prime

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Theorem 1 of `proofs/thm-local-pair.md` for odd `p`: for nonzero integers `a`, `b`, the
symbol `hilbertSym p a b` of `Extensions/GlobalFormula.lean` is `1` if and only if
`z² = a x² + b y²` has a solution `(x, y, z) ≠ (0, 0, 0)` in `ℤ_p` ([Serre, *A Course in
Arithmetic*, Ch. III, Thm. 1]).

**Human-readable companion.** `proofs/thm-local-pair.md`, Sections 3 and 5.

**This file proves** (in the namespace `QuadraticOrder`):

* `toZMod_ne_zero_of_isUnit` — a unit is not zero modulo `p`
* `hasZero_of_isUnit` — (3.1): for units `u`, `v`, the pair `(u, v)` has a zero
* `hasZero_p_mul_iff` — (3.2): `(p u, v)` has a zero if and only if `v` is a square
  modulo `p`
* `hasZero_p_mul_p_mul_iff` — (3.3): `(p u, p v)` has a zero if and only if `-uv` is a
  square modulo `p`
* `hilbertSym_of_ne_two` — the value of `hilbertSym` at an odd prime, with Mathlib's
  Legendre symbol
* `hilbertSym_eq_one_iff_of_ne_two` — Theorem 1 for odd `p`

**Proof strategy.** As in the companion.  For (3.1) the common value of the two
quadratic polynomials over `𝔽_p` is Mathlib's `FiniteField.exists_root_sum_quadratic`,
and the lift is a square by (2.1).  For (3.2) a primitive zero has `p ∤ y`, and the
equation is reduced by `PadicInt.toZMod`.  (3.3) is (1.3), (1.2) and (3.2).  Theorem 1 is
then the four cases of the parities of `α` and `β`; in the last one
`(-1/p) (u/p) (v/p) = (-uv/p)` by `legendreSym.mul` and `legendreSym.at_neg_one`.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N7d) proved.
-/

namespace QuadraticOrder

variable {p : ℕ} [Fact p.Prime]

/-! ### Units at an odd prime: (3.1)–(3.3) -/

/-- A unit of `ℤ_p` is not zero modulo `p`. -/
theorem toZMod_ne_zero_of_isUnit {u : ℤ_[p]} (hu : IsUnit u) : PadicInt.toZMod u ≠ 0 := by
  rwa [Ne, toZMod_eq_zero_iff_dvd, ← isUnit_iff_not_dvd]

/-- **(3.1) of `proofs/thm-local-pair.md`.**  For odd `p` and units `u, v` of `ℤ_p`, the
equation `z² = u x² + v y²` has a nonzero solution: `u x² + v y² = 1` is solvable modulo
`p`, and an element that is `≡ 1` modulo `p` is a square. -/
theorem hasZero_of_isUnit (hp : p ≠ 2) {u v : ℤ_[p]} (hu : IsUnit u) (hv : IsUnit v) :
    HasZero u v := by
  have hu0 := toZMod_ne_zero_of_isUnit hu
  have hv0 := toZMod_ne_zero_of_isUnit hv
  -- the polynomials `ū T²` and `v̄ T² - 1` over `𝔽_p`: `ū x² + v̄ y² - 1 = 0` has a solution
  have hcard : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C (PadicInt.toZMod u) * Polynomial.X ^ 2 +
      Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
    (g := Polynomial.C (PadicInt.toZMod v) * Polynomial.X ^ 2 +
      Polynomial.C 0 * Polynomial.X + Polynomial.C (-1))
    (Polynomial.degree_quadratic hu0) (Polynomial.degree_quadratic hv0) hcard
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, zero_mul, add_zero] at hxy
  -- lift `x`, `y`; then `u x² + v y² ≡ 1 (mod p)` is a square by (2.1)
  have hw : PadicInt.toZMod (u * ((x.val : ℕ) : ℤ_[p]) ^ 2 + v * ((y.val : ℕ) : ℤ_[p]) ^ 2) =
      1 := by
    rw [map_add, map_mul, map_mul, map_pow, map_pow, toZMod_val, toZMod_val]
    linear_combination hxy
  obtain ⟨z, hz⟩ := isSquare_of_isSquare_toZMod hp (by rw [hw]; exact one_ne_zero)
    (by rw [hw]; exact ⟨1, (mul_one 1).symm⟩)
  refine ⟨((x.val : ℕ) : ℤ_[p]), ((y.val : ℕ) : ℤ_[p]), z, Or.inr (Or.inr ?_), by
    rw [hz]; ring⟩
  rintro rfl
  rw [hz, mul_zero, map_zero] at hw
  exact zero_ne_one hw

/-- **(3.2) of `proofs/thm-local-pair.md`.**  For odd `p` and units `u, v` of `ℤ_p`, the
pair `(p u, v)` has a zero if and only if `v` is a square modulo `p`. -/
theorem hasZero_p_mul_iff (hp : p ≠ 2) {u v : ℤ_[p]} (hu : IsUnit u) (hv : IsUnit v) :
    HasZero ((p : ℤ_[p]) * u) v ↔ IsSquare (PadicInt.toZMod v) := by
  have hpp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  constructor
  · intro h
    -- a primitive zero `z² = p u x² + v y²`
    obtain ⟨x, y, z, hprim, h⟩ := h.exists_primitive
    -- `p ∤ y`: otherwise `p ∣ z`, then `p ∣ u x²`, so `p ∣ x`
    have hy : ¬ (p : ℤ_[p]) ∣ y := by
      rintro ⟨y', rfl⟩
      have hz : (p : ℤ_[p]) ∣ z :=
        hpp.dvd_of_dvd_pow (n := 2) ⟨u * x ^ 2 + p * v * y' ^ 2, by rw [h]; ring⟩
      obtain ⟨z', rfl⟩ := hz
      have h' : (p : ℤ_[p]) * z' ^ 2 = u * x ^ 2 + p * v * y' ^ 2 := by
        apply mul_left_cancel₀ hpp.ne_zero
        linear_combination h
      have hx2 : (p : ℤ_[p]) ∣ u * x ^ 2 := ⟨z' ^ 2 - v * y' ^ 2, by linear_combination -h'⟩
      have hx : (p : ℤ_[p]) ∣ x := by
        rcases hpp.dvd_or_dvd hx2 with h | h
        · exact absurd h ((isUnit_iff_not_dvd u).mp hu)
        · exact hpp.dvd_of_dvd_pow h
      exact hprim ⟨hx, dvd_mul_right _ _, dvd_mul_right _ _⟩
    -- modulo `p`: `z̄² = v̄ ȳ²` with `ȳ ≠ 0`
    have hy0 : PadicInt.toZMod y ≠ 0 := by rwa [Ne, toZMod_eq_zero_iff_dvd]
    have hred := congrArg PadicInt.toZMod h
    simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_mul,
      zero_add] at hred
    refine ⟨PadicInt.toZMod z / PadicInt.toZMod y, ?_⟩
    field_simp
    linear_combination -hred
  · -- `v` is a square by (2.1); then (1.4)
    intro h
    exact HasZero.of_isSquare_right _
      (isSquare_of_isSquare_toZMod hp (toZMod_ne_zero_of_isUnit hv) h)

/-- **(3.3) of `proofs/thm-local-pair.md`.**  For odd `p` and units `u, v` of `ℤ_p`, the
pair `(p u, p v)` has a zero if and only if `-uv` is a square modulo `p`: by (1.3) and
(1.2) the pair `(p u, -uv)` has a zero under the same condition. -/
theorem hasZero_p_mul_p_mul_iff (hp : p ≠ 2) {u v : ℤ_[p]} (hu : IsUnit u) (hv : IsUnit v) :
    HasZero ((p : ℤ_[p]) * u) ((p : ℤ_[p]) * v) ↔ IsSquare (PadicInt.toZMod (-(u * v))) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  rw [← hasZero_neg_mul_iff (mul_ne_zero hp0 hu.ne_zero),
    show -((p : ℤ_[p]) * u * (p * v)) = -(u * v) * (p : ℤ_[p]) ^ 2 by ring,
    hasZero_mul_sq_right hp0, hasZero_p_mul_iff hp hu (hu.mul hv).neg]

/-! ### Theorem 1 for odd `p` -/

/-- The value of `hilbertSym` at an odd prime, with the Legendre symbol of Mathlib:
`(a, b)_p = (-1)^(αβ(p-1)/2) (v/p)^α (u/p)^β` for `a = p^α u`, `b = p^β v`. -/
theorem hilbertSym_of_ne_two (hp : p ≠ 2) (a b : ℤ) :
    hilbertSym p a b =
      (if primeVal p a.natAbs % 2 = 1 ∧ primeVal p b.natAbs % 2 = 1 ∧ p % 4 = 3 then -1
        else 1) *
      (if primeVal p a.natAbs % 2 = 1 then
        legendreSym p (b / ((p ^ primeVal p b.natAbs : ℕ) : ℤ)) else 1) *
      (if primeVal p b.natAbs % 2 = 1 then
        legendreSym p (a / ((p ^ primeVal p a.natAbs : ℕ) : ℤ)) else 1) := by
  simp only [hilbertSym, if_neg hp, legendreEuler_eq_legendreSym p hp]

/-- **Theorem 1 of `proofs/thm-local-pair.md` for odd `p`** ([Serre, *A Course in
Arithmetic*, Ch. III, Thm. 1]).  Let `p` be an odd prime and `a`, `b` nonzero integers.
The symbol `hilbertSym p a b` is `1` if and only if the equation `z² = a x² + b y²` has a
solution `(x, y, z) ≠ (0, 0, 0)` in `ℤ_p`. -/
theorem hilbertSym_eq_one_iff_of_ne_two (hp : p ≠ 2) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym p a b = 1 ↔ HasZero (a : ℤ_[p]) (b : ℤ_[p]) := by
  -- `a = p^α u`, `b = p^β v` with `u`, `v` prime to `p`
  have hau := eq_pow_primeVal_mul (p := p) a
  have hbv := eq_pow_primeVal_mul (p := p) b
  have hu := not_dvd_div_pow_primeVal (p := p) ha
  have hv := not_dvd_div_pow_primeVal (p := p) hb
  rw [hilbertSym_of_ne_two hp, hasZero_intCast_iff hau hbv]
  generalize primeVal p a.natAbs = α at *
  generalize primeVal p b.natAbs = β at *
  generalize a / ((p ^ α : ℕ) : ℤ) = u at *
  generalize b / ((p ^ β : ℕ) : ℤ) = v at *
  have hU := isUnit_intCast_of_not_dvd hu
  have hV := isUnit_intCast_of_not_dvd hv
  have hu0 : (u : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv0 : (v : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases Nat.mod_two_eq_zero_or_one α with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one β with hj | hj
  · -- `α`, `β` even: the symbol is `1`, and `(u, v)` has a zero by (3.1)
    simp only [hi, hj, zero_ne_one, false_and, if_false, mul_one, pow_zero, one_mul, true_iff]
    exact hasZero_of_isUnit hp hU hV
  · -- `α` even, `β` odd: the symbol is `(u/p)`; (1.1) and (3.2)
    simp only [hi, hj, zero_ne_one, false_and, if_false, if_true, mul_one, pow_zero, one_mul,
      pow_one]
    rw [hasZero_comm, hasZero_p_mul_iff hp hV hU, legendreSym.eq_one_iff p hu0, map_intCast]
  · -- `α` odd, `β` even: the symbol is `(v/p)`; (3.2)
    simp only [hi, hj, zero_ne_one, and_false, false_and, if_false, if_true, mul_one,
      pow_zero, one_mul, pow_one]
    rw [hasZero_p_mul_iff hp hU hV, legendreSym.eq_one_iff p hv0, map_intCast]
  · -- `α`, `β` odd: the symbol is `(-1/p) (v/p) (u/p) = (-uv/p)`; (3.3)
    simp only [hi, hj, true_and, if_true, pow_one]
    have hχ : (if p % 4 = 3 then (-1 : ℤ) else 1) = legendreSym p (-1) := by
      rw [legendreSym.at_neg_one hp]
      have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
      · rw [if_neg (by omega), ZMod.χ₄_nat_one_mod_four h]
      · rw [if_pos h, ZMod.χ₄_nat_three_mod_four h]
    have huv0 : ((-(u * v) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      exact neg_ne_zero.mpr (mul_ne_zero hu0 hv0)
    rw [hχ, ← legendreSym.mul, ← legendreSym.mul, show -1 * v * u = -(u * v) by ring,
      hasZero_p_mul_p_mul_iff hp hU hV, legendreSym.eq_one_iff p huv0, ← Int.cast_mul,
      ← Int.cast_neg, map_intCast]

end QuadraticOrder
