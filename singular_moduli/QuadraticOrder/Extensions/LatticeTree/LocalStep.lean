import QuadraticOrder.Extensions.LatticeTree.Height
import Mathlib.Tactic.FieldSimp

/-!
# The height of a matrix along the edges of the lattice tree: the three local properties

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Step 3 of the proof of the dictionary between optimal embeddings and distances: for a
matrix `τ ∈ M₂(ℤ_p)` of discriminant `p^(2w) D`, with `D` fundamental at `p` of type `t`,
the height `h_τ` is at most `w`; below `w` exactly one neighbour is higher, by one, and
the others are lower by one; at `w` exactly `t.deg` neighbours have height `w` and the
others have height `w - 1`.  These are the hypotheses of the potential lemma.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, Step 3: (3.1)–(3.6) and
the proofs of (a), (b), (c).

**This file defines** (in the namespace `QuadraticOrder`):

* `resVal a b c P`, `resDer a b c P` — the value and the derivative at a direction of a
  binary form over `𝔽_p`
* `IsDiscAt p x` — `x` is a discriminant at `p`: no condition for odd `p`, and
  `x ≡ 0, 1 (mod 4)` for `p = 2`

**and proves:**

* `isDiscAt_disc`, `IsDiscAt.pow_mul` — (3.1)
* `IsFundamentalAt.isDiscAt`, `IsFundamentalAt.ne_sq_mul`, `IsFundamentalAt.ne_zero` —
  (3.2)
* `dvd_dirDer_of_dvd_disc`, `not_dvd_dirDer_of_not_dvd_disc` — (3.3)
* `resVal_unique`, `eq_of_dvd_dirVal` — (3.4): a double root is the only root
* `exists_resVal_eq_zero`, `exists_dvd_dirVal` — (3.5): there is a root when `p ∣ Δ`
* `exists_disc_eq_of_sq_dvd`, `sq_dvd_dirVal` — (3.6)
* `ncard_setOf_dvd_dirVal` — the number of roots modulo `p` of a primitive form of
  fundamental discriminant of type `t` is `t.deg`
* `height_le` — (a); `exists_adj_height_eq_add_one` — (b);
  `exists_setOf_adj_height_eq` — (c)

**Proof strategy.** As in the companion.  The statements about roots modulo `p` are
proved in the field `ZMod p`, after reduction (`toZMod_dirVal`, `dvd_dirVal_iff`); for
`p = 2` they are statements about three elements of `ZMod 2` and are decided by
enumeration.  The statements modulo `4`, `8`, `16` for `p = 2` are proved in `ℤ_2` from
the fact that every element is `2 y` or `1 + 2 y`.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N6a) proved.
-/

namespace QuadraticOrder

open Matrix LatticeVertex

/-! ### Forms over `𝔽_p` at a direction -/

section Residue

variable {p : ℕ}

/-- The value at a direction of the binary form `(a, b, c)` over `𝔽_p`:
`a + b ξ + c ξ²` at a point `ξ`, and `c` at `∞`.  The direction is a root of the form
when this vanishes. -/
def resVal (a b c : ZMod p) : Option (ZMod p) → ZMod p
  | some ξ => a + b * ξ + c * ξ ^ 2
  | none => c

/-- The derivative at a direction of the binary form `(a, b, c)` over `𝔽_p`:
`b + 2 c ξ` at a point `ξ`, and `b` at `∞`.  The first argument is not used. -/
def resDer (_a b c : ZMod p) : Option (ZMod p) → ZMod p
  | some ξ => b + 2 * c * ξ
  | none => b

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_eq_zero_or : ∀ ξ : ZMod 2, ξ = 0 ∨ ξ = 1 := by
  decide

/-- **(3.5) for `p = 2`.**  A form over `𝔽_2` whose discriminant vanishes has a root. -/
theorem exists_resVal_eq_zero_two :
    ∀ a b c : ZMod 2, b ^ 2 - 4 * a * c = 0 → ∃ P, resVal a b c P = 0 := by
  decide

/-- **Type `L` for `p = 2`.**  A form `(a, b, c)` over `𝔽_2` with `b ≠ 0` and `a c = 0`
has exactly two roots among the three directions. -/
theorem exists_pair_resVal_two :
    ∀ a b c : ZMod 2, b ≠ 0 → a * c = 0 →
      ∃ P₁ P₂ : Option (ZMod 2), P₁ ≠ P₂ ∧ ∀ P, resVal a b c P = 0 ↔ P = P₁ ∨ P = P₂ := by
  decide

end Residue

variable {p : ℕ} [Fact p.Prime]

/-- For `p ≠ 2`, `2 ≠ 0` in `𝔽_p`. -/
theorem two_ne_zero_of_ne_two (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

section ResidueField

variable {a b c : ZMod p} {P P' : Option (ZMod p)}

/-- **(3.4) of `proofs/thm-tree-dictionary.md`, over `𝔽_p`.**  A double root of a
non-zero form is its only root. -/
theorem resVal_unique (hprim : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) (h1 : resVal a b c P = 0)
    (h2 : resDer a b c P = 0) (h3 : resVal a b c P' = 0) : P' = P := by
  rcases P with _ | ξ <;> rcases P' with _ | ξ'
  · rfl
  · -- `∞` double and `ξ'` a root: `c = 0`, `b = 0`, then `a = f(ξ') = 0`
    simp only [resVal, resDer] at h1 h2 h3
    refine absurd ⟨?_, h2, h1⟩ hprim
    rw [h1, h2] at h3
    simpa using h3
  · -- `ξ` double and `∞` a root: `c = 0`, `b = f'(ξ) = 0`, `a = f(ξ) = 0`
    simp only [resVal, resDer] at h1 h2 h3
    rw [h3] at h1 h2
    have hb : b = 0 := by simpa using h2
    refine absurd ⟨?_, hb, h3⟩ hprim
    rw [hb] at h1
    simpa using h1
  · -- two finite roots, `ξ` double: `0 = f(ξ') - f(ξ) - (ξ' - ξ) f'(ξ) = c (ξ' - ξ)²`
    simp only [resVal, resDer] at h1 h2 h3
    by_contra hne
    have hξ : ξ' - ξ ≠ 0 := sub_ne_zero.mpr fun h => hne (congrArg some h)
    have hc : c = 0 := by
      have h : c * (ξ' - ξ) ^ 2 = 0 := by linear_combination h3 - h1 - (ξ' - ξ) * h2
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hξ)
    rw [hc] at h1 h2
    have hb : b = 0 := by simpa using h2
    refine hprim ⟨?_, hb, hc⟩
    rw [hb] at h1
    simpa using h1

/-- **(3.5) of `proofs/thm-tree-dictionary.md`, over `𝔽_p`.**  A form whose discriminant
vanishes has a root: `∞` if `c = 0`, and otherwise `-b / (2 c)` for odd `p`. -/
theorem exists_resVal_eq_zero (hΔ : b ^ 2 - 4 * a * c = 0) : ∃ P, resVal a b c P = 0 := by
  by_cases hp : p = 2
  · subst hp
    exact exists_resVal_eq_zero_two a b c hΔ
  · by_cases hc : c = 0
    · exact ⟨none, hc⟩
    · have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two hp
      have h2c : 2 * c ≠ 0 := mul_ne_zero h2 hc
      refine ⟨some (-b / (2 * c)), ?_⟩
      -- `4 c f(ξ) = f'(ξ)² - Δ`, and `f'(ξ) = 0`
      have hder : b + 2 * c * (-b / (2 * c)) = 0 := by
        rw [mul_div_cancel₀ _ h2c, add_neg_cancel]
      have h4 : (2 * c) * (2 * (a + b * (-b / (2 * c)) + c * (-b / (2 * c)) ^ 2)) = 0 := by
        linear_combination (b + 2 * c * (-b / (2 * c))) * hder - hΔ
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h2c)).resolve_left h2

/-- **Type `L` of `proofs/thm-tree-dictionary.md`, odd `p`, over `𝔽_p`.**  A form whose
discriminant is a non-zero square has exactly two roots: `(-b ± s) / (2 c)` if `c ≠ 0`,
and `∞`, `-a / b` if `c = 0`. -/
theorem exists_pair_resVal_of_ne_two (hp : p ≠ 2) {s : ZMod p} (hs : s ≠ 0)
    (hΔ : b ^ 2 - 4 * a * c = s ^ 2) :
    ∃ P₁ P₂ : Option (ZMod p), P₁ ≠ P₂ ∧ ∀ P, resVal a b c P = 0 ↔ P = P₁ ∨ P = P₂ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two hp
  by_cases hc : c = 0
  · -- `c = 0`: then `b² = s²`, so `b ≠ 0`; the roots are `∞` and `-a / b`
    subst hc
    have hb : b ≠ 0 := by
      rintro rfl
      exact hs (pow_eq_zero_iff two_ne_zero |>.mp (by rw [← hΔ]; ring))
    refine ⟨none, some (-a / b), by simp, ?_⟩
    rintro (_ | ξ)
    · simp [resVal]
    · simp only [resVal, zero_mul, add_zero, reduceCtorEq, Option.some.injEq, false_or]
      rw [eq_div_iff hb]
      constructor <;> intro h <;> linear_combination h
  · -- `c ≠ 0`: `4 c f(ξ) = (2 c ξ + b - s) (2 c ξ + b + s)`
    have h2c : 2 * c ≠ 0 := mul_ne_zero h2 hc
    refine ⟨some ((-b + s) / (2 * c)), some ((-b - s) / (2 * c)), ?_, ?_⟩
    · intro h
      have h' := Option.some.inj h
      rw [div_left_inj' h2c] at h'
      exact hs ((mul_eq_zero.mp (by linear_combination h' : 2 * s = 0)).resolve_left h2)
    · rintro (_ | ξ)
      · simp [resVal, hc]
      · simp only [resVal, Option.some.injEq]
        rw [eq_div_iff h2c, eq_div_iff h2c]
        have key : (2 * c) * (2 * (a + b * ξ + c * ξ ^ 2)) =
            (ξ * (2 * c) - (-b + s)) * (ξ * (2 * c) - (-b - s)) := by
          linear_combination (-1 : ZMod p) * hΔ
        constructor
        · intro h
          rw [h, mul_zero, mul_zero] at key
          rcases mul_eq_zero.mp key.symm with h' | h'
          · exact Or.inl (sub_eq_zero.mp h')
          · exact Or.inr (sub_eq_zero.mp h')
        · intro h
          have h0 : (2 * c) * (2 * (a + b * ξ + c * ξ ^ 2)) = 0 := by
            rw [key]
            rcases h with h | h
            · rw [h, sub_self, zero_mul]
            · rw [h, sub_self, mul_zero]
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2c)).resolve_left h2

end ResidueField

/-! ### Reduction modulo `p` of a form at a direction -/

variable {A B C : ℤ_[p]} {P P' : Option (ZMod p)}

/-- The reduction modulo `p` of the value of a form at a direction. -/
theorem toZMod_dirVal (A B C : ℤ_[p]) (P : Option (ZMod p)) :
    PadicInt.toZMod (dirVal A B C P) =
      resVal (PadicInt.toZMod A) (PadicInt.toZMod B) (PadicInt.toZMod C) P := by
  rcases P with _ | ξ
  · rfl
  · simp only [dirVal, resVal, map_add, map_mul, map_pow, toZMod_val]

/-- The reduction modulo `p` of the derivative of a form at a direction. -/
theorem toZMod_dirDer (A B C : ℤ_[p]) (P : Option (ZMod p)) :
    PadicInt.toZMod (dirDer A B C P) =
      resDer (PadicInt.toZMod A) (PadicInt.toZMod B) (PadicInt.toZMod C) P := by
  rcases P with _ | ξ
  · rfl
  · simp only [dirDer, resDer, map_add, map_mul, map_ofNat, toZMod_val]

/-- A direction is a root modulo `p` of the form `(A, B, C)` exactly when it is a root of
the reduced form. -/
theorem dvd_dirVal_iff :
    (p : ℤ_[p]) ∣ dirVal A B C P ↔
      resVal (PadicInt.toZMod A) (PadicInt.toZMod B) (PadicInt.toZMod C) P = 0 := by
  rw [← toZMod_eq_zero_iff_dvd, toZMod_dirVal]

/-- `p` divides the derivative at a direction exactly when the derivative of the reduced
form vanishes there. -/
theorem dvd_dirDer_iff :
    (p : ℤ_[p]) ∣ dirDer A B C P ↔
      resDer (PadicInt.toZMod A) (PadicInt.toZMod B) (PadicInt.toZMod C) P = 0 := by
  rw [← toZMod_eq_zero_iff_dvd, toZMod_dirDer]

/-! ### (3.3)–(3.5): roots and double roots -/

/-- **(3.3) of `proofs/thm-tree-dictionary.md`.**  If `p` divides the discriminant, every
root is a double root: `der² = Δ + 4 val thd`. -/
theorem dvd_dirDer_of_dvd_disc (hΔ : (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C)
    (hP : (p : ℤ_[p]) ∣ dirVal A B C P) : (p : ℤ_[p]) ∣ dirDer A B C P := by
  have h : (p : ℤ_[p]) ∣ dirDer A B C P ^ 2 := by
    rw [show dirDer A B C P ^ 2 = B ^ 2 - 4 * A * C + 4 * dirVal A B C P * dirThd A B C P
      by linear_combination dirDer_sq_sub A B C P]
    exact dvd_add hΔ ((hP.mul_left 4).mul_right _)
  exact PadicInt.prime_p.dvd_of_dvd_pow h

/-- **(3.3) of `proofs/thm-tree-dictionary.md`.**  If `p` does not divide the
discriminant, no root is a double root. -/
theorem not_dvd_dirDer_of_not_dvd_disc (hΔ : ¬ (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C)
    (hP : (p : ℤ_[p]) ∣ dirVal A B C P) : ¬ (p : ℤ_[p]) ∣ dirDer A B C P := by
  intro h
  refine hΔ ?_
  rw [← dirDer_sq_sub A B C P]
  exact dvd_sub (dvd_pow h two_ne_zero) ((hP.mul_left 4).mul_right _)

/-- **(3.4) of `proofs/thm-tree-dictionary.md`.**  A double root modulo `p` of a
primitive form is its only root. -/
theorem eq_of_dvd_dirVal (hprim : ¬ ((p : ℤ_[p]) ∣ A ∧ (p : ℤ_[p]) ∣ B ∧ (p : ℤ_[p]) ∣ C))
    (h1 : (p : ℤ_[p]) ∣ dirVal A B C P) (h2 : (p : ℤ_[p]) ∣ dirDer A B C P)
    (h3 : (p : ℤ_[p]) ∣ dirVal A B C P') : P' = P := by
  rw [dvd_dirVal_iff] at h1 h3
  rw [dvd_dirDer_iff] at h2
  refine resVal_unique (fun h => hprim ?_) h1 h2 h3
  simpa only [toZMod_eq_zero_iff_dvd] using h

/-- **(3.5) of `proofs/thm-tree-dictionary.md`.**  If `p` divides the discriminant of a
form, the form has a root modulo `p`. -/
theorem exists_dvd_dirVal (hΔ : (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C) :
    ∃ P : Option (ZMod p), (p : ℤ_[p]) ∣ dirVal A B C P := by
  rw [← toZMod_eq_zero_iff_dvd, map_sub, map_mul, map_mul, map_pow, map_ofNat] at hΔ
  obtain ⟨P, hP⟩ := exists_resVal_eq_zero hΔ
  exact ⟨P, dvd_dirVal_iff.mpr hP⟩

/-! ### Arithmetic in `ℤ_2` -/

/-- For `p = 2`, the element `p` of `ℤ_p` is `2`. -/
theorem natCast_eq_two (hp : p = 2) : (p : ℤ_[p]) = 2 := by
  subst hp
  norm_num

/-- `2` is not a unit of `ℤ_2`. -/
theorem not_two_dvd_one (hp : p = 2) : ¬ (2 : ℤ_[p]) ∣ 1 :=
  (natCast_eq_two hp ▸ PadicInt.prime_p : Prime (2 : ℤ_[p])).not_dvd_one

/-- The shape of the contradictions modulo `4`, `8`, `16` in `ℤ_2`: an equation
`c = c · 2 e` with `c ≠ 0` makes `2` a unit. -/
theorem false_of_mul_two_eq (hp : p = 2) {c e : ℤ_[p]} (hc : c ≠ 0)
    (h : c * 1 = c * (2 * e)) : False :=
  not_two_dvd_one hp ⟨e, mul_left_cancel₀ hc h⟩

/-- For `p ≠ 2`, `p` does not divide `2` in `ℤ_p`. -/
theorem not_dvd_two (hp : p ≠ 2) : ¬ (p : ℤ_[p]) ∣ 2 := by
  rw [← toZMod_eq_zero_iff_dvd, map_ofNat]
  exact two_ne_zero_of_ne_two hp

/-- Every element of `ℤ_2` is even or odd. -/
theorem two_dvd_or_two_dvd_sub_one (hp : p = 2) (x : ℤ_[p]) :
    (2 : ℤ_[p]) ∣ x ∨ (2 : ℤ_[p]) ∣ x - 1 := by
  rw [← natCast_eq_two hp, ← toZMod_eq_zero_iff_dvd, ← toZMod_eq_zero_iff_dvd, map_sub,
    map_one, sub_eq_zero]
  generalize PadicInt.toZMod x = ξ
  subst hp
  exact zmod_two_eq_zero_or ξ

/-- A square in `ℤ_2` is `≡ 0` or `1 (mod 4)`. -/
theorem four_dvd_sq_or (hp : p = 2) (x : ℤ_[p]) :
    (4 : ℤ_[p]) ∣ x ^ 2 ∨ (4 : ℤ_[p]) ∣ x ^ 2 - 1 := by
  rcases two_dvd_or_two_dvd_sub_one hp x with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨y ^ 2, by rw [hy]; ring⟩
  · exact Or.inr ⟨y ^ 2 + y, by linear_combination (x + 1 + 2 * y) * hy⟩

/-- The square of an odd element of `ℤ_2` is `≡ 1 (mod 8)`. -/
theorem eight_dvd_sq_sub_one (hp : p = 2) {x : ℤ_[p]} (hx : ¬ (2 : ℤ_[p]) ∣ x) :
    (8 : ℤ_[p]) ∣ x ^ 2 - 1 := by
  rcases two_dvd_or_two_dvd_sub_one hp x with h | ⟨y, hy⟩
  · exact absurd h hx
  · -- `x = 1 + 2 y`, so `x² - 1 = 4 y (y + 1)`, and `y` or `y + 1` is even
    rcases two_dvd_or_two_dvd_sub_one hp y with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨2 * z ^ 2 + z, by linear_combination (x + 1 + 2 * y) * hy + (4 * y + 8 * z + 4) * hz⟩
    · exact ⟨(1 + 2 * z) * (1 + z),
        by linear_combination (x + 1 + 2 * y) * hy + (4 * y + 8 * z + 8) * hz⟩

/-! ### (3.1), (3.2): discriminants at `p` -/

/-- `x ∈ ℤ_p` is a **discriminant at `p`** (`proofs/thm-tree-dictionary.md`, Step 3): no
condition for odd `p`; `x ≡ 0, 1 (mod 4)` for `p = 2`. -/
def IsDiscAt (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : Prop :=
  p = 2 → (4 : ℤ_[p]) ∣ x ∨ (4 : ℤ_[p]) ∣ x - 1

/-- **(3.1) of `proofs/thm-tree-dictionary.md`.**  The discriminant of a binary form is a
discriminant at `p`. -/
theorem isDiscAt_disc (A B C : ℤ_[p]) : IsDiscAt p (B ^ 2 - 4 * A * C) := by
  intro hp
  rcases four_dvd_sq_or hp B with h | h
  · exact Or.inl (dvd_sub h ⟨A * C, by ring⟩)
  · refine Or.inr ?_
    rw [show B ^ 2 - 4 * A * C - 1 = B ^ 2 - 1 - 4 * (A * C) by ring]
    exact dvd_sub h (dvd_mul_right _ _)

/-- **(3.1) of `proofs/thm-tree-dictionary.md`.**  If `x` is a discriminant at `p`, so
is `p^(2i) x`. -/
theorem IsDiscAt.pow_mul {x : ℤ_[p]} (hx : IsDiscAt p x) (i : ℕ) :
    IsDiscAt p ((p : ℤ_[p]) ^ (2 * i) * x) := by
  intro hp
  rcases i with _ | i
  · simpa using hx hp
  · refine Or.inl ⟨(p : ℤ_[p]) ^ (2 * i) * x, ?_⟩
    rw [natCast_eq_two hp]
    ring

variable {D : ℤ_[p]} {t : LocusType}

/-- **(3.2) of `proofs/thm-tree-dictionary.md`.**  A fundamental discriminant at `p` is a
discriminant at `p`. -/
theorem IsFundamentalAt.isDiscAt (hD : IsFundamentalAt p D t) : IsDiscAt p D := by
  intro hp
  cases t <;> simp only [IsFundamentalAt, if_pos hp] at hD
  · -- `D ≡ 5 (mod 8)`
    obtain ⟨m, hm⟩ := hD
    exact Or.inr ⟨2 * m + 1, by linear_combination hm⟩
  · -- `D ≡ 8, 12 (mod 16)`
    rcases hD with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨4 * m + 2, by linear_combination hm⟩
    · exact Or.inl ⟨4 * m + 3, by linear_combination hm⟩
  · -- `D ≡ 1 (mod 8)`
    obtain ⟨m, hm⟩ := hD
    exact Or.inr ⟨2 * m, by linear_combination hm⟩

/-- **(3.2) of `proofs/thm-tree-dictionary.md`.**  A fundamental discriminant at `p` is
not `p²` times a discriminant at `p`. -/
theorem IsFundamentalAt.ne_sq_mul {x : ℤ_[p]} (hD : IsFundamentalAt p D t)
    (hx : IsDiscAt p x) : D ≠ (p : ℤ_[p]) ^ 2 * x := by
  rintro rfl
  by_cases hp : p = 2
  · have h8 : (8 : ℤ_[p]) ≠ 0 := by norm_num
    have h4 : (4 : ℤ_[p]) ≠ 0 := by norm_num
    rw [natCast_eq_two hp] at hD
    cases t <;> simp only [IsFundamentalAt, if_pos hp] at hD
    · -- type `V`: `4 x ≡ 5 (mod 8)` is odd
      obtain ⟨m, hm⟩ := hD
      exact not_two_dvd_one hp ⟨2 * x - 2 - 4 * m, by linear_combination (-1 : ℤ_[p]) * hm⟩
    · -- type `E`: `4 x ≡ 8, 12 (mod 16)` gives `x ≡ 2, 3 (mod 4)`
      rcases hx hp with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rcases hD with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact false_of_mul_two_eq hp h8 (e := y - m)
          (by linear_combination (-1 : ℤ_[p]) * hm + 4 * hy)
      · exact false_of_mul_two_eq hp h4 (e := 2 * (y - m) - 1)
          (by linear_combination (-1 : ℤ_[p]) * hm + 4 * hy)
      · exact false_of_mul_two_eq hp h4 (e := 2 * (y - m))
          (by linear_combination (-1 : ℤ_[p]) * hm + 4 * hy)
      · exact false_of_mul_two_eq hp h8 (e := y - m)
          (by linear_combination (-1 : ℤ_[p]) * hm + 4 * hy)
    · -- type `L`: `4 x ≡ 1 (mod 8)` is odd
      obtain ⟨m, hm⟩ := hD
      exact not_two_dvd_one hp ⟨2 * x - 4 * m, by linear_combination (-1 : ℤ_[p]) * hm⟩
  · have hpx : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ 2 * x :=
      dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _
    cases t <;> simp only [IsFundamentalAt, if_neg hp] at hD
    · exact hD.1 hpx
    · exact hD.2 (dvd_mul_right _ _)
    · exact hD.1 hpx

/-- A fundamental discriminant at `p` is not zero. -/
theorem IsFundamentalAt.ne_zero (hD : IsFundamentalAt p D t) : D ≠ 0 := by
  have h := hD.ne_sq_mul (x := 0) fun _ => Or.inl (dvd_zero _)
  rwa [mul_zero] at h

/-! ### (3.6): when the value at a double root is divisible by `p²` -/

/-- **(3.6) of `proofs/thm-tree-dictionary.md`, first half.**  If `p²` divides the value
and `p` the derivative at a direction, the discriminant of the form is `p²` times a
discriminant at `p`: with `val = p² c` and `der = p β` it is `p² (β² - 4 c thd)`. -/
theorem exists_disc_eq_of_sq_dvd (h1 : (p : ℤ_[p]) ^ 2 ∣ dirVal A B C P)
    (h2 : (p : ℤ_[p]) ∣ dirDer A B C P) :
    ∃ x : ℤ_[p], IsDiscAt p x ∧ B ^ 2 - 4 * A * C = (p : ℤ_[p]) ^ 2 * x := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨β, hβ⟩ := h2
  refine ⟨β ^ 2 - 4 * c * dirThd A B C P, isDiscAt_disc _ _ _, ?_⟩
  rw [← dirDer_sq_sub A B C P, hc, hβ]
  ring

/-- **(3.6) of `proofs/thm-tree-dictionary.md`, second half.**  If the discriminant of a
primitive form is `p²` times a discriminant at `p`, then `p²` divides the value of the
form at every root modulo `p`. -/
theorem sq_dvd_dirVal (hprim : ¬ ((p : ℤ_[p]) ∣ A ∧ (p : ℤ_[p]) ∣ B ∧ (p : ℤ_[p]) ∣ C))
    {x : ℤ_[p]} (hx : IsDiscAt p x) (hΔ : B ^ 2 - 4 * A * C = (p : ℤ_[p]) ^ 2 * x)
    (hP : (p : ℤ_[p]) ∣ dirVal A B C P) : (p : ℤ_[p]) ^ 2 ∣ dirVal A B C P := by
  have hpΔ : (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C :=
    hΔ ▸ dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _
  -- the root is double, so `thd` is a unit
  have hder := dvd_dirDer_of_dvd_disc hpΔ hP
  have hthd : ¬ (p : ℤ_[p]) ∣ dirThd A B C P := fun h => hprim (dvd_of_dvd_dir hP hder h)
  obtain ⟨β, hβ⟩ := hder
  have hid := dirDer_sq_sub A B C P
  rw [hβ, hΔ] at hid
  by_cases hp : p = 2
  · -- `p = 2`: `val thd = β² - x`, both `β²` and `x` are `≡ 0, 1 (mod 4)`, `val` is even
    have h2 := natCast_eq_two hp
    rw [h2] at hid hthd hP ⊢
    have hvt : dirVal A B C P * dirThd A B C P = β ^ 2 - x :=
      mul_left_cancel₀ (by norm_num : (4 : ℤ_[p]) ≠ 0)
        (by linear_combination (-1 : ℤ_[p]) * hid)
    obtain ⟨c, hc⟩ := hP
    have h4 : (2 : ℤ_[p]) ^ 2 ∣ dirVal A B C P * dirThd A B C P := by
      rw [show (2 : ℤ_[p]) ^ 2 = 4 by norm_num]
      rcases four_dvd_sq_or hp β with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
        rcases hx hp with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨u - y, by linear_combination hvt + hu - hy⟩
      · exact absurd ⟨2 * (u - y) - c * dirThd A B C P,
          by linear_combination (-1 : ℤ_[p]) * hy + hu + hvt - dirThd A B C P * hc⟩
          (not_two_dvd_one hp)
      · exact absurd ⟨c * dirThd A B C P - 2 * (u - y),
          by linear_combination (-1 : ℤ_[p]) * hu + hy - hvt + dirThd A B C P * hc⟩
          (not_two_dvd_one hp)
      · exact ⟨u - y, by linear_combination hvt + hu - hy⟩
    exact (natCast_eq_two hp ▸ PadicInt.prime_p : Prime (2 : ℤ_[p])).pow_dvd_of_dvd_mul_right
      2 hthd h4
  · -- odd `p`: `p² ∣ der² - Δ = 4 val thd`, and `4 thd` is a unit
    have h4 : ¬ (p : ℤ_[p]) ∣ 4 * dirThd A B C P := by
      rw [show (4 : ℤ_[p]) = 2 * 2 by norm_num, mul_assoc]
      intro h
      rcases PadicInt.prime_p.dvd_mul.mp h with h | h
      · exact not_dvd_two hp h
      · rcases PadicInt.prime_p.dvd_mul.mp h with h | h
        · exact not_dvd_two hp h
        · exact hthd h
    exact PadicInt.prime_p.pow_dvd_of_dvd_mul_right 2 h4
      ⟨β ^ 2 - x, by linear_combination (-1 : ℤ_[p]) * hid⟩

/-! ### The number of roots at the top -/

/-- **Type `V` of `proofs/thm-tree-dictionary.md`.**  A form whose discriminant is
fundamental of type `V` has no root modulo `p`. -/
theorem not_dvd_dirVal_of_vertex (hD : IsFundamentalAt p (B ^ 2 - 4 * A * C) .vertex)
    (P : Option (ZMod p)) : ¬ (p : ℤ_[p]) ∣ dirVal A B C P := by
  intro hP
  have hid := dirDer_sq_sub A B C P
  by_cases hp : p = 2
  · -- `p = 2`: `der² ≡ Δ (mod 8)` is `0` or `1` modulo `8` or even, and `Δ ≡ 5 (mod 8)`
    simp only [IsFundamentalAt, if_pos hp] at hD
    rw [natCast_eq_two hp] at hP
    obtain ⟨m, hm⟩ := hD
    obtain ⟨c, hc⟩ := hP
    rcases two_dvd_or_two_dvd_sub_one hp (dirDer A B C P) with ⟨d, hd⟩ | hodd
    · exact not_two_dvd_one hp ⟨2 * d ^ 2 - 4 * c * dirThd A B C P - 2 - 4 * m,
        by linear_combination (-1 : ℤ_[p]) * hm - hid + (dirDer A B C P + 2 * d) * hd -
          4 * dirThd A B C P * hc⟩
    · have hder : ¬ (2 : ℤ_[p]) ∣ dirDer A B C P := fun h =>
        not_two_dvd_one hp (by simpa using dvd_sub h hodd)
      obtain ⟨n, hn⟩ := eight_dvd_sq_sub_one hp hder
      exact false_of_mul_two_eq hp (by norm_num : (4 : ℤ_[p]) ≠ 0)
        (e := n - c * dirThd A B C P - m)
        (by linear_combination hn - hm - hid - 4 * dirThd A B C P * hc)
  · -- odd `p`: `Δ ≡ der²` is a square modulo `p`
    simp only [IsFundamentalAt, if_neg hp] at hD
    refine hD.2 ⟨PadicInt.toZMod (dirDer A B C P), ?_⟩
    have h := congrArg PadicInt.toZMod hid
    rw [map_sub, map_mul, map_mul, map_pow, (toZMod_eq_zero_iff_dvd _).mpr hP] at h
    rw [← h]
    ring

/-- **(c) of `proofs/thm-tree-dictionary.md`, the count of the roots.**  A primitive form
whose discriminant is fundamental at `p` of type `t` has exactly `0`, `1`, `2` roots
modulo `p` among the `p + 1` directions, for `t` a vertex, an edge, a line. -/
theorem ncard_setOf_dvd_dirVal
    (hprim : ¬ ((p : ℤ_[p]) ∣ A ∧ (p : ℤ_[p]) ∣ B ∧ (p : ℤ_[p]) ∣ C))
    (hD : IsFundamentalAt p (B ^ 2 - 4 * A * C) t) :
    {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P}.ncard = t.deg := by
  cases t
  · -- type `V`: no root
    have h : {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P} = ∅ :=
      Set.eq_empty_of_forall_notMem fun P => not_dvd_dirVal_of_vertex hD P
    rw [h, Set.ncard_empty, LocusType.deg]
  · -- type `E`: `p ∣ Δ`, so there is a root, it is double, and it is the only one
    have hpΔ : (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C := by
      by_cases hp : p = 2
      · simp only [IsFundamentalAt, if_pos hp] at hD
        rw [natCast_eq_two hp]
        rcases hD with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨8 * m + 4, by linear_combination hm⟩
        · exact ⟨8 * m + 6, by linear_combination hm⟩
      · simp only [IsFundamentalAt, if_neg hp] at hD
        exact hD.1
    obtain ⟨P₀, hP₀⟩ := exists_dvd_dirVal hpΔ
    have h : {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P} = {P₀} := by
      ext P
      exact ⟨fun hP => eq_of_dvd_dirVal hprim hP₀ (dvd_dirDer_of_dvd_disc hpΔ hP₀) hP,
        fun hP => hP ▸ hP₀⟩
    rw [h, Set.ncard_singleton, LocusType.deg]
  · -- type `L`: exactly two roots
    have hpair : ∃ P₁ P₂ : Option (ZMod p), P₁ ≠ P₂ ∧
        ∀ P, (p : ℤ_[p]) ∣ dirVal A B C P ↔ P = P₁ ∨ P = P₂ := by
      simp only [dvd_dirVal_iff]
      by_cases hp : p = 2
      · -- `p = 2`: `Δ ≡ 1 (mod 8)`, so `B` is odd and `A C` is even
        simp only [IsFundamentalAt, if_pos hp] at hD
        obtain ⟨m, hm⟩ := hD
        have hB : ¬ (2 : ℤ_[p]) ∣ B := by
          rintro ⟨d, hd⟩
          exact not_two_dvd_one hp ⟨2 * d ^ 2 - 2 * A * C - 4 * m,
            by linear_combination (-1 : ℤ_[p]) * hm + (B + 2 * d) * hd⟩
        obtain ⟨n, hn⟩ := eight_dvd_sq_sub_one hp hB
        have hAC : (2 : ℤ_[p]) ∣ A * C :=
          ⟨n - m, mul_left_cancel₀ (by norm_num : (4 : ℤ_[p]) ≠ 0)
            (by linear_combination hn - hm)⟩
        rw [← natCast_eq_two hp, ← toZMod_eq_zero_iff_dvd] at hB hAC
        rw [map_mul] at hAC
        generalize PadicInt.toZMod A = a at hAC ⊢
        generalize PadicInt.toZMod B = b at hB ⊢
        generalize PadicInt.toZMod C = c at hAC ⊢
        subst hp
        exact exists_pair_resVal_two a b c hB hAC
      · -- odd `p`: `Δ` is a non-zero square modulo `p`
        simp only [IsFundamentalAt, if_neg hp] at hD
        obtain ⟨hD0, s, hs⟩ := hD
        rw [← toZMod_eq_zero_iff_dvd] at hD0
        refine exists_pair_resVal_of_ne_two hp (s := s) ?_ ?_
        · rintro rfl
          exact hD0 (by rw [hs, mul_zero])
        · rw [← pow_two] at hs
          rw [← hs, map_sub, map_mul, map_mul, map_pow, map_ofNat]
    obtain ⟨P₁, P₂, hne, hiff⟩ := hpair
    have h : {P : Option (ZMod p) | (p : ℤ_[p]) ∣ dirVal A B C P} = {P₁, P₂} := by
      ext P
      exact hiff P
    rw [h, Set.ncard_pair hne, LocusType.deg]

/-! ### The three local properties -/

variable {τ : Matrix (Fin 2) (Fin 2) ℤ_[p]} {w : ℕ}

/-- A matrix of discriminant `p^(2w) D`, with `D` fundamental at `p`, is not scalar. -/
theorem exists_not_isScalarMod_of_isFundamentalAt
    (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D) (hD : IsFundamentalAt p D t) :
    ∃ k, ¬ IsScalarMod τ k :=
  exists_not_isScalarMod_of_matrixDisc_ne_zero
    (hd ▸ mul_ne_zero (pow_ne_zero _ natCast_prime_ne_zero) hD.ne_zero)

/-- **(a) of `proofs/thm-tree-dictionary.md`, Step 3: the bound.**  For a matrix `τ` of
discriminant `p^(2w) D`, with `D` fundamental at `p`, the height is at most `w` at every
vertex. -/
theorem height_le (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) (v : LatticeVertex p) : height τ v ≤ (w : ℤ) := by
  obtain ⟨k, A, B, C, h⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd hD) v
  rw [h.height_eq]
  by_contra hlt
  -- otherwise `D = p² · p^(2i) Δ`, and `p^(2i) Δ` is a discriminant at `p`
  obtain ⟨i, hi⟩ : ∃ i : ℕ, k = v.level + w + i + 1 := ⟨k - v.level - w - 1, by omega⟩
  have key := h.disc_localMatrix
  rw [hd] at key
  refine hD.ne_sq_mul ((isDiscAt_disc A B C).pow_mul i) ?_
  refine mul_left_cancel₀ (pow_ne_zero (2 * v.level + 2 * w) natCast_prime_ne_zero) ?_
  rw [pow_add, mul_assoc, key, hi]
  ring

/-- **(b) of `proofs/thm-tree-dictionary.md`, Step 3: the ascent.**  Let `τ` have
discriminant `p^(2w) D`, with `D` fundamental at `p`.  A vertex of height less than `w`
has exactly one neighbour that is higher, by one; all its other neighbours are lower by
one. -/
theorem exists_adj_height_eq_add_one (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) (v : LatticeVertex p) (hv : height τ v < w) :
    ∃ u, (latticeTree p).Adj v u ∧ height τ u = height τ v + 1 ∧
      ∀ u', (latticeTree p).Adj v u' → u' ≠ u → height τ u' = height τ v - 1 := by
  obtain ⟨k, A, B, C, h⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd hD) v
  -- `Δ = p² · p^(2i) D`, and `p^(2i) D` is a discriminant at `p`
  rw [h.height_eq] at hv
  obtain ⟨i, hi⟩ : ∃ i : ℕ, v.level + w = k + i + 1 := ⟨v.level + w - k - 1, by omega⟩
  have key := h.disc_localMatrix
  rw [hd] at key
  have hΔ : B ^ 2 - 4 * A * C = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (2 * i) * D) := by
    refine mul_left_cancel₀ (pow_ne_zero (2 * k) natCast_prime_ne_zero) ?_
    rw [← key, ← mul_assoc, ← pow_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show 2 * v.level + 2 * w = 2 * k + 2 + 2 * i by omega]
  have hx : IsDiscAt p ((p : ℤ_[p]) ^ (2 * i) * D) := hD.isDiscAt.pow_mul i
  have hpΔ : (p : ℤ_[p]) ∣ B ^ 2 - 4 * A * C :=
    hΔ ▸ dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _
  -- the root `P₀`: it is double, `p² ∣ val`, and it is the only root
  obtain ⟨P₀, hP₀⟩ := exists_dvd_dirVal hpΔ
  have hder := dvd_dirDer_of_dvd_disc hpΔ hP₀
  refine ⟨v.nbr P₀, v.adj_nbr P₀,
    height_nbr_of_sq_dvd h (sq_dvd_dirVal h.primitive hx hΔ hP₀) hder, ?_⟩
  intro u' hu' hne
  obtain ⟨P, rfl⟩ := (v.adj_iff_exists_nbr u').mp hu'
  refine height_nbr_of_not_dvd h fun hP => hne ?_
  rw [eq_of_dvd_dirVal h.primitive hP₀ hder hP]

/-- **(c) of `proofs/thm-tree-dictionary.md`, Step 3: the top.**  Let `τ` have
discriminant `p^(2w) D`, with `D` fundamental at `p` of type `t`.  A vertex of height `w`
has exactly `t.deg` neighbours of height `w` (none, one, two for a vertex, an edge, a
line); all its other neighbours have height `w - 1`. -/
theorem exists_setOf_adj_height_eq (hd : matrixDisc τ = (p : ℤ_[p]) ^ (2 * w) * D)
    (hD : IsFundamentalAt p D t) (v : LatticeVertex p) (hv : height τ v = w) :
    ∃ S : Set (LatticeVertex p), S.Finite ∧ S.ncard = t.deg ∧
      (∀ u ∈ S, (latticeTree p).Adj v u ∧ height τ u = w) ∧
      ∀ u', (latticeTree p).Adj v u' → u' ∉ S → height τ u' = (w : ℤ) - 1 := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, A, B, C, h⟩ :=
    exists_hasForm_localMatrix (exists_not_isScalarMod_of_isFundamentalAt hd hD) v
  -- `Δ = D`
  have hk : k = v.level + w := by
    have := h.height_eq
    omega
  have key := h.disc_localMatrix
  rw [hd] at key
  have hΔ : B ^ 2 - 4 * A * C = D := by
    refine mul_left_cancel₀ (pow_ne_zero (2 * k) natCast_prime_ne_zero) ?_
    rw [← key, ← mul_assoc, ← pow_add, hk, mul_add]
  rw [← hΔ] at hD
  -- `S` is the set of the neighbours in the directions of the roots
  refine ⟨v.nbr '' {P | (p : ℤ_[p]) ∣ dirVal A B C P}, (Set.toFinite _).image _, ?_, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ v.nbr_injective, ncard_setOf_dvd_dirVal h.primitive hD]
  · -- at a root the value is not divisible by `p²` with `p ∣ der`, by (3.6) and (3.2)
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨v.adj_nbr P, ?_⟩
    rw [← hv]
    refine height_nbr_of_dvd h hP fun hP' => ?_
    obtain ⟨x, hx, hx'⟩ := exists_disc_eq_of_sq_dvd hP'.1 hP'.2
    exact hD.ne_sq_mul hx hx'
  · intro u' hu' hS
    obtain ⟨P, rfl⟩ := (v.adj_iff_exists_nbr u').mp hu'
    rw [← hv]
    exact height_nbr_of_not_dvd h fun hP => hS ⟨P, hP, rfl⟩

end QuadraticOrder
