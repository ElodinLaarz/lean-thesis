import Mathlib.Data.Nat.Notation

/-!
# The factor at `ℓ` for every pair of conductors (Question 3.0.1, Theorem F)

**Thesis.** Question 3.0.1 (§3.0) and §3.4. This file belongs to the research layer
(WP-L); nothing in the frozen Chapter 3 statements depends on it.

**Human-readable companion.** `proofs/q-3-0-1.md`, Theorem F, Lemma G and Part 7.

For two discriminants `d₁ ≠ d₂` and a prime `ℓ` that splits in neither field, let
`sᵢ = v_ℓ(cond dᵢ)` and let `ramᵢ` say whether `ℓ` ramifies in `ℚ(√dᵢ)`. Theorem F states
that the summand of `v_ℓ(J(d₁,d₂)^(8/(W₁W₂)))` belonging to an invariant `x̃` is

`ellFactor ℓ ram₁ s₁ ram₂ s₂ μ * ∏_{p ≠ ℓ} localFactor p …`,  `μ = v_ℓ(m̃)`,

with no hypothesis on `ℓ` or on the conductors. The number `ellFactor` is the
intersection number, in the deformation space of a supersingular elliptic curve, of the
divisors of quasi-canonical liftings of levels `s₁` and `s₂` for the two fields. By the
Gross–Keating formula and Lemma G it is the second difference `ellFactorGK` of the
lengths `grossKeatingLength`.

**This file defines:**

* `quasiCanonicalDeg` — the degree over `W` of the divisor of quasi-canonical liftings of
  level `s`;
* `grossKeatingLength` — `α_ℓ(0, a₂, a₃)` of Gross and Keating;
* `ellFactorGK` — the factor as a second difference of Gross–Keating lengths (its
  definition in Part 7, Step 1);
* `ellFactor` — the factor in closed form (the statement of Theorem F).

**What is checked here.** `ellFactor = ellFactorGK` on a grid of inputs of the kind that
occurs (`decide`), and a few values against the companion document. Theorem F itself is
not formalized: it needs the deformation theory of formal groups, which is far from the
Mathlib pin. The identification with singular moduli is tested numerically by
`scripts/audit_singular_moduli.py`, Part U.

**Conventions.** Everything is in `ℕ`. `grossKeatingLength` contains the half-integer
`(a₃ - a₂ + 1) / 2`, which is an integer whenever the invariants `(0, a₂, a₃)` come from a
lattice in the quaternion division algebra (`a₂`, `a₃` are then not both even); the
truncating division is exact on those inputs, and `ellFactor` uses `(μ + 1) / 2` only for
two inert fields, where `μ` is odd. The subtraction in `ellFactorGK` is exact because the
second difference is non-negative.

**Status.** Research layer (WP-L): closed-form definitions and `decide` checks only;
Theorem F and Lemma G themselves are not formalized.
-/

namespace QuadraticOrder

/-- Degree over `W` of the divisor of quasi-canonical liftings of level `s`: `1` or
`ℓ^s + ℓ^(s-1)` for an unramified (inert) field, `2 ℓ^s` for a ramified one.
(`proofs/q-3-0-1.md`, Part 7, (QC).) -/
def quasiCanonicalDeg (ℓ : ℕ) (ram : Bool) (s : ℕ) : ℕ :=
  if ram then 2 * ℓ ^ s else if s = 0 then 1 else ℓ ^ s + ℓ ^ (s - 1)

/-- `α_ℓ(0, a₂, a₃)`: the Gross–Keating length for a lattice with invariants
`(0, a₂, a₃)`. For `a₂ = 2k` it is `∑_{i<k} (a₂+a₃-4i) ℓ^i + (a₃-a₂+1)/2 · ℓ^k`, for
`a₂ = 2k+1` it is `∑_{i≤k} (a₂+a₃-4i) ℓ^i`. (`proofs/q-3-0-1.md`, Part 7, (GK).) -/
def grossKeatingLength (ℓ a₂ a₃ : ℕ) : ℕ :=
  if a₂ % 2 = 0 then
    ((List.range (a₂ / 2)).map fun i => (a₂ + a₃ - 4 * i) * ℓ ^ i).sum
      + (a₃ - a₂ + 1) / 2 * ℓ ^ (a₂ / 2)
  else
    ((List.range (a₂ / 2 + 1)).map fun i => (a₂ + a₃ - 4 * i) * ℓ ^ i).sum

/-- The Gross–Keating length of `ℤ_ℓ + ℓ^c₁ 𝒪₁ + ℓ^c₂ 𝒪₂`, whose invariants are
`(0, a₂, a₃)` with `a₂ = min (2c₁ + δ₁) (2c₂ + δ₂)` and `a₂ + a₃ = μ + 2c₁ + 2c₂`
(Lemma G). -/
def orderPairLength (ℓ : ℕ) (ram₁ : Bool) (c₁ : ℕ) (ram₂ : Bool) (c₂ : ℕ) (μ : ℕ) : ℕ :=
  let a₂ := min (2 * c₁ + ram₁.toNat) (2 * c₂ + ram₂.toNat)
  grossKeatingLength ℓ a₂ (μ + 2 * c₁ + 2 * c₂ - a₂)

/-- The factor at `ℓ` as it is defined: the intersection number of the quasi-canonical
divisors of levels `s₁`, `s₂`, i.e. the second difference in the two levels of
`orderPairLength` (terms with a negative level are `0`). -/
def ellFactorGK (ℓ : ℕ) (ram₁ : Bool) (s₁ : ℕ) (ram₂ : Bool) (s₂ : ℕ) (μ : ℕ) : ℕ :=
  let T := fun c₁ c₂ => orderPairLength ℓ ram₁ c₁ ram₂ c₂ μ
  match s₁, s₂ with
  | 0, 0 => T 0 0
  | s₁ + 1, 0 => T (s₁ + 1) 0 - T s₁ 0
  | 0, s₂ + 1 => T 0 (s₂ + 1) - T 0 s₂
  | s₁ + 1, s₂ + 1 => T (s₁ + 1) (s₂ + 1) + T s₁ s₂ - T s₁ (s₂ + 1) - T (s₁ + 1) s₂

/-- The factor at `ℓ` in closed form (Theorem F). With `Nᵢ = 2sᵢ + δᵢ`: if `N₁ ≠ N₂`, the
degree of the quasi-canonical divisor with the smaller `N`; if `N₁ = N₂` and both fields
are ramified, `μ ℓ^s`; if `N₁ = N₂` and both are inert,
`(μ+1)/2 · (ℓ^s + ℓ^(s-1)) + ℓ^(s-1)` for `s ≥ 1` and `(μ+1)/2` for `s = 0`. -/
def ellFactor (ℓ : ℕ) (ram₁ : Bool) (s₁ : ℕ) (ram₂ : Bool) (s₂ : ℕ) (μ : ℕ) : ℕ :=
  let n₁ := 2 * s₁ + ram₁.toNat
  let n₂ := 2 * s₂ + ram₂.toNat
  if n₁ < n₂ then quasiCanonicalDeg ℓ ram₁ s₁
  else if n₂ < n₁ then quasiCanonicalDeg ℓ ram₂ s₂
  else if ram₁ then μ * ℓ ^ s₁
  else if s₁ = 0 then (μ + 1) / 2
  else (μ + 1) / 2 * (ℓ ^ s₁ + ℓ ^ (s₁ - 1)) + ℓ ^ (s₁ - 1)

/-! ### Values against the companion document -/

-- Maximal orders (Theorem A): `(μ+1)/2` for two inert fields, `μ` for two ramified ones.
example : ellFactor 5 false 0 false 0 3 = 2 := by decide
example : ellFactor 5 true 0 true 0 3 = 3 := by decide
-- `ℓ` divides one conductor only: the ramification index `e` of Theorem A.
example : ellFactor 3 false 0 false 2 1 = 1 := by decide
example : ellFactor 3 true 0 false 2 1 = 2 := by decide
-- `ℓ` divides both conductors (the new case).
example : ellFactor 3 false 1 false 1 1 = 5 := by decide
example : ellFactor 3 false 1 false 1 3 = 9 := by decide
example : ellFactor 3 true 1 true 1 2 = 6 := by decide
example : ellFactor 2 true 1 true 1 2 = 4 := by decide
example : ellFactor 3 false 1 true 1 1 = 4 := by decide
example : ellFactor 3 false 1 false 2 1 = 4 := by decide
example : ellFactor 3 true 1 false 2 1 = 6 := by decide
example : ellFactor 2 false 2 false 2 1 = 8 := by decide

/-! ### Closed form = second difference of Gross–Keating lengths

The inputs that occur (Part 7, Step 2): two inert fields with `μ` odd; one inert and one
ramified with `μ = 1`; two ramified fields with `μ ≥ 2`. -/

-- two inert fields, `μ = 2j + 1`
example : ∀ ℓ ∈ [2, 3, 5], ∀ s₁ < 4, ∀ s₂ < 4, ∀ j < 4,
    ellFactor ℓ false s₁ false s₂ (2 * j + 1) = ellFactorGK ℓ false s₁ false s₂ (2 * j + 1) := by
  decide

-- one inert, one ramified field, `μ = 1`
example : ∀ ℓ ∈ [2, 3, 5], ∀ s₁ < 4, ∀ s₂ < 4,
    ellFactor ℓ false s₁ true s₂ 1 = ellFactorGK ℓ false s₁ true s₂ 1 ∧
    ellFactor ℓ true s₁ false s₂ 1 = ellFactorGK ℓ true s₁ false s₂ 1 := by
  decide

-- two ramified fields, `μ = j + 2`
example : ∀ ℓ ∈ [2, 3, 5], ∀ s₁ < 4, ∀ s₂ < 4, ∀ j < 5,
    ellFactor ℓ true s₁ true s₂ (j + 2) = ellFactorGK ℓ true s₁ true s₂ (j + 2) := by
  decide

end QuadraticOrder
