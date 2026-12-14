import QuadraticOrder.Extensions.LatticeTree.Dictionary
import QuadraticOrder.RootCounting.Symbol

/-!
# The count of simultaneous optimal embeddings in terms of `(d₁, d₂, x)`

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Corollary 2 of `proofs/q-3-0-1.md` in the rooted lattice tree, with the data of that
document: two discriminants `d₁, d₂`, an integer `x`, and `m = (d₁ d₂ - x²)/4`.  Let
`d_i = p^(2 w_i) D_i` with `D_i` an integer of type `t_i` at `p`, and let
`τ₁, τ₂ ∈ M₂(ℤ_p)` be any two matrices of discriminants `d₁, d₂` with
`2 tr(τ₁ τ₂) - tr τ₁ tr τ₂ = x`.  If `m ≠ 0`, the number of vertices of the lattice tree
at which `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded is
`localFactor p t₁ w₁ t₂ w₂ (v_p(m))`, where `v_p(m)` is the exponent of `p` in the
integer `m`.

**Human-readable companion.** `proofs/thm-tree-dictionary.md`, section *In terms of
`(d₁, d₂, x)`*: the corollary and (8.1)–(8.5).

**This file defines** (in the namespace `QuadraticOrder`):

* `pairInvariant τ₁ τ₂` — the invariant `x = 2 tr(τ₁ τ₂) - tr τ₁ tr τ₂` of two `2 × 2`
  matrices over a commutative ring
* `IsFundamentalAtInt p D t` — the integer `D` is of type `t` at `p`: a condition on the
  Legendre symbol for odd `p`, and on `D` modulo `8` or `16` for `p = 2`; it is decidable
* `HasInvariants τ₁ τ₂ d₁ d₂ x` — the pair `(τ₁, τ₂)` of matrices over `ℤ_p` has
  discriminants `d₁`, `d₂` and invariant `x`

**and proves:**

* `pairInvariant_comm` — `x` is symmetric
* `two_smul_sub_trace_sq`, `two_smul_sub_trace_mul_add` — (8.1): with `e = 2 τ - tr τ`,
  `e² = disc τ` and `e₁ e₂ + e₂ e₁ = 2 x`
* `pairInvariant_eq`, `trace_sq_sub_four_mul_det`, `neg_four_mul_formRes`,
  `four_mul_det_comm`, `four_mul_det_comm_matrixDisc` — (8.2):
  `4 det (τ₁ τ₂ - τ₂ τ₁) = disc τ₁ · disc τ₂ - x²`
* `natCast_dvd_intCast_iff`, `two_pow_dvd_intCast_sub_iff`, `valuation_intCast` — (8.3):
  divisibility by powers of `p` and the valuation of an integer are the same in `ℤ_p`
  and in `ℤ`
* `isFundamentalAt_intCast_iff` — (8.4): an integer is fundamental at `p` of type `t`, as
  an element of `ℤ_p`, exactly when `IsFundamentalAtInt p D t`
* `isFundamentalAtInt_vertex_iff`, `isFundamentalAtInt_line_iff`,
  `IsFundamentalAtInt.kroneckerAtPrime_eq_zero`, `isFundamentalAtInt_edge_iff`,
  `IsFundamentalDiscriminant.exists_isFundamentalAtInt` — (8.5): the type in terms of the
  symbol `kroneckerAtPrime D p`; a fundamental discriminant has a type at every prime
* `det_comm_eq_intCast` — `det (τ₁ τ₂ - τ₂ τ₁) = m` when `4 m = d₁ d₂ - x²`
* `ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant` — the count for integer
  invariants, with the `p`-adic valuation `padicValInt p m` of the integer `m`
* `HasInvariants.symm`, `HasInvariants.ncard_setOf_isOptimalAt` — the same count for a
  pair that has invariants `(d₁, d₂, x)`
* two instances of the count, as `example`s: `p = 3` with a conductor, and `p = 2`

**Proof strategy.** As in the companion.  The identities (8.1) and (8.2) hold over every
commutative ring; (8.2) is deduced from `det_comm_eq_neg_formRes` (the commutator
determinant is minus the resultant of the two forms) and the polynomial identity
`neg_four_mul_formRes`, checked by `ring`.  The statements (8.3) are Mathlib's
`PadicInt.pow_p_dvd_int_iff` and `Padic.valuation_intCast`.  For (8.4) the reduction
`PadicInt.toZMod` of an integer is its class modulo `p`, and the conditions on that class
are those of `legendreSym.eq_one_iff` and `legendreSym.eq_neg_one_iff`.  The count is
`ncard_setOf_isOptimalAt_eq_localFactor` (`LatticeTree/Dictionary.lean`) once the
determinant of the commutator is identified with `m`: the factor `4` of (8.2) is cancelled
in `ℤ_p`, which has characteristic zero — also when `p = 2`.

**Divergence from thesis.** Not in the thesis.  The matrices have entries in `ℤ_p`, as in
`LatticeTree/Optimal.lean`; only their invariants `d₁, d₂, x` are integers.

**Status.** WP-N (N7a) proved.
-/

namespace QuadraticOrder

open Matrix

/-! ### The invariant `x` and the commutator: (8.1), (8.2) -/

section Invariant

variable {R : Type*} [CommRing R]

/-- The **invariant `x` of a pair of matrices**
(`proofs/thm-tree-dictionary.md`, *In terms of `(d₁, d₂, x)`*):
`x = 2 tr(τ₁ τ₂) - tr τ₁ · tr τ₂`.  With `e_i = 2 τ_i - tr τ_i`, the element of trace zero
whose square is the discriminant of `τ_i`, it is the number with `e₁ e₂ + e₂ e₁ = 2 x`
(`two_smul_sub_trace_mul_add`): the `x` of `proofs/q-3-0-1.md`. -/
def pairInvariant (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) : R :=
  2 * (τ₁ * τ₂).trace - τ₁.trace * τ₂.trace

/-- The invariant `x` is symmetric in the two matrices, because
`tr(τ₁ τ₂) = tr(τ₂ τ₁)`. -/
theorem pairInvariant_comm (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) :
    pairInvariant τ₂ τ₁ = pairInvariant τ₁ τ₂ := by
  rw [pairInvariant, pairInvariant, trace_mul_comm, mul_comm τ₂.trace]

/-- **(8.1), first half.**  The matrix `e = 2 τ - tr τ` has square the discriminant
`(tr τ)² - 4 det τ`. -/
theorem two_smul_sub_trace_sq (τ : Matrix (Fin 2) (Fin 2) R) :
    ((2 : R) • τ - τ.trace • (1 : Matrix (Fin 2) (Fin 2) R)) ^ 2 =
      (τ.trace ^ 2 - 4 * τ.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, mul_apply, Fin.sum_univ_two, det_fin_two, trace_fin_two] <;> ring

/-- **(8.1), second half.**  With `e_i = 2 τ_i - tr τ_i`, the matrix `e₁ e₂ + e₂ e₁` is
the scalar `2 x`. -/
theorem two_smul_sub_trace_mul_add (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) :
    ((2 : R) • τ₁ - τ₁.trace • (1 : Matrix (Fin 2) (Fin 2) R)) *
        ((2 : R) • τ₂ - τ₂.trace • (1 : Matrix (Fin 2) (Fin 2) R)) +
      ((2 : R) • τ₂ - τ₂.trace • (1 : Matrix (Fin 2) (Fin 2) R)) *
        ((2 : R) • τ₁ - τ₁.trace • (1 : Matrix (Fin 2) (Fin 2) R)) =
      (2 * pairInvariant τ₁ τ₂) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairInvariant, mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

/-- **(8.2), the invariant in terms of the forms.**  If `(A_i, B_i, C_i)` is the form
`(τ_i 1 0, τ_i 1 1 - τ_i 0 0, -τ_i 0 1)` of `τ_i`, then
`x = B₁ B₂ - 2 A₁ C₂ - 2 A₂ C₁`. -/
theorem pairInvariant_eq (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) :
    pairInvariant τ₁ τ₂ = (τ₁ 1 1 - τ₁ 0 0) * (τ₂ 1 1 - τ₂ 0 0) -
      2 * τ₁ 1 0 * (-τ₂ 0 1) - 2 * τ₂ 1 0 * (-τ₁ 0 1) := by
  simp only [pairInvariant, trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

/-- The discriminant `(tr N)² - 4 det N` of a `2 × 2` matrix over a commutative ring is
the discriminant `B² - 4 A C` of its form `(A, B, C) = (N 1 0, N 1 1 - N 0 0, -N 0 1)`. -/
theorem trace_sq_sub_four_mul_det (N : Matrix (Fin 2) (Fin 2) R) :
    N.trace ^ 2 - 4 * N.det = (N 1 1 - N 0 0) ^ 2 - 4 * N 1 0 * (-N 0 1) := by
  rw [trace_fin_two, det_fin_two]
  ring

/-- **(8.2), the identity between forms.**  For two binary quadratic forms,
`-4 R(q₁, q₂) = disc q₁ · disc q₂ - (B₁ B₂ - 2 A₁ C₂ - 2 A₂ C₁)²`. -/
theorem neg_four_mul_formRes (A₁ B₁ C₁ A₂ B₂ C₂ : R) :
    -4 * formRes A₁ B₁ C₁ A₂ B₂ C₂ = (B₁ ^ 2 - 4 * A₁ * C₁) * (B₂ ^ 2 - 4 * A₂ * C₂) -
      (B₁ * B₂ - 2 * A₁ * C₂ - 2 * A₂ * C₁) ^ 2 := by
  simp only [formRes]
  ring

/-- **(8.2) of `proofs/thm-tree-dictionary.md`: the commutator identity.**  For two
`2 × 2` matrices over a commutative ring,
`4 det (τ₁ τ₂ - τ₂ τ₁) = disc τ₁ · disc τ₂ - x²`, where `disc τ = (tr τ)² - 4 det τ` and
`x = 2 tr(τ₁ τ₂) - tr τ₁ tr τ₂`.  So the number `m = (d₁ d₂ - x²)/4` of
`proofs/q-3-0-1.md` is the determinant of the commutator. -/
theorem four_mul_det_comm (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) R) :
    4 * (τ₁ * τ₂ - τ₂ * τ₁).det =
      (τ₁.trace ^ 2 - 4 * τ₁.det) * (τ₂.trace ^ 2 - 4 * τ₂.det) - pairInvariant τ₁ τ₂ ^ 2 := by
  -- the left side is `-4 R(q₁, q₂)` by (5.1); the right side is written with the forms
  rw [det_comm_eq_neg_formRes, trace_sq_sub_four_mul_det, trace_sq_sub_four_mul_det,
    pairInvariant_eq, ← neg_four_mul_formRes]
  ring

end Invariant

variable {p : ℕ} [Fact p.Prime]

/-- **(8.2) over `ℤ_p`.**  For `τ₁, τ₂ ∈ M₂(ℤ_p)`,
`4 det (τ₁ τ₂ - τ₂ τ₁) = disc τ₁ · disc τ₂ - x²`, with the discriminant `matrixDisc` of
`LatticeTree/Optimal.lean`. -/
theorem four_mul_det_comm_matrixDisc (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]) :
    4 * (τ₁ * τ₂ - τ₂ * τ₁).det =
      matrixDisc τ₁ * matrixDisc τ₂ - pairInvariant τ₁ τ₂ ^ 2 :=
  four_mul_det_comm τ₁ τ₂

/-! ### Integers in `ℤ_p`: (8.3) -/

/-- **(8.3).**  An integer is divisible by `p` in `ℤ_p` exactly when it is divisible by
`p` in `ℤ`. -/
theorem natCast_dvd_intCast_iff (a : ℤ) : (p : ℤ_[p]) ∣ (a : ℤ_[p]) ↔ (p : ℤ) ∣ a := by
  simpa using PadicInt.pow_p_dvd_int_iff (p := p) 1 a

/-- **(8.3) for `p = 2`.**  For integers `a`, `c`: `2^k` divides `a - c` in `ℤ_2` exactly
when `a ≡ c (mod 2^k)`. -/
theorem two_pow_dvd_intCast_sub_iff (hp : p = 2) (k : ℕ) (a c : ℤ) :
    (2 : ℤ_[p]) ^ k ∣ (a : ℤ_[p]) - c ↔ a ≡ c [ZMOD 2 ^ k] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd, ← natCast_eq_two hp, ← Int.cast_sub,
    PadicInt.pow_p_dvd_int_iff, hp]
  norm_num

/-- **(8.3).**  The valuation in `ℤ_p` of an integer `a` is the exponent `padicValInt p a`
of `p` in `a` (both are `0` for `a = 0`). -/
theorem valuation_intCast (a : ℤ) : (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := PadicInt.valuation_coe (p := p) (a : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

/-! ### Types of integers: (8.4), (8.5) -/

/-- The integer `D` is **of type `t` at `p`**
(`proofs/thm-tree-dictionary.md`, *In terms of `(d₁, d₂, x)`*): the conditions of
`IsFundamentalAt`, read on integers.

For odd `p`: the Legendre symbol `(D/p)` is `-1` (vertex: `p` is inert), it is `1` (line:
`p` splits), or `p` divides `D` exactly once (edge: `p` ramifies).  For `p = 2`:
`D ≡ 5 (mod 8)` (vertex), `D ≡ 1 (mod 8)` (line), or `D ≡ 8, 12 (mod 16)` (edge). -/
def IsFundamentalAtInt (p : ℕ) [Fact p.Prime] (D : ℤ) : LocusType → Prop
  | .vertex => if p = 2 then D ≡ 5 [ZMOD 8] else legendreSym p D = -1
  | .line => if p = 2 then D ≡ 1 [ZMOD 8] else legendreSym p D = 1
  | .edge =>
    if p = 2 then D ≡ 8 [ZMOD 16] ∨ D ≡ 12 [ZMOD 16] else (p : ℤ) ∣ D ∧ ¬ (p : ℤ) ^ 2 ∣ D

/-- Whether an integer is of a given type at `p` is decidable: the conditions are
congruences, divisibilities and a value of the Legendre symbol. -/
instance IsFundamentalAtInt.instDecidable (D : ℤ) (t : LocusType) :
    Decidable (IsFundamentalAtInt p D t) := by
  cases t <;> unfold IsFundamentalAtInt <;> infer_instance

/-- **(8.4) of `proofs/thm-tree-dictionary.md`: types from integers.**  An integer `D` is
a fundamental discriminant at `p` of type `t`, as an element of `ℤ_p`, if and only if it
is of type `t` at `p` as an integer: for odd `p`, `(D/p) = -1`, `(D/p) = 1`, or `p ∣ D`
and `p² ∤ D`; for `p = 2`, `D ≡ 5 (mod 8)`, `D ≡ 1 (mod 8)`, or `D ≡ 8, 12 (mod 16)`. -/
theorem isFundamentalAt_intCast_iff (D : ℤ) (t : LocusType) :
    IsFundamentalAt p (D : ℤ_[p]) t ↔ IsFundamentalAtInt p D t := by
  -- `D` is divisible by `p` in `ℤ_p` exactly when its class modulo `p` is zero
  have h0 : (p : ℤ_[p]) ∣ (D : ℤ_[p]) ↔ (D : ZMod p) = 0 := by
    rw [← toZMod_eq_zero_iff_dvd, map_intCast]
  by_cases hp : p = 2
  · -- `p = 2`: divisibility by `8 = 2³` and `16 = 2⁴` in `ℤ_2` is a congruence in `ℤ`
    have h8 : (8 : ℤ_[p]) = 2 ^ 3 := by norm_num
    have h16 : (16 : ℤ_[p]) = 2 ^ 4 := by norm_num
    have key := two_pow_dvd_intCast_sub_iff hp
    cases t
    · simpa only [IsFundamentalAt, IsFundamentalAtInt, if_pos hp, h8] using key 3 D 5
    · simp only [IsFundamentalAt, IsFundamentalAtInt, if_pos hp, h16]
      exact or_congr (by simpa using key 4 D 8) (by simpa using key 4 D 12)
    · simpa only [IsFundamentalAt, IsFundamentalAtInt, if_pos hp, h8] using key 3 D 1
  · cases t
    · -- type `V`: the class of `D` is not a square; then it is not zero
      simp only [IsFundamentalAt, IsFundamentalAtInt, if_neg hp, h0, map_intCast,
        legendreSym.eq_neg_one_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => h (h' ▸ IsSquare.zero), h⟩⟩
    · -- type `E`: `p ∣ D` and `p² ∤ D`, in `ℤ_p` and in `ℤ`
      simp only [IsFundamentalAt, IsFundamentalAtInt, if_neg hp]
      rw [natCast_dvd_intCast_iff, PadicInt.pow_p_dvd_int_iff]
    · -- type `L`: the class of `D` is a non-zero square
      simp only [IsFundamentalAt, IsFundamentalAtInt, if_neg hp, h0, map_intCast]
      constructor
      · rintro ⟨h, hsq⟩
        exact (legendreSym.eq_one_iff p h).mpr hsq
      · intro h
        have hne : (D : ZMod p) ≠ 0 := fun h' => by
          rw [(legendreSym.eq_zero_iff p D).mpr h'] at h
          exact absurd h (by norm_num)
        exact ⟨hne, (legendreSym.eq_one_iff p hne).mp h⟩

/-- **(8.5).**  An integer `D` is of type vertex at `p` exactly when the symbol
`kroneckerAtPrime D p` is `-1`: `p` is inert. -/
theorem isFundamentalAtInt_vertex_iff (D : ℤ) :
    IsFundamentalAtInt p D .vertex ↔ kroneckerAtPrime D p = -1 := by
  by_cases hp : p = 2
  · subst hp
    rw [kroneckerAtPrime_two_eq_neg_one_iff, IsFundamentalAtInt, if_pos rfl]
    exact Iff.rfl
  · rw [kroneckerAtPrime_of_ne_two hp, IsFundamentalAtInt, if_neg hp]

/-- **(8.5).**  An integer `D` is of type line at `p` exactly when the symbol
`kroneckerAtPrime D p` is `1`: `p` splits. -/
theorem isFundamentalAtInt_line_iff (D : ℤ) :
    IsFundamentalAtInt p D .line ↔ kroneckerAtPrime D p = 1 := by
  by_cases hp : p = 2
  · subst hp
    rw [kroneckerAtPrime_two_eq_one_iff, IsFundamentalAtInt, if_pos rfl]
    exact Iff.rfl
  · rw [kroneckerAtPrime_of_ne_two hp, IsFundamentalAtInt, if_neg hp]

/-- **(8.5).**  If the integer `D` is of type edge at `p`, the symbol
`kroneckerAtPrime D p` is `0`: `p` ramifies. -/
theorem IsFundamentalAtInt.kroneckerAtPrime_eq_zero {D : ℤ}
    (h : IsFundamentalAtInt p D .edge) : kroneckerAtPrime D p = 0 := by
  by_cases hp : p = 2
  · -- `D ≡ 8, 12 (mod 16)` is even, so `D` is neither `1` nor `5` modulo `8`
    subst hp
    rw [IsFundamentalAtInt, if_pos rfl, Int.ModEq, Int.ModEq] at h
    rw [kroneckerAtPrime_two, if_neg (by omega), if_neg (by omega)]
  · rw [IsFundamentalAtInt, if_neg hp] at h
    exact (kroneckerAtPrime_eq_zero_iff_of_ne_two hp).mpr h.1

/-- **(8.5).**  An integer `D` that has a type at `p` is of type edge exactly when the
symbol `kroneckerAtPrime D p` is `0`.  So the type of such a `D` is read off the symbol:
`-1` vertex, `0` edge, `1` line. -/
theorem isFundamentalAtInt_edge_iff {D : ℤ} (hD : ∃ t, IsFundamentalAtInt p D t) :
    IsFundamentalAtInt p D .edge ↔ kroneckerAtPrime D p = 0 := by
  refine ⟨IsFundamentalAtInt.kroneckerAtPrime_eq_zero, fun h => ?_⟩
  obtain ⟨t, ht⟩ := hD
  cases t
  · rw [isFundamentalAtInt_vertex_iff, h] at ht
    exact absurd ht (by norm_num)
  · exact ht
  · rw [isFundamentalAtInt_line_iff, h] at ht
    exact absurd ht (by norm_num)

/-- **(8.5).**  A fundamental discriminant has a type at every prime `p`.  For odd `p`
the Legendre symbol is `±1` when `p ∤ D`, and `p² ∤ D` when `p ∣ D`; for `p = 2`,
`D ≡ 1 (mod 4)` is `1` or `5` modulo `8`, and `D = 4 k` with `k ≡ 2, 3 (mod 4)` is `8` or
`12` modulo `16`. -/
theorem IsFundamentalDiscriminant.exists_isFundamentalAtInt {D : ℤ}
    (hD : IsFundamentalDiscriminant D) : ∃ t, IsFundamentalAtInt p D t := by
  by_cases hp : p = 2
  · have h : D % 8 = 1 ∨ D % 8 = 5 ∨ D % 16 = 8 ∨ D % 16 = 12 := by
      rcases hD with ⟨h, -⟩ | ⟨h, -, h'⟩ <;> omega
    rcases h with h | h | h
    · exact ⟨.line, by simpa only [IsFundamentalAtInt, if_pos hp] using h⟩
    · exact ⟨.vertex, by simpa only [IsFundamentalAtInt, if_pos hp] using h⟩
    · refine ⟨.edge, ?_⟩
      simp only [IsFundamentalAtInt, if_pos hp, Int.ModEq]
      omega
  · by_cases h0 : (D : ZMod p) = 0
    · refine ⟨.edge, ?_⟩
      simp only [IsFundamentalAtInt, if_neg hp]
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0,
        hD.not_sq_dvd_of_ne_two Fact.out hp⟩
    · rcases legendreSym.eq_one_or_neg_one p h0 with h | h
      · exact ⟨.line, by simpa only [IsFundamentalAtInt, if_neg hp] using h⟩
      · exact ⟨.vertex, by simpa only [IsFundamentalAtInt, if_neg hp] using h⟩

/-! ### The count for integer invariants -/

variable {d₁ d₂ D₁ D₂ x m : ℤ} {t₁ t₂ : LocusType} {w₁ w₂ : ℕ}
  {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]}

/-- **The determinant of the commutator is `m`.**  Let `τ₁, τ₂ ∈ M₂(ℤ_p)` have
discriminants `d₁, d₂` and invariant `x`, for integers with `4 m = d₁ d₂ - x²`.  Then
`det (τ₁ τ₂ - τ₂ τ₁) = m`: the factor `4` of (8.2) is cancelled in `ℤ_p`, also when
`p = 2`. -/
theorem det_comm_eq_intCast (hm : 4 * m = d₁ * d₂ - x ^ 2)
    (hτ₁ : matrixDisc τ₁ = (d₁ : ℤ_[p])) (hτ₂ : matrixDisc τ₂ = (d₂ : ℤ_[p]))
    (hx : pairInvariant τ₁ τ₂ = (x : ℤ_[p])) : (τ₁ * τ₂ - τ₂ * τ₁).det = (m : ℤ_[p]) := by
  have h4 : (4 : ℤ_[p]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  rw [four_mul_det_comm_matrixDisc, hτ₁, hτ₂, hx]
  exact_mod_cast hm.symm

/-- **The count of simultaneous optimal embeddings for integer invariants**
(`proofs/thm-tree-dictionary.md`, *In terms of `(d₁, d₂, x)`*, the corollary; Corollary 2
of `proofs/q-3-0-1.md` with Theorem B).  Let `d₁, d₂, x, m` be integers with
`4 m = d₁ d₂ - x²` and `m ≠ 0`, and let `d_i = p^(2 w_i) D_i` with `D_i` an integer of
type `t_i` at `p`.  Let `τ₁, τ₂ ∈ M₂(ℤ_p)` be any two matrices of discriminants `d₁, d₂`
with `2 tr(τ₁ τ₂) - tr τ₁ tr τ₂ = x`.  Then the number of vertices of the lattice tree at
which `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded is
`localFactor p t₁ w₁ t₂ w₂ (v_p(m))`, where `v_p(m)` is the exponent of `p` in `m`. -/
theorem ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant
    (hd₁ : d₁ = (p : ℤ) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAtInt p D₁ t₁)
    (hd₂ : d₂ = (p : ℤ) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAtInt p D₂ t₂)
    (hm : 4 * m = d₁ * d₂ - x ^ 2) (hm0 : m ≠ 0)
    (hτ₁ : matrixDisc τ₁ = (d₁ : ℤ_[p])) (hτ₂ : matrixDisc τ₂ = (d₂ : ℤ_[p]))
    (hx : pairInvariant τ₁ τ₂ = (x : ℤ_[p])) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard =
      localFactor p t₁ w₁ t₂ w₂ (padicValInt p m) := by
  -- the discriminants are `p^(2 w_i) D_i` in `ℤ_p`
  have h₁ : matrixDisc τ₁ = (p : ℤ_[p]) ^ (2 * w₁) * (D₁ : ℤ_[p]) := by
    rw [hτ₁, hd₁]
    push_cast
    ring
  have h₂ : matrixDisc τ₂ = (p : ℤ_[p]) ^ (2 * w₂) * (D₂ : ℤ_[p]) := by
    rw [hτ₂, hd₂]
    push_cast
    ring
  -- the determinant of the commutator is `m ≠ 0`
  have hdet := det_comm_eq_intCast hm hτ₁ hτ₂ hx
  have hne : (τ₁ * τ₂ - τ₂ * τ₁).det ≠ 0 := by
    rw [hdet]
    exact_mod_cast hm0
  -- Theorem 3, with (8.4) for the types and (8.3) for the valuation of `m`
  rw [ncard_setOf_isOptimalAt_eq_localFactor h₁ ((isFundamentalAt_intCast_iff D₁ t₁).mpr hD₁)
    h₂ ((isFundamentalAt_intCast_iff D₂ t₂).mpr hD₂) hne, hdet, valuation_intCast]

/-- The pair `(τ₁, τ₂)` of matrices over `ℤ_p` **has invariants `(d₁, d₂, x)`**
(`proofs/thm-tree-dictionary.md`, *In terms of `(d₁, d₂, x)`*): the discriminants of
`τ₁` and `τ₂` are the integers `d₁` and `d₂`, and `2 tr(τ₁ τ₂) - tr τ₁ tr τ₂` is the
integer `x`.  These are the three numbers by which `proofs/q-3-0-1.md` indexes a pair of
embeddings. -/
def HasInvariants (τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]) (d₁ d₂ x : ℤ) : Prop :=
  matrixDisc τ₁ = (d₁ : ℤ_[p]) ∧ matrixDisc τ₂ = (d₂ : ℤ_[p]) ∧
    pairInvariant τ₁ τ₂ = (x : ℤ_[p])

/-- Exchanging the two matrices exchanges `d₁` and `d₂` and keeps `x`. -/
theorem HasInvariants.symm (h : HasInvariants τ₁ τ₂ d₁ d₂ x) :
    HasInvariants τ₂ τ₁ d₂ d₁ x :=
  ⟨h.2.1, h.1, by rw [pairInvariant_comm]; exact h.2.2⟩

/-- **The count for a pair with invariants `(d₁, d₂, x)`**: the statement of
`ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant` with the three hypotheses on
the matrices gathered in `HasInvariants`. -/
theorem HasInvariants.ncard_setOf_isOptimalAt (h : HasInvariants τ₁ τ₂ d₁ d₂ x)
    (hd₁ : d₁ = (p : ℤ) ^ (2 * w₁) * D₁) (hD₁ : IsFundamentalAtInt p D₁ t₁)
    (hd₂ : d₂ = (p : ℤ) ^ (2 * w₂) * D₂) (hD₂ : IsFundamentalAtInt p D₂ t₂)
    (hm : 4 * m = d₁ * d₂ - x ^ 2) (hm0 : m ≠ 0) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard =
      localFactor p t₁ w₁ t₂ w₂ (padicValInt p m) :=
  ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant hd₁ hD₁ hd₂ hD₂ hm hm0 h.1 h.2.1
    h.2.2

/-! ### Two instances -/

/-- **An instance with a conductor** (`p = 3`).  The matrices `τ₁ = !![0, -9; 1, 0]` and
`τ₂ = !![0, -2; 1, 0]` have discriminants `d₁ = -36 = 3² · (-4)`, with `(-4/3) = -1`, and
`d₂ = -8`, with `(-8/3) = 1`; their invariant is `x = -22`, and
`m = (288 - 484)/4 = -49` is prime to `3`.  The count is
`localFactor 3 .vertex 1 .line 0 0 = 1`. -/
example :
    {v : LatticeVertex 3 | IsOptimalAt (!![0, -9; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v ∧
      IsOptimalAt (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[3]) v}.ncard = 1 := by
  rw [ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant (d₁ := -36) (d₂ := -8)
    (D₁ := -4) (D₂ := -8) (x := -22) (m := -49) (t₁ := .vertex) (t₂ := .line) (w₁ := 1)
    (w₂ := 0) (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num [matrixDisc, trace_fin_two, det_fin_two])
    (by norm_num [matrixDisc, trace_fin_two, det_fin_two])
    (by norm_num [pairInvariant, trace_fin_two])]
  have hv : padicValInt 3 (-49) = 0 := padicValInt.eq_zero_of_not_dvd (by norm_num)
  rw [hv]
  decide

/-- **An instance at `p = 2`.**  The matrices `τ₁ = !![0, -1; 1, 0]` and
`τ₂ = !![1, -2; 1, 0]` have discriminants `d₁ = -4 ≡ 12 (mod 16)` and
`d₂ = -7 ≡ 1 (mod 8)`; their invariant is `x = -6`, and `m = (28 - 36)/4 = -2` has
`v_2(m) = 1`.  The count is `localFactor 2 .edge 0 .line 0 1 = 2`. -/
example :
    {v : LatticeVertex 2 | IsOptimalAt (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v ∧
      IsOptimalAt (!![1, -2; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]) v}.ncard = 2 := by
  rw [ncard_setOf_isOptimalAt_eq_localFactor_of_pairInvariant (d₁ := -4) (d₂ := -7)
    (D₁ := -4) (D₂ := -7) (x := -6) (m := -2) (t₁ := .edge) (t₂ := .line) (w₁ := 0)
    (w₂ := 0) (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num [matrixDisc, trace_fin_two, det_fin_two])
    (by norm_num [matrixDisc, trace_fin_two, det_fin_two])
    (by norm_num [pairInvariant, trace_fin_two])]
  have hv : padicValInt 2 (-2) = 1 := by simp [padicValInt]
  rw [hv]
  decide

end QuadraticOrder

