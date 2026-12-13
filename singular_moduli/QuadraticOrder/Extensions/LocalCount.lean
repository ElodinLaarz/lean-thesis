import QuadraticOrder.Extensions.TheoremF
import QuadraticOrder.Extensions.LatticeTree.LocalPair

/-!
# The local factor `N_p(m_x)` is a number of vertices

**Thesis.** Question 3.0.1 and §3.4 (research layer; not a statement of the thesis).
Corollary 4 of `proofs/thm-local-pair.md`.  Let `d₁, d₂ ≡ 0, 1 (mod 4)` be integers, `x`
an integer with `x² < d₁ d₂` and `x ≡ d₁ d₂ (mod 2)`, `m = (d₁ d₂ - x²)/4`, and `p` a
prime.  The factor `N_p(m)` of Definition 1 of `proofs/q-3-0-1.md` is the function
`localFactorAt d₁ d₂ x p`: it is `0` if the Hilbert symbol `(d₁, -m)_p` is not `1`, and
otherwise it is the closed form `localFactor` at the local data of `d₁`, `d₂` and at
`v_p(m)`.  This file shows that it is the number of vertices of the tree of `ℤ_p` at which
both matrices of a pair `τ₁, τ₂ ∈ M₂(ℤ_p)` with invariants `(d₁, d₂, x)` are optimally
embedded, for every such pair, and that it is `0` if there is no such pair.

**Human-readable companion.** `proofs/thm-local-pair.md`, Section 8.

**This file proves** (in the namespace `QuadraticOrder`):

* `HasInvariants.hilbertSym_eq_one` — a pair with invariants `(d₁, d₂, x)` forces
  `(d₁, -m)_p = 1`
* `exists_hasInvariants_iff_of_mem_admissibleX`, `nonempty_localPair_iff` — Corollary 4 (2)
* `HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX`,
  `LocalPair.optimalCount_eq_localFactorAt_of_mem_admissibleX` — Corollary 4 (1) and (3)
  for a given pair: the count is `localFactorAt`, with no hypothesis on the symbol
* `localFactorAt_eq_zero_of_isEmpty` — Corollary 4 (3) when there is no pair
* `localCount`, `LocalPair.optimalCount_eq_localCount`, `localCount_eq_localFactorAt` —
  Corollary 4 with the number `c_p(d₁, d₂, x)` as a definition
* `TheoremFInputs.nonempty` — the properties (F1)–(F4) of
  `proofs/thm-global-count.md` are consistent for all `d₁, d₂ ≡ 0, 1 (mod 4)` and every
  prime `ℓ`: the pairs that (F3) asks for exist, by Corollary 4 (2)

**Proof strategy.** As in the companion: the hypotheses on `x` give `4 m = d₁ d₂ - x²`,
`d₁ ≠ 0` and `m ≠ 0` (`four_mul_mInvariant`, `ne_zero_of_mem_admissibleX`,
`mInvariant_ne_zero`), so Theorem 3 (`exists_hasInvariants_iff`) applies; the count for a
pair is Theorem 2 of `proofs/thm-global-count.md`
(`HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt`), whose hypothesis on the symbol
holds by Theorem 3.

**Divergence from thesis.** Not in the thesis.

**Status.** WP-N (N7) proved.
-/

namespace QuadraticOrder

open Matrix

variable {p : ℕ} [Fact p.Prime] {d₁ d₂ x : ℤ}

section Pair

variable {τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p]}

/-- **Corollary 4 (2) of `proofs/thm-local-pair.md`, from a pair to the symbol.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)` and let `x` be an integer with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`;
put `m = (d₁ d₂ - x²)/4`.  If a pair of matrices over `ℤ_p` has invariants `(d₁, d₂, x)`,
the Hilbert symbol `(d₁, -m)_p` is `1`. -/
theorem HasInvariants.hilbertSym_eq_one (h : HasInvariants τ₁ τ₂ d₁ d₂ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) :
    hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1 :=
  hilbertSym_eq_one_of_hasInvariants h (four_mul_mInvariant hd₁ hd₂ hx)
    (ne_zero_of_mem_admissibleX hx).1 (by exact_mod_cast mInvariant_ne_zero hd₁ hd₂ hx)

/-- **Corollary 4 (1), (3) of `proofs/thm-local-pair.md`, for a pair.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)` and let `x` be an integer with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`.
For every pair of matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` with invariants `(d₁, d₂, x)`, the number of
vertices of the lattice tree at which `ℤ_p[τ₁]` and `ℤ_p[τ₂]` are both optimally embedded
is the factor `N_p(m_x) = localFactorAt d₁ d₂ x p` of Definition 1 of
`proofs/q-3-0-1.md`.  There is no hypothesis on the Hilbert symbol: it is `1` because the
pair exists. -/
theorem HasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX
    (h : HasInvariants τ₁ τ₂ d₁ d₂ x) (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂) :
    {v | IsOptimalAt τ₁ v ∧ IsOptimalAt τ₂ v}.ncard = localFactorAt d₁ d₂ x p :=
  h.ncard_setOf_isOptimalAt_eq_localFactorAt hd₁ hd₂ hx (h.hilbertSym_eq_one hd₁ hd₂ hx)

end Pair

/-- **Corollary 4 (2) of `proofs/thm-local-pair.md`.**  Let `d₁, d₂ ≡ 0, 1 (mod 4)` and
let `x` be an integer with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`; put `m = (d₁ d₂ - x²)/4`.
A pair of matrices `τ₁, τ₂ ∈ M₂(ℤ_p)` with invariants `(d₁, d₂, x)` exists if and only if
the Hilbert symbol `(d₁, -m)_p` is `1`. -/
theorem exists_hasInvariants_iff_of_mem_admissibleX (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂) :
    (∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℤ_[p], HasInvariants τ₁ τ₂ d₁ d₂ x) ↔
      hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1 :=
  exists_hasInvariants_iff hd₁ hd₂ (four_mul_mInvariant hd₁ hd₂ hx)
    (ne_zero_of_mem_admissibleX hx).1 (by exact_mod_cast mInvariant_ne_zero hd₁ hd₂ hx)

/-- Corollary 4 (2) of `proofs/thm-local-pair.md` for the structure `LocalPair`: there is
a pair over `ℤ_p` with invariants `(d₁, d₂, x)` if and only if `(d₁, -m)_p = 1`. -/
theorem nonempty_localPair_iff (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂) :
    Nonempty (LocalPair p d₁ d₂ x) ↔ hilbertSym p d₁ (-(mInvariant d₁ d₂ x : ℤ)) = 1 := by
  rw [← exists_hasInvariants_iff_of_mem_admissibleX hd₁ hd₂ hx]
  exact ⟨fun ⟨P⟩ => ⟨P.fst, P.snd, P.hasInvariants⟩, fun ⟨τ₁, τ₂, h⟩ => ⟨⟨τ₁, τ₂, h⟩⟩⟩

/-- **Corollary 4 (3) of `proofs/thm-local-pair.md`, when there is no pair.**  Let
`d₁, d₂ ≡ 0, 1 (mod 4)` and let `x` be an integer with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`.
If no pair of matrices over `ℤ_p` has invariants `(d₁, d₂, x)`, the factor
`N_p(m_x) = localFactorAt d₁ d₂ x p` is `0`. -/
theorem localFactorAt_eq_zero_of_isEmpty (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂)
    (h : IsEmpty (LocalPair p d₁ d₂ x)) : localFactorAt d₁ d₂ x p = 0 := by
  rw [localFactorAt, if_neg]
  rw [← nonempty_localPair_iff hd₁ hd₂ hx, not_nonempty_iff]
  exact h

/-- Corollary 4 (1), (3) of `proofs/thm-local-pair.md` for the structure `LocalPair`: the
count of a pair with invariants `(d₁, d₂, x)` is `localFactorAt d₁ d₂ x p`, with no
hypothesis on the Hilbert symbol. -/
theorem LocalPair.optimalCount_eq_localFactorAt_of_mem_admissibleX (P : LocalPair p d₁ d₂ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) : P.optimalCount = localFactorAt d₁ d₂ x p :=
  P.hasInvariants.ncard_setOf_isOptimalAt_eq_localFactorAt_of_mem_admissibleX hd₁ hd₂ hx

open Classical in
/-- **The number `c_p(d₁, d₂, x)` of Corollary 4 of `proofs/thm-local-pair.md`**: the
number of vertices of the lattice tree of `ℤ_p` at which both matrices of a pair with
invariants `(d₁, d₂, x)` are optimally embedded, and `0` if there is no such pair.  The
definition chooses a pair; by `LocalPair.optimalCount_eq_localCount` the number does not
depend on the choice when `d₁, d₂ ≡ 0, 1 (mod 4)`, `x² < d₁ d₂` and `x ≡ d₁ d₂ (mod 2)`.
No formula enters this definition. -/
noncomputable def localCount (p : ℕ) [Fact p.Prime] (d₁ d₂ x : ℤ) : ℕ :=
  if h : Nonempty (LocalPair p d₁ d₂ x) then h.some.optimalCount else 0

/-- **Corollary 4 (3) of `proofs/thm-local-pair.md`: the local factor is the count.**
Let `p` be a prime, `d₁, d₂ ≡ 0, 1 (mod 4)` integers and `x` an integer with `x² < d₁ d₂`
and `x ≡ d₁ d₂ (mod 2)`.  The number `c_p(d₁, d₂, x) = localCount p d₁ d₂ x` of common
optimal vertices of a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)` (`0` if
there is none) is the factor `N_p(m_x) = localFactorAt d₁ d₂ x p` of Definition 1 of
`proofs/q-3-0-1.md`, which is computed from `d₁, d₂, x, p` by the closed form `localFactor`
and the formula for the Hilbert symbol. -/
theorem localCount_eq_localFactorAt (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1)
    (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) (hx : x ∈ admissibleX d₁ d₂) :
    localCount p d₁ d₂ x = localFactorAt d₁ d₂ x p := by
  unfold localCount
  split_ifs with h
  · exact h.some.optimalCount_eq_localFactorAt_of_mem_admissibleX hd₁ hd₂ hx
  · exact (localFactorAt_eq_zero_of_isEmpty hd₁ hd₂ hx (not_nonempty_iff.mp h)).symm

/-- **Corollary 4 (1) of `proofs/thm-local-pair.md`: the count does not depend on the
pair.**  For `d₁, d₂ ≡ 0, 1 (mod 4)` and `x` with `x² < d₁ d₂`, `x ≡ d₁ d₂ (mod 2)`, every
pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)` has `localCount p d₁ d₂ x`
common optimal vertices. -/
theorem LocalPair.optimalCount_eq_localCount (P : LocalPair p d₁ d₂ x)
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1)
    (hx : x ∈ admissibleX d₁ d₂) : P.optimalCount = localCount p d₁ d₂ x := by
  rw [localCount_eq_localFactorAt hd₁ hd₂ hx,
    P.optimalCount_eq_localFactorAt_of_mem_admissibleX hd₁ hd₂ hx]

/-! ### The inputs of Theorem F are consistent -/

/-- **The properties (F1)–(F4) are consistent** (`proofs/thm-global-count.md`, Remarks;
`proofs/thm-local-pair.md`, Section 8).  For all integers `d₁, d₂ ≡ 0, 1 (mod 4)` and
every prime `ℓ` there is a system of inputs `TheoremFInputs d₁ d₂ ℓ`.  The only property
that asks for the existence of something is (F3): at a supersingular index `x̃` and a
prime `p ≠ ℓ` it asks for a pair of matrices over `ℤ_p` with invariants `(d₁, d₂, x)`.
Such a pair exists by Corollary 4 (2), because `(d₁, -m)_p = 1` at every `p ≠ ℓ`
(`hilbertSym_eq_one_of_hilbertNegOnlyAt`).  This is a check of the hypotheses of Theorem 5
against each other; it says nothing about `J(d₁, d₂)`. -/
theorem TheoremFInputs.nonempty {d₁ d₂ : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]
    (hd₁ : d₁ % 4 = 0 ∨ d₁ % 4 = 1) (hd₂ : d₂ % 4 = 0 ∨ d₂ % 4 = 1) :
    Nonempty (TheoremFInputs d₁ d₂ ℓ) :=
  TheoremFInputs.nonempty_of_localPair hd₁ hd₂ fun _ hx hss p hp =>
    (nonempty_localPair_iff hd₁ hd₂ (mul_pow_mem_admissibleX hx)).mpr
      (hilbertSym_eq_one_of_hilbertNegOnlyAt hd₁ hd₂ hx hss.2.1 p hp)

end QuadraticOrder
