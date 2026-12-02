import QuadraticOrder.CanonicalForm
import QuadraticOrder.Coords

/-!
# Membership in the canonical ideal, in coordinates (Lemma 3.2.4, parts (i) and (iii))

**Thesis.** §3.2, Lemma 3.2.4 with Remark 3.2.5, and the minimality clause the
thesis leaves unstated (ERRATA E6.4b): the canonical ideal
`(p^k, p^{m−k}(τ − A))` meets `ℤ` in exactly `p^k ℤ`.  The thesis works under
`p ∣ f`; nothing here needs it, and the membership criterion does not even
need `p` to be prime (route R1 of `WORKPLAN.md`).

**Human-readable companion.** `proofs/lem-3-2-4.md` — Lemma M (the membership
criterion `(M)`) and Lemma C (integers in the ideal; minimal `p`-power).

**This file states/proves:**

* `pow_eq_pow_mul_pow_of_add_eq` — exponent bookkeeping: `a^n = a^i·a^j` for
  `i + j = n` (used by every file of the cluster to split `p^k`)
* `add_smul_tau_mem_canonicalIdeal_iff` — Lemma M:
  `x + y·τ ∈ (p^k, p^{m−k}(τ − A)) ↔ p^{m−k} ∣ y ∧ p^k ∣ x + A·y`
* `intCast_mem_canonicalIdeal_iff` — Lemma C: an integer `n` lies in the
  canonical ideal iff `p^k ∣ n`
* `natCast_pow_mem_canonicalIdeal_iff_of_prime` — for `p` prime, `p^j` lies in
  the canonical ideal iff `k ≤ j`
* `canonicalIdeal_minimal_pow_of_prime` — the minimality clause (E6.4b) for
  every prime `p`; the frozen `canonicalIdeal_minimal_pow` is its
  specialization

**Proof strategy.** Lemma M is read off Lemma A (`canonicalIdeal_eq_zSpan`,
already proved): an element of the ideal is `a·p^k + b·p^{m−k}(τ − A)` with
`a, b ∈ ℤ`, and comparing coordinates in the basis `(1, τ)`
(`add_smul_tau_inj`) gives `y = b·p^{m−k}` and `x + A·y = a·p^k`.  Lemma C is
Lemma M at `y = 0`.  The statement about powers of `p` adds only the fact (P1)
of the companion: `p^k ∣ p^j ↔ k ≤ j` for `p ≥ 2`.

**Divergence from thesis.** The thesis has no membership criterion; it argues
with generators in the quotient ring `(ℤ/p^k)[x]/(ḡ)`.  All later files of the
`CanonicalForm/` cluster touch the generators of the canonical ideal only
through `add_smul_tau_mem_canonicalIdeal_iff`.

**Status.** WP-C (C1, C3) proved.  New general lemmas; no frozen statement
lives in this file.
-/

namespace QuadraticOrder

variable {d : ℤ} {p k m : ℕ} {A : ℤ}

/-! ### Splitting a power of `p` -/

/-- Exponent bookkeeping: `a^n = a^i · a^j` whenever `i + j = n`.  This is
`pow_add` read from right to left with the sum of the exponents supplied as a
hypothesis; the `CanonicalForm/` files use it to split `p^k` as
`p^{2k−m}·p^{m−k}` or `p^{k−j}·p^j`, the hypothesis being closed by `omega`. -/
theorem pow_eq_pow_mul_pow_of_add_eq {M : Type*} [Monoid M] (a : M) {i j n : ℕ}
    (h : i + j = n) : a ^ n = a ^ i * a ^ j := by
  rw [← pow_add, h]

/-! ### Lemma M: the membership criterion -/

/-- **Membership criterion** (Lemma M of `proofs/lem-3-2-4.md`).  For
`k ≤ m ≤ 2k` and `p^{2k−m} ∣ g(A)`, the element `x + y·τ` lies in the canonical
ideal `(p^k, p^{m−k}(τ − A))` exactly when `p^{m−k}` divides `y` and `p^k`
divides `x + A·y`.  No primality of `p` is needed. -/
theorem add_smul_tau_mem_canonicalIdeal_iff (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A) (x y : ℤ) :
    (x : QuadraticOrder d) + y • tau ∈ canonicalIdeal d p k m A ↔
      (p : ℤ) ^ (m - k) ∣ y ∧ (p : ℤ) ^ k ∣ x + A * y := by
  -- Lemma A: the ideal is the `ℤ`-span of its two generators, so membership
  -- means being `a·p^k + b·p^{m−k}(τ − A)` for some integers `a, b`.
  have hspan : (x : QuadraticOrder d) + y • tau ∈ canonicalIdeal d p k m A ↔
      ∃ a b : ℤ, a • (p : QuadraticOrder d) ^ k +
        b • ((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d))) =
          (x : QuadraticOrder d) + y • tau := by
    rw [← Submodule.restrictScalars_mem ℤ, canonicalIdeal_eq_zSpan h2 h1 hA,
      canonicalZSpan, Submodule.mem_span_pair]
  -- The coordinates of such a combination:
  -- `a·p^k + b·p^{m−k}(τ − A) = (a·p^k − A·b·p^{m−k}) + (b·p^{m−k})·τ`.
  have hcomb (a b : ℤ) : a • (p : QuadraticOrder d) ^ k +
      b • ((p : QuadraticOrder d) ^ (m - k) * (tau - (A : QuadraticOrder d))) =
        ((a * (p : ℤ) ^ k - A * (b * (p : ℤ) ^ (m - k)) : ℤ) : QuadraticOrder d) +
          (b * (p : ℤ) ^ (m - k)) • tau := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hspan]
  constructor
  · -- (⇒) compare coordinates (M.1): `y = b·p^{m−k}` and `x + A·y = a·p^k`.
    rintro ⟨a, b, hab⟩
    rw [hcomb] at hab
    obtain ⟨hx, hy⟩ := add_smul_tau_inj.mp hab
    exact ⟨⟨b, by rw [← hy]; ring⟩, ⟨a, by rw [← hx, ← hy]; ring⟩⟩
  · -- (⇐) from `y = p^{m−k}·b` and `x + A·y = p^k·a` recover (M.1).
    rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    refine ⟨a, b, ?_⟩
    rw [hcomb]
    refine add_smul_tau_inj.mpr ⟨?_, ?_⟩
    · rw [mul_comm b, ← hb]
      linarith
    · rw [hb]
      ring

/-! ### Lemma C: the integers of the canonical ideal -/

/-- **Integers in the canonical ideal** (Lemma C of `proofs/lem-3-2-4.md`):
for admissible parameters, an integer `n` lies in `(p^k, p^{m−k}(τ − A))`
exactly when `p^k ∣ n`; that is, the ideal meets `ℤ` in `p^k ℤ`.  No primality
of `p` is needed. -/
theorem intCast_mem_canonicalIdeal_iff (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A) (n : ℤ) :
    (n : QuadraticOrder d) ∈ canonicalIdeal d p k m A ↔ (p : ℤ) ^ k ∣ n := by
  -- Lemma M at `y = 0`: the condition `p^{m−k} ∣ 0` is vacuous.
  simpa using add_smul_tau_mem_canonicalIdeal_iff h1 h2 hA n 0

/-- For a prime `p` and admissible parameters, the power `p^j` lies in the
canonical ideal `(p^k, p^{m−k}(τ − A))` exactly when `k ≤ j`. -/
theorem natCast_pow_mem_canonicalIdeal_iff_of_prime (hp : p.Prime) (h1 : m ≤ 2 * k)
    (h2 : k ≤ m) (hA : CanonicalAdmissible d p k m A) (j : ℕ) :
    (p : QuadraticOrder d) ^ j ∈ canonicalIdeal d p k m A ↔ k ≤ j := by
  -- Lemma C turns membership of `p^j` into `p^k ∣ p^j` in `ℤ` ...
  have hcast : (p : QuadraticOrder d) ^ j = (((p : ℤ) ^ j : ℤ) : QuadraticOrder d) := by
    push_cast
    rfl
  rw [hcast, intCast_mem_canonicalIdeal_iff h1 h2 hA]
  -- ... and (P1): `p^k ∣ p^j ↔ k ≤ j`, because `p ≠ 0` is not a unit.
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpu : ¬IsUnit (p : ℤ) := by
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast]
    exact hp.ne_one
  exact pow_dvd_pow_iff hp0 hpu

/-- **Minimality of the `p`-power** (Lemma 3.2.4 (iii); bridge lemma ERRATA
E6.4b), for every prime `p`: the canonical ideal contains `p^k` and no smaller
power of `p`.  The frozen `canonicalIdeal_minimal_pow` is the specialization to
a prime dividing the conductor. -/
theorem canonicalIdeal_minimal_pow_of_prime (hp : p.Prime) (h1 : m ≤ 2 * k) (h2 : k ≤ m)
    (hA : CanonicalAdmissible d p k m A) :
    (p : QuadraticOrder d) ^ k ∈ canonicalIdeal d p k m A ∧
      ∀ j < k, (p : QuadraticOrder d) ^ j ∉ canonicalIdeal d p k m A :=
  ⟨(natCast_pow_mem_canonicalIdeal_iff_of_prime hp h1 h2 hA k).2 le_rfl, fun j hj hmem =>
    absurd ((natCast_pow_mem_canonicalIdeal_iff_of_prime hp h1 h2 hA j).1 hmem) (not_le.2 hj)⟩

end QuadraticOrder
