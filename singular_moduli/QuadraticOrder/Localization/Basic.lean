import QuadraticOrder.Norm
import QuadraticOrder.Conj
import QuadraticOrder.Prime.ConductorPrime
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Localization at the unique prime over `p ∣ f` (Lemma 3.2.2)

**Thesis.** Lemma 3.2.2 — with the standing hypothesis made explicit
(ERRATA E6.2): `P` is the UNIQUE prime of `O_d` over `p` (true whenever
`p ∣ f`, by `existsUnique_isPrime_mem_of_dvd_conductor`); the lemma is FALSE
for split `p`.

**Human-readable companion.** `proofs/lem-3-2-2.md`.

**This file proves:**

* `intCast_mem_iff_dvd_of_natCast_mem` — Step 1: an integer lies in `P` iff
  `p` divides it
* `conj_mem_iff_of_natCast_mem` — Step 2: `P` is stable under conjugation
* `add_smul_tau_mem_iff_dvd_normForm` — Lemma N: `x + y·τ ∈ P` iff
  `p ∣ N(x + y·τ)`
* `exists_mul_conj_eq_intCast_of_notMem` — the denominator of Step 5: for
  `β ∉ P`, the integer `β·β̄` is prime to `p`
* `exists_int_denominator` (frozen) — every element of `(O_d)_P` is `α/t` with
  `α ∈ O_d` and `t ∈ ℤ` prime to `p` (the thesis's "`O_P = ℤ_(p)[τ]`")
* `isUnit_algebraMap_atPrime_iff_not_dvd_norm` (frozen) — `x + y·τ` becomes a
  unit in `(O_d)_P` iff `p ∤ N(x + y·τ)`

**Proof strategy.** The steps of the companion, in order.  Conjugation is a
ring automorphism fixing `p`, so the preimage of `P` under it is a prime
containing `p`, hence `P` itself by uniqueness (Step 2).  Then `α ∈ P` iff the
integer `α·ᾱ = N(α)` lies in `P` (Step 3), iff `p ∣ N(α)` (Step 1).  The unit
criterion is Mathlib's `IsLocalization.AtPrime.isUnit_to_map_iff` composed with
Lemma N; for the denominators, a fraction `α/β` with `β ∉ P` is multiplied
through by `β̄`.

**Divergence from thesis.** The thesis proves `β ∉ P ⟹ p ∤ N(β)` by a product
of local indices over the primary components of `(β)`; the conjugation
argument replaces it (route R5 of `WORKPLAN.md`).  The statements avoid the
fraction field: "`z = α/t`" is written `z · t = α` in `Localization.AtPrime P`.

**Status.** WP-D (D1) proved.  The two frozen statements are unchanged.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-- **Step 1 of Lemma 3.2.2** (the integers of `P`).  For a prime ideal `P` of
`O_d` containing `p`, an integer `n` lies in `P` exactly when `p ∣ n`:
otherwise `1 = u·n + v·p` would lie in `P`. -/
theorem intCast_mem_iff_dvd_of_natCast_mem [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime] (hP : (p : QuadraticOrder d) ∈ P) (n : ℤ) :
    (n : QuadraticOrder d) ∈ P ↔ (p : ℤ) ∣ n := by
  have hp : p.Prime := ConductorPrimeSetup.p_prime (d := d) (D := D) (f := f)
  constructor
  · intro hn
    by_contra hdvd
    -- `p ∤ n`: Bézout gives `u·p + v·n = 1`, which would put `1` in `P`.
    obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hdvd
    refine (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one P).mpr ?_)
    have h1 : (1 : QuadraticOrder d) = (u : QuadraticOrder d) * (p : QuadraticOrder d) +
        (v : QuadraticOrder d) * (n : QuadraticOrder d) := by
      have := congrArg (Int.cast : ℤ → QuadraticOrder d) huv
      push_cast at this
      exact this.symm
    rw [h1]
    exact P.add_mem (P.mul_mem_left _ hP) (P.mul_mem_left _ hn)
  · rintro ⟨c, rfl⟩
    -- `p ∣ n`: `n = p·c ∈ P`.
    push_cast
    exact P.mul_mem_right _ hP

/-- **Step 2 of Lemma 3.2.2** (`P` is stable under conjugation).  For `p ∣ f`
and `P` the prime of `O_d` containing `p`: `ᾱ ∈ P` iff `α ∈ P`.  The preimage
of `P` under conjugation is a prime containing `p`, and there is only one. -/
theorem conj_mem_iff_of_natCast_mem [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime] (hP : (p : QuadraticOrder d) ∈ P)
    {z : QuadraticOrder d} : conj z ∈ P ↔ z ∈ P := by
  -- `Q := conj⁻¹(P)` is a prime ideal, and `p ∈ Q` because `conj p = p`.
  have hQ : (Ideal.comap (conj (d := d)) P).IsPrime := Ideal.comap_isPrime _ P
  have hpQ : (p : QuadraticOrder d) ∈ Ideal.comap (conj (d := d)) P := by
    rw [Ideal.mem_comap, map_natCast]
    exact hP
  -- Uniqueness of the prime containing `p` ([prop-3-2-1], Corollary 6): `Q = P`.
  obtain ⟨P₀, -, huniq⟩ :=
    existsUnique_isPrime_mem_of_dvd_conductor (d := d) (D := D) (f := f) (p := p)
  have hQP : Ideal.comap (conj (d := d)) P = P :=
    (huniq _ ⟨hQ, hpQ⟩).trans (huniq P ⟨‹P.IsPrime›, hP⟩).symm
  rw [← Ideal.mem_comap, hQP]

/-- **Lemma N of `proofs/lem-3-2-2.md`** (the norm detects `P`).  For `p ∣ f`
and `P` the prime of `O_d` containing `p`: `x + y·τ ∈ P` iff `p` divides the
norm `N(x + y·τ) = normForm d x y`. -/
theorem add_smul_tau_mem_iff_dvd_normForm [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime] (hP : (p : QuadraticOrder d) ∈ P) (x y : ℤ) :
    (x : QuadraticOrder d) + y • tau ∈ P ↔ (p : ℤ) ∣ normForm d x y := by
  -- Step 3: by Step 1 the right-hand side says `α·ᾱ = N(α) ∈ P`.
  rw [← intCast_mem_iff_dvd_of_natCast_mem (D := D) (f := f) P hP, ← mul_conj_add_smul_tau]
  constructor
  · -- `α ∈ P ⟹ α·ᾱ ∈ P`.
    exact fun h => P.mul_mem_right _ h
  · -- `α·ᾱ ∈ P ⟹ α ∈ P` or `ᾱ ∈ P`, and `ᾱ ∈ P ⟹ α ∈ P` by Step 2.
    intro h
    rcases (‹P.IsPrime›).mem_or_mem h with h | h
    · exact h
    · exact (conj_mem_iff_of_natCast_mem (D := D) (f := f) P hP).mp h

/-- **The denominator of Step 5.**  For `p ∣ f`, `P` the prime of `O_d`
containing `p` and `β ∉ P`, the product `β·β̄ = N(β)` is an integer prime to
`p`. -/
theorem exists_mul_conj_eq_intCast_of_notMem [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime] (hP : (p : QuadraticOrder d) ∈ P)
    {s : QuadraticOrder d} (hs : s ∉ P) :
    ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ s * conj s = (t : QuadraticOrder d) := by
  obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau s
  exact ⟨normForm d x y,
    fun h => hs ((add_smul_tau_mem_iff_dvd_normForm (D := D) (f := f) P hP x y).mpr h),
    mul_conj_add_smul_tau x y⟩

/-- Every element of the localization of `O_d` at the (unique) prime `P` over
`p ∣ f` has an integer denominator prime to `p`:
`z = α / t` with `α ∈ O_d`, `t ∈ ℤ`, `p ∤ t`.  This is the precise content of
the thesis's "`O_P = ℤ_(p)[τ]`". -/
theorem exists_int_denominator [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime]
    (hP : (p : QuadraticOrder d) ∈ P)
    (z : Localization.AtPrime P) :
    ∃ (α : QuadraticOrder d) (t : ℤ), ¬ (p : ℤ) ∣ t ∧
      z * algebraMap (QuadraticOrder d) (Localization.AtPrime P) (t : QuadraticOrder d) =
        algebraMap (QuadraticOrder d) (Localization.AtPrime P) α := by
  -- Step 5: write `z = α/β` with `β ∉ P` and multiply through by `β̄`.
  obtain ⟨α, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  -- `t := N(β) = β·β̄` is an integer prime to `p` (Lemma N).
  obtain ⟨t, ht, hst⟩ := exists_mul_conj_eq_intCast_of_notMem (D := D) (f := f) P hP hs
  refine ⟨α * conj s, t, ht, ?_⟩
  -- `(α/β)·(β·β̄) = α·β̄`.
  rw [← hst, map_mul, map_mul, ← mul_assoc]
  congr 1
  exact IsLocalization.mk'_spec _ α ⟨s, hs⟩

/-- Invertibility criterion in the localization: for `p ∣ f` and `P` the
unique prime over `p`, the element `x + y·τ` maps to a unit of `(O_d)_P` iff
`p` does not divide its norm `N(x + y·τ) = normForm d x y`.
FALSE for split `p` — the `ConductorPrimeSetup` hypothesis is essential
(ERRATA E6.2). -/
theorem isUnit_algebraMap_atPrime_iff_not_dvd_norm [ConductorPrimeSetup d D f p]
    (P : Ideal (QuadraticOrder d)) [P.IsPrime]
    (hP : (p : QuadraticOrder d) ∈ P) (x y : ℤ) :
    IsUnit (algebraMap (QuadraticOrder d) (Localization.AtPrime P)
        ((x : QuadraticOrder d) + y • tau)) ↔
      ¬ (p : ℤ) ∣ normForm d x y := by
  -- Step 4: an element becomes a unit in the localization iff it is outside `P`,
  -- and Lemma N translates membership in `P` into divisibility of the norm.
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P,
    ← add_smul_tau_mem_iff_dvd_normForm (D := D) (f := f) P hP]
  rfl

end QuadraticOrder
