import QuadraticOrder.CanonicalForm.Index
import QuadraticOrder.Index.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Existence of the normal form (Lemma 3.2.4, part (iv))

**Thesis.** §3.2, Lemma 3.2.4 (pp. 15–16): every `𝔭`-primary ideal of norm
`p^m` is `(p^k, p^{m−k}(τ − A))` with `m/2 ≤ k ≤ m` and
`g(A) ≡ 0 (mod p^{2k−m})`.  The thesis assumes `p ∣ f`; here the statement is
proved for **every** prime `p`, every `d`, and every ideal of index `p^m`
(route R1 of `WORKPLAN.md`).

**Human-readable companion.** `proofs/lem-3-2-4.md`, "Part (iv): existence of
the normal form" (steps 1–6) and facts (P1), (P2) of its Step 0.

**This file states/proves:**

* `exists_canonicalIdeal_eq_of_prime` — an ideal of index `p^m` (`p` prime) is
  a canonical ideal with admissible parameters; the frozen
  `exists_canonicalIdeal_eq` is its specialization

**Proof strategy.** The Lean proof follows the six steps of the companion.

* (P2) is `exists_pow_dvd_iff_mem`: an ideal of `ℤ` containing `p^n` is
  `p^j ℤ` with `j ≤ n` (`ℤ` is a PID; divisors of `p^n` are powers of `p`).
* Steps 1–4 are `exists_coord_criterion`.  Step 1 applies (P2) to the ideal
  `I ∩ ℤ` of `ℤ` (`Ideal.comap` along `ℤ → O_d`), giving `k`.  Step 2 applies
  (P2) to the ideal `tauCoordIdeal I` of `τ`-coordinates of elements of `I`,
  giving `j ≤ k` and an element `b + p^j·τ ∈ I`.  Step 3 shows `p^j ∣ b` and
  defines `A`.  Step 4 is the membership criterion
  `x + y·τ ∈ I ↔ p^j ∣ y ∧ p^k ∣ x + A·y`.
* Step 5 (root condition `p^{k−j} ∣ g(A)`) and step 6 (identification with
  `canonicalIdeal d p k (k + j) A` by Lemma M, then `k + j = m` from the index,
  Lemma B) are in the main theorem.

**Divergence from thesis.** The thesis reduces modulo `p^k` and normalizes two
generators in `(ℤ/p^k)[x]/(ḡ)`; this file computes the Hermite normal form of
the lattice `I ⊆ ℤ²` directly.  The thesis's argument is recorded in the
companion's remark "The thesis's route" and is not formalized.

**Status.** WP-C (C5) proved.  New general lemma; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d : ℤ}

/-! ### (P2): ideals of `ℤ` containing a power of `p` -/

/-- Fact (P2) of `proofs/lem-3-2-4.md`: an ideal (= additive subgroup) of `ℤ`
containing `p^n`, `p` prime, is `p^j ℤ` for some `j ≤ n`. -/
private lemma exists_pow_dvd_iff_mem {p : ℕ} (hp : p.Prime) {n : ℕ} (H : Ideal ℤ)
    (hH : (p : ℤ) ^ n ∈ H) : ∃ j ≤ n, ∀ y : ℤ, y ∈ H ↔ (p : ℤ) ^ j ∣ y := by
  -- `ℤ` is a principal ideal domain: `H = (a)`.
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, H = Ideal.span {a} :=
    ⟨_, (Ideal.span_singleton_generator H).symm⟩
  rw [Ideal.mem_span_singleton] at hH
  -- `|a|` divides `p^n`, hence is `p^j` with `j ≤ n` (unique factorization).
  have hnat : a.natAbs ∣ p ^ n := by
    have h := Int.natAbs_dvd_natAbs.mpr hH
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at h
  obtain ⟨j, hj, hja⟩ := (Nat.dvd_prime_pow hp).mp hnat
  refine ⟨j, hj, fun y => ?_⟩
  rw [Ideal.mem_span_singleton, ← Int.natAbs_dvd, hja, Nat.cast_pow]

/-! ### The `τ`-coordinates of an ideal -/

/-- The subgroup `H₁ = {y : ∃ x, x + y·τ ∈ I}` of `τ`-coordinates of the
elements of `I` (step 2 of the companion), as an ideal of `ℤ`: the image of
`I` under the `ℤ`-linear map `x + y·τ ↦ y`. -/
private noncomputable def tauCoordIdeal (I : Ideal (QuadraticOrder d)) : Ideal ℤ :=
  (I.restrictScalars ℤ).map
    ((LinearMap.snd ℤ ℤ ℤ).comp (coordEquiv (d := d)).toLinearMap)

/-- Membership in `H₁`: `y` is the `τ`-coordinate of some element of `I`. -/
private lemma mem_tauCoordIdeal {I : Ideal (QuadraticOrder d)} {y : ℤ} :
    y ∈ tauCoordIdeal I ↔ ∃ x : ℤ, (x : QuadraticOrder d) + y • tau ∈ I := by
  unfold tauCoordIdeal
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau z
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, coordEquiv_add_smul_tau,
      LinearMap.snd_apply]
    exact hz
  · rintro ⟨x, hx⟩
    refine ⟨_, hx, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, coordEquiv_add_smul_tau,
      LinearMap.snd_apply]

/-! ### Steps 1–4: the lattice in coordinates -/

/-- Steps 1–4 of Part (iv) of `proofs/lem-3-2-4.md`: an ideal `I` of index
`p^m` (`p` prime) is described in coordinates by two exponents `j ≤ k` and an
integer `A`: `x + y·τ ∈ I` iff `p^j ∣ y` and `p^k ∣ x + A·y`.  (This is the
Hermite normal form `ℤ·p^k + ℤ·p^j(τ − A)` of the lattice `I`.) -/
private lemma exists_coord_criterion {p : ℕ} (hp : p.Prime) {m : ℕ}
    (I : Ideal (QuadraticOrder d)) (hI : idealIndex I = p ^ m) :
    ∃ (k j : ℕ) (A : ℤ), j ≤ k ∧ ∀ x y : ℤ,
      (x : QuadraticOrder d) + y • tau ∈ I ↔
        (p : ℤ) ^ j ∣ y ∧ (p : ℤ) ^ k ∣ x + A * y := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Step 1: `p^m ∈ I` (Lagrange), so `I ∩ ℤ = p^k ℤ` by (P2).  This is (1).
  have hpm : (p : ℤ) ^ m ∈ I.comap (Int.castRingHom (QuadraticOrder d)) := by
    rw [Ideal.mem_comap]
    simpa using natCast_mem_of_idealIndex_eq hI
  obtain ⟨k, -, hk⟩ := exists_pow_dvd_iff_mem hp _ hpm
  have hint (n : ℤ) : (n : QuadraticOrder d) ∈ I ↔ (p : ℤ) ^ k ∣ n := by
    rw [← hk, Ideal.mem_comap, eq_intCast]
  have hpk : (((p : ℤ) ^ k : ℤ) : QuadraticOrder d) ∈ I := (hint _).mpr dvd_rfl
  -- Step 2: `p^k·τ ∈ I`, so the `τ`-coordinates of `I` form `p^j ℤ` with
  -- `j ≤ k` by (P2).  This is (2); pick `b` with `b + p^j·τ ∈ I`.
  have hpkτ : (p : ℤ) ^ k ∈ tauCoordIdeal I := by
    rw [mem_tauCoordIdeal]
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_add, zsmul_eq_mul]
    exact I.mul_mem_right _ hpk
  obtain ⟨j, hjk, hj⟩ := exists_pow_dvd_iff_mem hp _ hpkτ
  obtain ⟨b, hb⟩ := mem_tauCoordIdeal.mp ((hj _).mpr dvd_rfl)
  have hpow : (p : ℤ) ^ k = (p : ℤ) ^ (k - j) * (p : ℤ) ^ j :=
    pow_eq_pow_mul_pow_of_add_eq _ (by omega)
  -- Step 3: `p^{k−j}·(b + p^j·τ) − p^k·τ = p^{k−j}·b ∈ I ∩ ℤ`, so `p^j ∣ b`.
  have hb' : (p : ℤ) ^ j ∣ b := by
    have hmem : (((p : ℤ) ^ (k - j) * b : ℤ) : QuadraticOrder d) ∈ I := by
      have e : (((p : ℤ) ^ (k - j) * b : ℤ) : QuadraticOrder d) =
          (((p : ℤ) ^ (k - j) : ℤ) : QuadraticOrder d) *
              ((b : QuadraticOrder d) + ((p : ℤ) ^ j) • tau) -
            (((p : ℤ) ^ k : ℤ) : QuadraticOrder d) * tau := by
        rw [hpow]
        simp only [zsmul_eq_mul]
        push_cast
        ring
      rw [e]
      exact I.sub_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ hpk)
    have hdvd := (hint _).mp hmem
    rw [hpow] at hdvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hdvd
  -- Write `b = p^j·t`; the companion's `A` is `−t`, and (3) reads
  -- `p^j(τ − A) = p^j·t + p^j·τ ∈ I`.
  obtain ⟨t, rfl⟩ := hb'
  refine ⟨k, j, -t, hjk, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · -- Step 4 (⇒): `y = p^j·s` by (2); subtracting `s·p^j(τ − A)` leaves the
    -- integer `x + A·y ∈ I`, so `p^k ∣ x + A·y` by (1).
    obtain ⟨s, rfl⟩ : (p : ℤ) ^ j ∣ y := (hj y).mp (mem_tauCoordIdeal.mpr ⟨x, hxy⟩)
    refine ⟨dvd_mul_right _ _, (hint _).mp ?_⟩
    have e : ((x + -t * ((p : ℤ) ^ j * s) : ℤ) : QuadraticOrder d) =
        ((x : QuadraticOrder d) + ((p : ℤ) ^ j * s) • tau) -
          (s : QuadraticOrder d) *
            ((((p : ℤ) ^ j * t : ℤ) : QuadraticOrder d) + ((p : ℤ) ^ j) • tau) := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e]
    exact I.sub_mem hxy (I.mul_mem_left _ hb)
  · -- Step 4 (⇐): `x + y·τ = a·p^k + s·p^j(τ − A)`.
    rintro ⟨⟨s, rfl⟩, ⟨a, ha⟩⟩
    obtain rfl : x = (p : ℤ) ^ k * a + t * ((p : ℤ) ^ j * s) := by linarith
    have e : (((p : ℤ) ^ k * a + t * ((p : ℤ) ^ j * s) : ℤ) : QuadraticOrder d) +
        ((p : ℤ) ^ j * s) • tau =
          (a : QuadraticOrder d) * (((p : ℤ) ^ k : ℤ) : QuadraticOrder d) +
            (s : QuadraticOrder d) *
              ((((p : ℤ) ^ j * t : ℤ) : QuadraticOrder d) + ((p : ℤ) ^ j) • tau) := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hpk) (I.mul_mem_left _ hb)

/-! ### Steps 5–6: the root condition and the identification -/

/-- **Existence of the normal form** (Lemma 3.2.4 (iv)), for every prime `p`
and every `d`: an ideal of `O_d` of index `p^m` is the canonical ideal
`(p^k, p^{m−k}(τ − A))` for some `k` with `m ≤ 2k`, `k ≤ m` and some integer
`A` with `p^{2k−m} ∣ g(A)`.  The frozen `exists_canonicalIdeal_eq` is the
specialization to a prime dividing the conductor. -/
theorem exists_canonicalIdeal_eq_of_prime {p : ℕ} (hp : p.Prime) {m : ℕ}
    (I : Ideal (QuadraticOrder d)) (hI : idealIndex I = p ^ m) :
    ∃ (k : ℕ) (A : ℤ), m ≤ 2 * k ∧ k ≤ m ∧ CanonicalAdmissible d p k m A ∧
      I = canonicalIdeal d p k m A := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Steps 1–4: the coordinate description (4) of `I`, with `j ≤ k`.
  obtain ⟨k, j, A, hjk, hcrit⟩ := exists_coord_criterion hp I hI
  -- (1) is (4) at `y = 0`; (3) is (4) for the element `p^j(τ − A)`.
  have hint (n : ℤ) (hn : (n : QuadraticOrder d) ∈ I) : (p : ℤ) ^ k ∣ n := by
    have h := (hcrit n 0).mp (by simpa using hn)
    simpa using h.2
  have hgen : ((-(A * (p : ℤ) ^ j) : ℤ) : QuadraticOrder d) + ((p : ℤ) ^ j) • tau ∈ I :=
    (hcrit _ _).mpr ⟨dvd_rfl, ⟨0, by ring⟩⟩
  -- Step 5: `p^j·g(A) = (d − A)·p^j(τ − A) − τ·p^j(τ − A) ∈ I ∩ ℤ`, hence
  -- `p^k ∣ p^j·g(A)` and `p^{k−j} ∣ g(A)` by (P1).
  have hroot : (p : ℤ) ^ (k - j) ∣ A ^ 2 - d * A + (d ^ 2 - d) / 4 := by
    have hmem : (((p : ℤ) ^ j * (A ^ 2 - d * A + (d ^ 2 - d) / 4) : ℤ) :
        QuadraticOrder d) ∈ I := by
      have htau := tau_minimal_poly (d := d)
      have e : (((p : ℤ) ^ j * (A ^ 2 - d * A + (d ^ 2 - d) / 4) : ℤ) : QuadraticOrder d) =
          ((d - A : ℤ) : QuadraticOrder d) *
              (((-(A * (p : ℤ) ^ j) : ℤ) : QuadraticOrder d) + ((p : ℤ) ^ j) • tau) -
            tau * (((-(A * (p : ℤ) ^ j) : ℤ) : QuadraticOrder d) + ((p : ℤ) ^ j) • tau) := by
        simp only [zsmul_eq_mul] at htau ⊢
        push_cast at htau ⊢
        linear_combination ((p : QuadraticOrder d) ^ j) * htau
      rw [e]
      exact I.sub_mem (I.mul_mem_left _ hgen) (I.mul_mem_left _ hgen)
    have hdvd := hint _ hmem
    have hpow : (p : ℤ) ^ k = (p : ℤ) ^ j * (p : ℤ) ^ (k - j) :=
      pow_eq_pow_mul_pow_of_add_eq _ (by omega)
    rw [hpow] at hdvd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hdvd
  -- Step 6: with `m' = k + j` the pair `(k, A)` is admissible, and Lemma M
  -- for `canonicalIdeal d p k (k + j) A` is exactly the criterion (4).
  have h1' : k + j ≤ 2 * k := by omega
  have h2' : k ≤ k + j := Nat.le_add_right k j
  have hA' : CanonicalAdmissible d p k (k + j) A := by
    unfold CanonicalAdmissible
    rwa [show 2 * k - (k + j) = k - j by omega]
  have hIeq : I = canonicalIdeal d p k (k + j) A := by
    ext z
    obtain ⟨x, y, rfl⟩ := exists_eq_add_smul_tau z
    rw [hcrit, add_smul_tau_mem_canonicalIdeal_iff h1' h2' hA', Nat.add_sub_cancel_left]
  -- Lemma B: the index is `p^{k+j}`; comparing with `p^m` gives `m = k + j`.
  obtain rfl : m = k + j := by
    have hidx := idealIndex_canonicalIdeal_eq_pow h1' h2' hA'
    rw [← hIeq, hI] at hidx
    exact Nat.pow_right_injective hp.two_le hidx
  exact ⟨k, A, h1', h2', hA', hIeq⟩

end QuadraticOrder
