import QuadraticOrder.CanonicalForm.Existence
import QuadraticOrder.CanonicalForm.Invertible
import QuadraticOrder.Index.Basic
import QuadraticOrder.RootCounting.CoprimeConductor
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Ideals of index prime to the conductor are invertible — the elementary proof

**Thesis.** Not stated; used silently (thesis §2.4 quotes Lauter–Viray's count
`A(N)` of invertible ideals for `N` prime to the conductor, where every ideal
of that norm is invertible).

**Human-readable companion.** `proofs/infra-invertibility.md`: Lemma 11 and the
first proof of Theorem 6 (statement `(★)`).

**This file states/proves:**

* `not_sq_dvd_normEval_of_not_dvd_conductor` — Lemma 11: for `d = D·f²` with
  `D` fundamental and a prime `q ∤ f`, `q ∣ d`, the polynomial `g_d` has no
  root modulo `q²`
* `exists_mul_eq_span_natCast_of_idealIndex_prime_pow` — `(★)` for an ideal of
  index `q^m`, `q ∤ f`
* `exists_mul_eq_span_natCast_of_coprime_conductor` — `(★)`: an ideal of index
  `n ≥ 1` prime to `f` divides a nonzero integer, `I·J = (N)`

The frozen statement `isInvertibleIdeal_of_coprime_conductor`
(`Index/Invertible.lean`) is the immediate consequence.

**Proof strategy.** As in the companion.  Lemma 11 transfers a root of `g_d`
modulo `q²` to a root of `g_D` modulo `q²` through the substitution
`x = f·y + c₀` of `RootCounting/CoprimeConductor.lean` (`f` is invertible
modulo `q²`), where none exists (`not_sq_dvd_normEval`).  `(★)` is an induction
along the factorization of the index (`Nat.recOnPosPrimePosCoprime`): an ideal
of prime-power index is a normal-form ideal (`exists_canonicalIdeal_eq_of_prime`)
which satisfies the hypothesis of the criterion (`⇐`) by Lemma 11; an ideal of
index `a·b`, `gcd(a, b) = 1`, is the product of its two parts
(`sup_span_natCast_mul_sup_span_natCast`), and integer witnesses multiply
(`exists_mul_eq_span_natCast_mul`).

**Divergence from thesis.** The classical proof localizes at the primes not
dividing the conductor, where `O_d` and the maximal order agree
(`proofs/infra-invertibility.md`, second proof of Theorem 6).  The elementary
proof needs no localization, no embedding into the maximal order, and no sign
hypothesis: `O_d` need not be a domain (`D = 1` is allowed), which is why the
induction carries an integer witness `I·J = (N)` instead of "invertible".

**Status.** WP-G (G5) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f : ℕ}

/-! ### Lemma 11 -/

/-- **Lemma 11.** Let `d = D·f²` with `D` a fundamental discriminant, and let
`q` be a prime with `q ∤ f` and `q ∣ d`.  Then `q² ∤ g_d(A)` for every integer
`A`: the defining polynomial of `O_d` has no root modulo `q²`. -/
theorem not_sq_dvd_normEval_of_not_dvd_conductor {q : ℕ} (hq : q.Prime)
    (hD : IsFundamentalDiscriminant D) (hdf : d = D * (f : ℤ) ^ 2) (hqf : ¬ q ∣ f)
    (hqd : (q : ℤ) ∣ d) (A : ℤ) : ¬ (q : ℤ) ^ 2 ∣ normEval d A := by
  intro h
  subst hdf
  have hD4 := emod_four_of_isFundamentalDiscriminant hD
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqf' : ¬ (q : ℤ) ∣ (f : ℤ) := fun h' => hqf (Int.natCast_dvd_natCast.mp h')
  -- `q ∣ D·f²` and `q ∤ f`, so `q ∣ D`
  have hqD : (q : ℤ) ∣ D :=
    (hqZ.dvd_or_dvd hqd).resolve_right fun h' => hqf' (hqZ.dvd_of_dvd_pow h')
  -- Bézout: `u·f + v·q² = 1`
  obtain ⟨u, v, huv⟩ : IsCoprime (f : ℤ) ((q : ℤ) ^ 2) :=
    (hqZ.coprime_iff_not_dvd.mpr hqf').symm.pow_right
  -- with `y := u·(A − c₀)`, the integer `B := f·y + c₀` is `≡ A (mod q²)`
  have hBA : (q : ℤ) ^ 2 ∣
      (f * (u * (A - D * ((f : ℤ) * (f - 1) / 2))) + D * ((f : ℤ) * (f - 1) / 2)) - A :=
    ⟨-v * (A - D * ((f : ℤ) * (f - 1) / 2)), by
      linear_combination (A - D * ((f : ℤ) * (f - 1) / 2)) * huv⟩
  -- `g_d(B) = (B − A)(B − (d − A)) + g_d(A)` is divisible by `q²`
  have hgB : (q : ℤ) ^ 2 ∣ normEval (D * (f : ℤ) ^ 2)
      (f * (u * (A - D * ((f : ℤ) * (f - 1) / 2))) + D * ((f : ℤ) * (f - 1) / 2)) := by
    rw [normEval_eq_mul_add (D * (f : ℤ) ^ 2) A]
    exact dvd_add (Dvd.dvd.mul_right hBA _) h
  -- Lemma 2.1 of `proofs/infra-glue.md`: `g_d(f·y + c₀) = f²·g_D(y)`; cancel `f²`
  rw [normEval_mul_sq_conductor hD4] at hgB
  have hgD : (q : ℤ) ^ 2 ∣ normEval D (u * (A - D * ((f : ℤ) * (f - 1) / 2))) :=
    (hqZ.coprime_iff_not_dvd.mpr hqf').pow.dvd_of_dvd_mul_left hgB
  -- but `g_D` has no root modulo `q²` when `q ∣ D` and `D` is fundamental
  exact not_sq_dvd_normEval hq hD hqD _ hgD

/-! ### Statement `(★)`: integer witnesses -/

/-- **`(★)` at a prime power.** Let `d = D·f²` with `D` fundamental and let `q`
be a prime with `q ∤ f`.  Every ideal of `O_d` of index `q^m` divides a nonzero
integer: `I·J = (N)` for some ideal `J` and some `N ≠ 0` (in fact `N = q^k`). -/
theorem exists_mul_eq_span_natCast_of_idealIndex_prime_pow {q m : ℕ} (hq : q.Prime)
    (hD : IsFundamentalDiscriminant D) (hdf : d = D * (f : ℤ) ^ 2) (hqf : ¬ q ∣ f)
    {I : Ideal (QuadraticOrder d)} (hI : idealIndex I = q ^ m) :
    ∃ (J : Ideal (QuadraticOrder d)) (n : ℕ),
      n ≠ 0 ∧ I * J = Ideal.span {(n : QuadraticOrder d)} := by
  -- the normal form, for every prime: `I = (q^k, q^{m−k}(τ − A))`
  obtain ⟨k, A, h1, h2, hA, rfl⟩ := exists_canonicalIdeal_eq_of_prime hq I hI
  have hd4 : d % 4 = 0 ∨ d % 4 = 1 := by
    rw [hdf]
    exact emod_four_mul_sq (emod_four_of_isFundamentalDiscriminant hD) f
  rcases Nat.lt_or_ge m (2 * k) with hlt | hge
  · -- `s = 2k − m ≥ 1`: Theorem 10 (b), whose hypothesis we verify
    refine ⟨Ideal.span {(q : QuadraticOrder d) ^ (2 * k - m), tauConj - (A : QuadraticOrder d)},
      q ^ k, pow_ne_zero _ hq.ne_zero, ?_⟩
    rw [Nat.cast_pow]
    refine canonicalIdeal_mul_span_eq_span_pow hq hlt h2 hA ?_
    rintro ⟨hqA, hg⟩
    have hqg : (q : ℤ) ∣ normEval d A := (dvd_pow_self (q : ℤ) (Nat.succ_ne_zero _)).trans hg
    -- `q ∣ g(A)` and `q ∣ 2A − d` force `q ∣ d = (2A − d)² − 4g(A)`
    have hqd : (q : ℤ) ∣ d := by
      by_contra hqd
      exact not_dvd_two_mul_sub_of_dvd_normEval hd4 hqd hqg hqA
    -- and `q² ∣ g(A)` (as `s + 1 ≥ 2`) contradicts Lemma 11
    exact not_sq_dvd_normEval_of_not_dvd_conductor hq hD hdf hqf hqd A
      ((pow_dvd_pow (q : ℤ) (by omega)).trans hg)
  · -- `s = 0`: Theorem 10 (a), the ideal is `(q^k)`
    have hm : m = 2 * k := le_antisymm h1 hge
    exact ⟨⊤, q ^ k, pow_ne_zero _ hq.ne_zero, by
      rw [Ideal.mul_top, canonicalIdeal_eq_span_pow_of_eq_two_mul hm, Nat.cast_pow]⟩

/-- **`(★)`, the first proof of Theorem 6.** Let `d = D·f²` with `D` a
fundamental discriminant (of either sign).  Every ideal of `O_d` of finite
index prime to the conductor `f` divides a nonzero integer: `I·J = (N)` for
some ideal `J` and some natural number `N ≠ 0`. -/
theorem exists_mul_eq_span_natCast_of_coprime_conductor (hD : IsFundamentalDiscriminant D)
    (hdf : d = D * (f : ℤ) ^ 2) {I : Ideal (QuadraticOrder d)} (hne : idealIndex I ≠ 0)
    (hcop : (idealIndex I).Coprime f) :
    ∃ (J : Ideal (QuadraticOrder d)) (n : ℕ),
      n ≠ 0 ∧ I * J = Ideal.span {(n : QuadraticOrder d)} := by
  -- induction on the index `n`, along its factorization
  obtain ⟨n, hn⟩ : ∃ n, idealIndex I = n := ⟨_, rfl⟩
  rw [hn] at hne hcop
  induction n using Nat.recOnPosPrimePosCoprime generalizing I with
  | prime_pow q m hq hm =>
    -- `n = q^m`, `m ≥ 1`: then `q ∤ f`, and the prime-power case applies
    have hqf : ¬ q ∣ f := fun hqf =>
      hq.ne_one ((hcop.coprime_dvd_left (dvd_pow_self q hm.ne')).eq_one_of_dvd hqf)
    exact exists_mul_eq_span_natCast_of_idealIndex_prime_pow hq hD hdf hqf hn
  | zero => exact absurd rfl hne
  | one =>
    -- `n = 1`: `I = O`, which divides `1`
    have hI : I = ⊤ := Ideal.Quotient.subsingleton_iff.mp (Nat.card_eq_one_iff_unique.mp hn).1
    exact ⟨⊤, 1, one_ne_zero, by rw [hI, Ideal.mul_top, Nat.cast_one, Ideal.span_singleton_one]⟩
  | coprime a b ha hb hab iha ihb =>
    -- `n = a·b`: `I = (I + a·O)·(I + b·O)`, of indices `a` and `b`
    obtain ⟨hIa, hIb⟩ := idealIndex_sup_span_natCast I hab (by omega) (by omega) hn
    rw [← sup_span_natCast_mul_sup_span_natCast I hab hn]
    exact exists_mul_eq_span_natCast_mul
      (iha (Nat.Coprime.coprime_mul_right hcop) (by omega) hIa)
      (ihb (Nat.Coprime.coprime_mul_left hcop) (by omega) hIb)

end QuadraticOrder
