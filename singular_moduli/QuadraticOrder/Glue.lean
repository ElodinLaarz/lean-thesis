import QuadraticOrder.MaximalCase
import QuadraticOrder.Index.Basic
import QuadraticOrder.RootCounting.CoprimeConductor
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Glue: counts for arbitrary norm `n` (beyond the thesis)

**Thesis.** Not stated — the natural completion of §3.1 (see PLAN §5, WP-H):
assemble the prime-power counts (Theorem 3.1.2* for `p ∣ f`,
Proposition 3.1.1 for `p ∤ f`) into a count for arbitrary `n`, and transfer
counts to the maximal order away from the conductor.

**Human-readable companion.** `proofs/infra-glue.md`.

**This file states/proves:**

* `idealCount_one` — the only ideal of index `1` is the whole ring
* `idealCount_eq_prod_primeFactors_of_pos`, `idealCount_eq_prod_primeFactors`
  (frozen) — `idealCount d n = Π_p idealCount d (p^{v_p(n)})`; proved for
  every integer `d`
* `idealCount_eq_of_coprime_of_eq_mul_sq`, `idealCount_eq_of_coprime_conductor`
  (frozen) — for `gcd(n, f) = 1`, `idealCount d n = idealCount D n` (the
  maximal-order transfer); proved for `d = D·f²` with `D ≡ 0, 1 (mod 4)`
* `invertibleIdealCount_eq_prod_primeFactors` (frozen, **stated only**) — the
  invertible analogue of the prime-power factorization

**Proof strategy** (WP-H).  *H1*, Step 1.5 of the companion: the count is
multiplicative on coprime arguments (`idealCount_multiplicative`, WP-A) and
takes the value `1` at `1`, so `Nat.multiplicative_factorization` gives the
product over the prime factors.  *H3*, Part 2 of the companion (route R4 of
`WORKPLAN.md`): by H1 on both sides it suffices to compare the counts at a
prime power `q^m` with `q ∤ f`; by the counting formula of Lemma 3.2.4 for
every prime (`idealCount_prime_pow_eq_sum_rootCount_of_prime`) these are sums
of root counts of `g_d` and `g_D` modulo powers of `q`, and those agree by the
root bijection `y ↦ f·y + c₀` (`rootCountMod_eq_of_coprime_conductor`).
*H2* (the invertible analogue) needs the CRT bijection itself together with
the invertibility API of WP-G (task G0); it is not proved here.

**Divergence from thesis.** None (the results are beyond the thesis).  The
transfer is proved by a bijection of roots, not by the classical
extension–contraction correspondence of ideals, which the companion records in
its Remark 8.  Two frozen statements carry hypotheses their proofs do not use
(`IsDiscriminant d` in `idealCount_eq_prod_primeFactors`; fundamentality beyond
`D ≡ 0, 1 (mod 4)`, and `0 < f`, in `idealCount_eq_of_coprime_conductor`); the
general forms are the `_of_pos` and `_of_eq_mul_sq` declarations.

**Status.** WP-H: H1 and H3 proved; H2 (`invertibleIdealCount_eq_prod_primeFactors`)
is a `sorry` stub waiting for WP-G (G0).  Statements frozen by WP-0, unchanged.
-/

namespace QuadraticOrder

variable {d : ℤ}

/-! ### H1: the prime-power factorization of the count -/

/-- The whole ring is the only ideal of index `1`: `idealCount d 1 = 1`. -/
theorem idealCount_one (d : ℤ) : idealCount d 1 = 1 := by
  rw [idealCount, Nat.card_eq_one_iff_unique]
  -- an ideal has index `1` iff its quotient is a singleton, i.e. iff it is `⊤`
  have key : ∀ K : {I : Ideal (QuadraticOrder d) // idealIndex I = 1}, K.1 = ⊤ := fun K =>
    Ideal.Quotient.subsingleton_iff.mp (Nat.card_eq_one_iff_unique.mp K.2).1
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨⊤, ?_⟩⟩⟩
  · rw [key I, key J]
  · exact Nat.card_eq_one_iff_unique.mpr ⟨Ideal.Quotient.subsingleton_iff.mpr rfl, ⟨0⟩⟩

/-- **The ideal count is determined by its prime-power values**, for every
integer `d`: `idealCount d n = Π_{p ∣ n} idealCount d (p^{v_p(n)})` for
`n ≥ 1`. -/
theorem idealCount_eq_prod_primeFactors_of_pos (d : ℤ) {n : ℕ} (hn : 0 < n) :
    idealCount d n = ∏ q ∈ n.primeFactors, idealCount d (q ^ n.factorization q) := by
  -- (M): multiplicativity on coprime arguments.  `Nat.multiplicative_factorization`
  -- quantifies over all naturals; `gcd(0, y) = 1` forces `y = 1`.
  have hmul : ∀ x y : ℕ, x.Coprime y →
      idealCount d (x * y) = idealCount d x * idealCount d y := by
    intro x y hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [Nat.coprime_zero_left] at hxy
      subst hxy
      rw [idealCount_one, Nat.mul_one, Nat.mul_one]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [Nat.coprime_zero_right] at hxy
      subst hxy
      rw [idealCount_one, Nat.one_mul, Nat.one_mul]
    exact idealCount_multiplicative d hxy hx hy
  -- (U) `idealCount d 1 = 1`, and induction on the prime factorization
  rw [Nat.multiplicative_factorization (idealCount d) hmul (idealCount_one d) hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors]

set_option linter.unusedVariables false in
-- The frozen statement assumes `hd : IsDiscriminant d`, which the proof does not need
-- (WORKPLAN §9, O3): the identity holds for every integer `d`, and this is the
-- specialization of `idealCount_eq_prod_primeFactors_of_pos`.
/-- The ideal count is determined by its prime-power values:
`idealCount d n = Π_{p ∣ n} idealCount d (p^{v_p(n)})`. -/
theorem idealCount_eq_prod_primeFactors (hd : IsDiscriminant d)
    {n : ℕ} (hn : 0 < n) :
    idealCount d n = ∏ q ∈ n.primeFactors, idealCount d (q ^ n.factorization q) :=
  idealCount_eq_prod_primeFactors_of_pos d hn

/-! ### H3: transfer to the maximal order away from the conductor -/

/-- **Transfer away from the conductor**, in the generality of the proof: if
`d = D·f²` with `D ≡ 0, 1 (mod 4)` and `gcd(n, f) = 1`, then `O_d` and `O_D`
have the same number of ideals of index `n`. -/
theorem idealCount_eq_of_coprime_of_eq_mul_sq {D : ℤ} {f : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hdf : d = D * (f : ℤ) ^ 2)
    {n : ℕ} (hn : 0 < n) (hcop : n.Coprime f) :
    idealCount d n = idealCount D n := by
  -- H1 on both sides: compare the factors at each prime `q ∣ n`
  rw [idealCount_eq_prod_primeFactors_of_pos d hn, idealCount_eq_prod_primeFactors_of_pos D hn]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  -- the counting formula of Lemma 3.2.4 (every prime) on both sides
  rw [idealCount_prime_pow_eq_sum_rootCount_of_prime d hq',
    idealCount_prime_pow_eq_sum_rootCount_of_prime D hq']
  -- `q ∣ n` and `gcd(n, f) = 1`, so every power of `q` is coprime to `f`: root bijection
  refine Finset.sum_congr rfl fun k _ => rootCountMod_eq_of_coprime_conductor hD hdf ?_
  exact Nat.Coprime.pow_left _ (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq))

set_option linter.unusedVariables false in
-- The frozen statement assumes `hf : 0 < f`, which the proof does not need; of the
-- fundamentality of `D` only `D ≡ 0, 1 (mod 4)` is used.  This is the specialization
-- of `idealCount_eq_of_coprime_of_eq_mul_sq`.
/-- Away from the conductor the order and the maximal order count alike:
for `gcd(n, f) = 1`, `idealCount d n = idealCount D n` (where `d = D·f²`,
`D` fundamental).  Together with Proposition 3.1.1 this evaluates the count
at every prime not dividing `f`. -/
theorem idealCount_eq_of_coprime_conductor
    {D : ℤ} {f : ℕ} (hD : IsFundamentalDiscriminant D)
    (hdf : d = D * (f : ℤ) ^ 2) (hf : 0 < f)
    {n : ℕ} (hn : 0 < n) (hcop : n.Coprime f) :
    idealCount d n = idealCount D n :=
  idealCount_eq_of_coprime_of_eq_mul_sq (emod_four_of_isFundamentalDiscriminant hD) hdf hn hcop

/-! ### H2: the invertible analogue (stated; waits for WP-G, task G0) -/

/-- Invertible analogue of `idealCount_eq_prod_primeFactors`. -/
theorem invertibleIdealCount_eq_prod_primeFactors (hd : IsDiscriminant d)
    {n : ℕ} (hn : 0 < n) :
    invertibleIdealCount d n =
      ∏ q ∈ n.primeFactors, invertibleIdealCount d (q ^ n.factorization q) := by
  sorry

end QuadraticOrder
