import QuadraticOrder.InvertibleCount.RootLift
import QuadraticOrder.RootCounting.Order

/-!
# The numbers `E_s` at a conductor prime

**Thesis.** §3.3, proof of Corollary 3.1.3 (pp. 22–25): the number of
parameters `A` modulo `p^s` with `v_p(g(A)) = s`, for a prime `p` dividing the
conductor.  The thesis evaluates these numbers inside its sums, with a separate
(and partly wrong, ERRATA E5) treatment of `p = 2`; here they are a table,
uniform in `p`.

**Human-readable companion.** `proofs/cor-3-1-3.md`, Step 4 (the table of
`E_s`).

**This file states/proves**, under the standing setup `p ∣ f`, with
`w = padicValNat p f`, `E_s = invertibleRootCount d p s`:

* `ConductorPrimeSetup.natCast_dvd`, `ConductorPrimeSetup.isDiscriminant` — the
  setup gives `p ∣ d` and that `d` is an imaginary quadratic discriminant
* `mul_invertibleRootCount_add_rootCountMod_of_setup` — Lemma L under the setup
* below the threshold, every case: `invertibleRootCount_two_mul_of_lt`
  (`E_{2t} = p^t − p^{t−1}`, `1 ≤ t < w`), `invertibleRootCount_two_mul_add_one_of_lt`
  (`E_{2t+1} = 0`, `t < w`)
* ramified: `invertibleRootCount_two_mul_of_ramified` (`E_{2w} = p^w − p^{w−1}`),
  `invertibleRootCount_two_mul_add_one_of_ramified` (`E_{2w+1} = p^w`),
  `invertibleRootCount_eq_zero_of_ramified` (`E_s = 0`, `s ≥ 2w + 2`)
* inert: `invertibleRootCount_two_mul_of_inert` (`E_{2w} = p^w`),
  `invertibleRootCount_eq_zero_of_inert` (`E_s = 0`, `s > 2w`)
* split: `invertibleRootCount_two_mul_of_split` (`E_{2w} = p^w − 2p^{w−1}`),
  `invertibleRootCount_of_split` (`E_s = 2p^w − 2p^{w−1}`, `s > 2w`)

**Proof strategy.** Each line is Lemma L, `p·E_s + R(s+1) = p·R(s)`
(`InvertibleCount/RootLift.lean`), with the two root counts read off the
`p`-uniform table, Corollary U of `proofs/thm-3-1-2.md`
(`RootCounting/Order.lean`), followed by cancellation of `p`.  `valD4` is never
mentioned.

**Divergence from thesis.** The thesis has no such table; see the companion,
Remark 3, for the direct evaluation it uses instead.

**Status.** WP-G (G4) proved.  New general lemmas; no frozen statement lives in
this file.
-/

namespace QuadraticOrder

variable {d D : ℤ} {f p : ℕ}

/-! ### What the standing setup provides -/

/-- Under the standing setup, `p ∣ d`: indeed `p ∣ f` and `d = D·f²`. -/
theorem ConductorPrimeSetup.natCast_dvd (d D : ℤ) (f p : ℕ) [ConductorPrimeSetup d D f p] :
    (p : ℤ) ∣ d := by
  rw [d_eq (d := d) (D := D) (f := f) (p := p)]
  exact Dvd.dvd.mul_left
    (dvd_pow (Int.natCast_dvd_natCast.mpr (p_dvd_f (d := d) (D := D))) two_ne_zero) D

/-- Under the standing setup, `d` is an imaginary quadratic discriminant. -/
theorem ConductorPrimeSetup.isDiscriminant (d D : ℤ) (f p : ℕ) [ConductorPrimeSetup d D f p] :
    IsDiscriminant d :=
  ⟨d_neg (D := D) (f := f) (p := p), emod_four d D f p⟩

/-- **Lemma L under the standing setup**: `p·E_s + R(s+1) = p·R(s)` for
`s ≥ 1`.  (`D` and `f` are explicit: the statement does not mention them.) -/
theorem mul_invertibleRootCount_add_rootCountMod_of_setup (D : ℤ) (f : ℕ)
    [ConductorPrimeSetup d D f p] {s : ℕ} (hs : 1 ≤ s) :
    p * invertibleRootCount d p s + rootCountMod d (p ^ (s + 1)) =
      p * rootCountMod d (p ^ s) :=
  mul_invertibleRootCount_add_rootCountMod
    (ConductorPrimeSetup.p_prime (d := d) (D := D) (f := f))
    (ConductorPrimeSetup.emod_four d D f p) (ConductorPrimeSetup.natCast_dvd d D f p) hs

/-- Cancelling `p` in Lemma L: from `p·E + p·a = p·b` one gets `E = b − a`. -/
private lemma eq_sub_of_mul_add_mul_eq {p E a b : ℕ} (hp : 0 < p)
    (h : p * E + p * a = p * b) : E = b - a :=
  Nat.eq_sub_of_add_eq (Nat.eq_of_mul_eq_mul_left hp (by rw [mul_add]; exact h))

/-- `p^w = p·p^{w−1}` for `w ≥ 1`. -/
private lemma pow_eq_mul_pow_sub_one (p : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    p ^ w = p * p ^ (w - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hw]

/-! ### Below the threshold: `s < 2w`, every case -/

/-- **Table of `E_s`, first line.**  For `1 ≤ t < w`: `E_{2t} = p^t − p^{t−1}`,
whatever the splitting of `p`.  (`D` is explicit: the statement does not
mention it.) -/
theorem invertibleRootCount_two_mul_of_lt (D : ℤ) [Fact p.Prime] [ConductorPrimeSetup d D f p]
    {t : ℕ} (ht : 1 ≤ t) (htw : t < padicValNat p f) :
    invertibleRootCount d p (2 * t) = p ^ t - p ^ (t - 1) := by
  have hp : p.Prime := Fact.out
  -- Lemma L with `R(2t) = R(2t+1) = p^t` (U0): `p·E + p^t = p·p^t`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := 2 * t) (by omega)
  rw [rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * t + 1) (by omega),
    rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * t) (by omega),
    show (2 * t + 1) / 2 = t by omega, show 2 * t / 2 = t by omega] at hL
  refine eq_sub_of_mul_add_mul_eq hp.pos ?_
  rw [← pow_eq_mul_pow_sub_one p ht]
  exact hL

/-- **Table of `E_s`, second line.**  For `t < w`: `E_{2t+1} = 0`, whatever the
splitting of `p`.  (`D` is explicit: the statement does not mention it.) -/
theorem invertibleRootCount_two_mul_add_one_of_lt (D : ℤ) [Fact p.Prime]
    [ConductorPrimeSetup d D f p] {t : ℕ} (htw : t < padicValNat p f) :
    invertibleRootCount d p (2 * t + 1) = 0 := by
  have hp : p.Prime := Fact.out
  -- Lemma L with `R(2t+1) = p^t`, `R(2t+2) = p^{t+1}` (U0): `p·E + p^{t+1} = p·p^t`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := 2 * t + 1) (by omega)
  rw [rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * t + 1 + 1) (by omega),
    rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * t + 1) (by omega),
    show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1) / 2 = t by omega,
    pow_succ'] at hL
  have h0 : p * invertibleRootCount d p (2 * t + 1) = 0 := by omega
  exact (Nat.mul_eq_zero.mp h0).resolve_left hp.ne_zero

/-! ### Ramified primes -/

/-- **Table of `E_s`, ramified, `s = 2w`**: `E_{2w} = p^w − p^{w−1}`. -/
theorem invertibleRootCount_two_mul_of_ramified [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 0) :
    invertibleRootCount d p (2 * padicValNat p f) =
      p ^ padicValNat p f - p ^ (padicValNat p f - 1) := by
  have hp : p.Prime := Fact.out
  have hw := ConductorPrimeSetup.padicValNat_pos d D f p
  -- Lemma L with `R(2w) = p^w` (U0) and `R(2w+1) = p^w` (U1): `p·E + p^w = p·p^w`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := 2 * padicValNat p f) (by omega)
  rw [rootCountMod_prime_pow_two_mul_add_one_of_ramified hK,
    rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * padicValNat p f) le_rfl,
    show 2 * padicValNat p f / 2 = padicValNat p f by omega] at hL
  refine eq_sub_of_mul_add_mul_eq hp.pos ?_
  rw [← pow_eq_mul_pow_sub_one p hw]
  exact hL

/-- **Table of `E_s`, ramified, `s = 2w + 1`**: `E_{2w+1} = p^w`. -/
theorem invertibleRootCount_two_mul_add_one_of_ramified [Fact p.Prime]
    [ConductorPrimeSetup d D f p] (hK : kroneckerAtPrime D p = 0) :
    invertibleRootCount d p (2 * padicValNat p f + 1) = p ^ padicValNat p f := by
  have hp : p.Prime := Fact.out
  -- Lemma L with `R(2w+1) = p^w` and `R(2w+2) = 0` (U1): `p·E + 0 = p·p^w`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := 2 * padicValNat p f + 1) (by omega)
  rw [rootCountMod_prime_pow_eq_zero_of_ramified (f := f) hK
      (i := 2 * padicValNat p f + 1 + 1) le_rfl,
    rootCountMod_prime_pow_two_mul_add_one_of_ramified hK, add_zero] at hL
  exact Nat.eq_of_mul_eq_mul_left hp.pos hL

/-- **Table of `E_s`, ramified, `s ≥ 2w + 2`**: `E_s = 0`. -/
theorem invertibleRootCount_eq_zero_of_ramified [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 0) {s : ℕ} (hs : 2 * padicValNat p f + 2 ≤ s) :
    invertibleRootCount d p s = 0 := by
  have hp : p.Prime := Fact.out
  -- Lemma L with `R(s) = 0` (U1): `p·E + R(s+1) = 0`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := s) (by omega)
  rw [rootCountMod_prime_pow_eq_zero_of_ramified (f := f) hK hs, mul_zero] at hL
  have h0 : p * invertibleRootCount d p s = 0 := by omega
  exact (Nat.mul_eq_zero.mp h0).resolve_left hp.ne_zero

/-! ### Inert primes -/

/-- **Table of `E_s`, inert, `s = 2w`**: `E_{2w} = p^w`. -/
theorem invertibleRootCount_two_mul_of_inert [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = -1) :
    invertibleRootCount d p (2 * padicValNat p f) = p ^ padicValNat p f := by
  have hp : p.Prime := Fact.out
  have hw := ConductorPrimeSetup.padicValNat_pos d D f p
  -- Lemma L with `R(2w) = p^w` (U0) and `R(2w+1) = 0` (U2): `p·E + 0 = p·p^w`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := 2 * padicValNat p f) (by omega)
  rw [rootCountMod_prime_pow_eq_zero_of_inert (f := f) hK (i := 2 * padicValNat p f + 1)
      (Nat.lt_succ_self _),
    rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * padicValNat p f) le_rfl,
    show 2 * padicValNat p f / 2 = padicValNat p f by omega, add_zero] at hL
  exact Nat.eq_of_mul_eq_mul_left hp.pos hL

/-- **Table of `E_s`, inert, `s > 2w`**: `E_s = 0`. -/
theorem invertibleRootCount_eq_zero_of_inert [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = -1) {s : ℕ} (hs : 2 * padicValNat p f < s) :
    invertibleRootCount d p s = 0 := by
  have hp : p.Prime := Fact.out
  -- Lemma L with `R(s) = 0` (U2): `p·E + R(s+1) = 0`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := s) (by omega)
  rw [rootCountMod_prime_pow_eq_zero_of_inert (f := f) hK hs, mul_zero] at hL
  have h0 : p * invertibleRootCount d p s = 0 := by omega
  exact (Nat.mul_eq_zero.mp h0).resolve_left hp.ne_zero

/-! ### Split primes -/

/-- **Table of `E_s`, split, `s = 2w`**: `E_{2w} = p^w − 2p^{w−1}`. -/
theorem invertibleRootCount_two_mul_of_split [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 1) :
    invertibleRootCount d p (2 * padicValNat p f) =
      p ^ padicValNat p f - 2 * p ^ (padicValNat p f - 1) := by
  have hp : p.Prime := Fact.out
  have hw := ConductorPrimeSetup.padicValNat_pos d D f p
  -- Lemma L with `R(2w) = p^w` (U0) and `R(2w+1) = 2p^w` (U3): `p·E + 2p^w = p·p^w`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := 2 * padicValNat p f) (by omega)
  rw [rootCountMod_prime_pow_of_split (f := f) hK (i := 2 * padicValNat p f + 1)
      (Nat.lt_succ_self _),
    rootCountMod_prime_pow_of_le_two_mul D (f := f) (i := 2 * padicValNat p f) le_rfl,
    show 2 * padicValNat p f / 2 = padicValNat p f by omega] at hL
  -- `2p^w = p·(2p^{w−1})`
  have e : 2 * p ^ padicValNat p f = p * (2 * p ^ (padicValNat p f - 1)) := by
    rw [pow_eq_mul_pow_sub_one p hw]
    ring
  refine eq_sub_of_mul_add_mul_eq hp.pos ?_
  rw [← e]
  exact hL

/-- **Table of `E_s`, split, `s > 2w`**: `E_s = 2p^w − 2p^{w−1}`. -/
theorem invertibleRootCount_of_split [Fact p.Prime] [ConductorPrimeSetup d D f p]
    (hK : kroneckerAtPrime D p = 1) {s : ℕ} (hs : 2 * padicValNat p f < s) :
    invertibleRootCount d p s =
      2 * p ^ padicValNat p f - 2 * p ^ (padicValNat p f - 1) := by
  have hp : p.Prime := Fact.out
  have hw := ConductorPrimeSetup.padicValNat_pos d D f p
  -- Lemma L with `R(s) = R(s+1) = 2p^w` (U3): `p·E + 2p^w = p·(2p^w)`
  have hL := mul_invertibleRootCount_add_rootCountMod_of_setup (d := d) (p := p) D f
    (s := s) (by omega)
  rw [rootCountMod_prime_pow_of_split (f := f) hK (i := s + 1) (by omega),
    rootCountMod_prime_pow_of_split (f := f) hK hs] at hL
  -- `2p^w = p·(2p^{w−1})`
  have e : 2 * p ^ padicValNat p f = p * (2 * p ^ (padicValNat p f - 1)) := by
    rw [pow_eq_mul_pow_sub_one p hw]
    ring
  refine eq_sub_of_mul_add_mul_eq hp.pos ?_
  rw [← e]
  exact hL

end QuadraticOrder
