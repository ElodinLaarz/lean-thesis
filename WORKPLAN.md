# Work plan — theorem-sized work packages

How the formalization gets built. Each **work package (WP)** is a self-contained chunk —
a whole theorem plus every lemma on the way to it — sized so one engineer owns it end to
end. Packages communicate only through **frozen statement interfaces** (see Working
agreements), so they parallelize.

Companions: [PLAN.md](PLAN.md) (architecture, Mathlib audit), [ERRATA.md](ERRATA.md)
(corrected statements — **blueprint ground truth**), [THESIS_MAP.md](THESIS_MAP.md)
(thesis statement ↔ Lean coverage ledger), [docs/proof-map.html](docs/proof-map.html)
(interactive dependency graph), [AGENTS.md](AGENTS.md) (binding write-up rules).

**This revision (2026-12-01)** re-reads the thesis end to end, audits every frozen
statement by independent enumeration, verifies the cited Mathlib API on the pin, and
replaces three proof routes with strictly simpler ones (§3). Nothing frozen changes.

---

## 1. Status board

Build: `cd singular_moduli && lake exe cache get && lake build` — green on Lean 4.28.0 /
Mathlib `v4.28.0`, 2189 jobs, no warnings other than the frozen `sorry`s.

| WP | Milestone | State | `sorry`s left | Where |
|----|-----------|-------|:---:|-------|
| WP-0 scaffold, statement freeze, harness | M0 | ✅ merged | — | `Defs/`, `Harness/`, blueprint, CI |
| WP-A index layer, primary bridge, units | M1 | ✅ merged | — | `Index/{Basic,Primary}`, `Prime/ConductorPrime`, `Units` |
| WP-B root counting, all `p` | M1 | ✅ merged | — | `RootCounting/*`, `ForMathlib/Data/ZMod/SqrtCard` |
| **WP-A2** coordinates, conjugation, domain | M1 | 🆕 not started | (new file) | `Coords.lean`, `Conj.lean` |
| **WP-C** normal form (Lem 3.2.4) | M1 | ⏭ next | 5 | `CanonicalForm/Bijection.lean` |
| WP-F Theorem 3.1.2\* | M2 | blocked on WP-C | 4 | `IdealCount.lean` |
| WP-G Corollary 3.1.3\* + invertibility | M2 | blocked on WP-A2, WP-C | 4 + 1 | `InvertibleCount.lean`, `Index/Invertible.lean` |
| WP-E Proposition 3.1.1 | M1 | blocked on WP-C | 3 | `MaximalCase.lean` |
| WP-H glue for arbitrary `n` | M2 | blocked on WP-C, WP-G | 3 | `Glue.lean` |
| WP-D localization (Lem 3.2.2/7/8) | M1 | blocked on WP-A2, WP-C; **off critical path** | 4 + 1 | `Localization/*`, `Index/Invertible.lean` |
| WP-I … WP-M | M3–M4 | not started | — | — |

Total: **25 `sorry`s in 9 files**, all of them frozen WP-0 statement stubs.

## 2. Statement audit (2026-12-01)

Before spending proof effort, every frozen statement was checked against explicit
enumeration by an oracle written independently of the Lean harness:
[`scripts/audit_counts.py`](scripts/audit_counts.py) (pure Python, no dependencies;
`python3 scripts/audit_counts.py`, ~30 s; `--quick`, ~1 s). It enumerates ideals as
Hermite sublattices of ℤ² closed under τ and tests invertibility three ways
(`I·Ī = N(I)·𝒪`, form primitivity, multiplier ring), which must agree.

Grid: every fundamental `D` with `−120 ≤ D < 0`, every conductor `f ≤ 18`, every prime
`p ≤ 13`, every `m` with `p^m ≤ 4200` — **7,839** `(d, p, m)` cases under
`ConductorPrimeSetup` — plus positive fundamental `D` (including the degenerate `D = 1`)
for the statements frozen without a sign hypothesis.

| Frozen statements | Result |
|---|---|
| `IdealCount.lean` (4) — Theorem 3.1.2\* | all 7,839 cases agree |
| `InvertibleCount.lean` (4) — Corollary 3.1.3\* | all 7,839 agree; the two regimes cover every case exactly once |
| `CanonicalForm/Bijection.lean` (5) — Lemma 3.2.4 | agree, **for every prime `p` and every `d`**, not only `p ∣ f` |
| `MaximalCase.lean` (3) — Proposition 3.1.1 | agree, including `D > 0` and `D = 1` |
| `Glue.lean` (3) | agree |
| `Localization/PrincipalMin`, `PrincipalEq` — Lemmas 3.2.7, 3.2.8 | agree (≈14.8 M pairs for 3.2.8) |
| `Localization/Basic` — unit criterion of Lemma 3.2.2 | agrees |
| `Index/Invertible` — `isInvertibleIdeal_of_coprime_conductor` | agrees |

Not covered by enumeration (2 of 25): `exists_int_denominator` and
`isInvertibleIdeal_iff_isLocallyPrincipal` — both standard commutative algebra.

**The thesis as printed** fails on the grid only where ERRATA says it does: Theorem 3.1.2
at 636 points, all `p = 2` with `D ≡ 4 (mod 8)` (E2) or `D ≡ 5 (mod 8)` (E1); Corollary
3.1.3 at 234 points, all `p = 2` with `D` odd (E5). No odd-`p` failure, none for
`D ≡ 0 (mod 8)`. So ERRATA E1/E2/E5 is complete on this grid.
**Still open:** the author's own confirmation of E1–E5 (PLAN §7, Phase 0).

**Mathlib names on the pin.** PLAN §3.1's names were verified against Mathlib *master*
(2026-07-14). On the pin `v4.28.0` six do not resolve; see PLAN §3.1 "Pin check". None is
on the critical path. Present on the pin and used below:
`AddSubgroup.index_eq_natAbs_det`, `cardQuot_mul_of_coprime`,
`Nat.multiplicative_factorization`, `ClassGroup.isPrincipal_of_isUnit_coeIdeal`,
`ClassGroup.equivPic` + the `Subsingleton (CommRing.Pic R)` instance for local rings,
`IsLocalization.comap_map_of_isPrime_disjoint`.

**Gaps found in the existing code** (drive WP-A2):
the coordinate lemmas (`exists_coords`, `coords_eq`, `mul_coords`) are `private` in
`Units.lean`; there is no conjugation ring automorphism (only the element `tauConj`); there
is no `IsDomain (QuadraticOrder d)` — and every invertibility argument cancels a nonzero
element.

## 3. Route decisions (R1–R5)

The audit exposed structure that makes three planned routes unnecessary. Each decision
below **adds** lemmas; no frozen statement changes. Because the prose proofs change,
each needs driver sign-off (working agreement 1) and a doc-first rewrite, listed per
package in §6. Every signature in §6 has been typechecked against the current tree.

**R1 — Prove the normal form for every prime, by coordinates.**
An ideal `I` of index `n` in `𝒪 = ℤ ⊕ ℤτ` has Hermite basis `(a, 0), (b, c)`. Closure
under `τ` forces `c ∣ a` and `c ∣ b`, so `I = c·(ℤa′ + ℤ(τ − A))` with `c²a′ = n` and
`a′ ∣ g(A)`. Nothing here uses `p ∣ f`, primality of the ideal, or the quotient ring
`(ℤ/p^k)[x]/(ḡ)`. So Lemma 3.2.4 and its summation formula hold for *every* prime `p` and
*every* `d`, and the five frozen WP-C statements are one-line specializations.
*Replaces:* the two-generator reduction in `ℤ/p^k[x]/(g)` (Lemma D of
`proofs/lem-3-2-4.md`), which stays as a remark recording the thesis's argument.
*Buys:* WP-E and WP-H (R2, R4) for free.

**R2 — Proposition 3.1.1 from root counts, not from Dedekind theory.**
With R1, `#{I : [𝒪_D : I] = p^m} = Σ_k #roots(g_D mod p^{2k−m})`, and for fundamental `D`
the roots are: 2 at every level if `(D/p) = 1`, none if `−1`, one at level 1 only if `0`.
The sums are `m + 1`, `[m even]`, `1`.
*Replaces:* identifying `QuadraticOrder D` with a ring of integers, unique factorization
of ideals, `Ideal.absNorm`, and the `p = 2` splitting trichotomy (still unproved).
*Also:* the frozen statement has no `D < 0` and admits `D = 1`, where `𝒪_D ≅ ℤ × ℤ` is not
a domain — the Dedekind route could not have proved it as frozen.

**R3 — Invertibility by an elementary criterion, not by localization.**
For admissible `(k, A)` with `s = 2k − m ≥ 1`:
`(p^k, p^{m−k}(τ − A))` is invertible ⟺ not (`p ∣ 2A − d` and `p^{s+1} ∣ g(A)`).
(⇐) multiply by the conjugate of `(p^s, τ − A)`: the product is `p^k` times an ideal
containing the coprime integers `p^s`, `d − 2A`, `g(A)/p^s`. (⇒) otherwise
`(τ − A)·I ⊆ p·I`; if `I·J = (x)` then `(τ − A)x ∈ p·(x)`, and cancelling `x` puts
`τ − A` in `p𝒪`, absurd. For `p ∣ f` the first conjunct is automatic
(`(2A − d)² = 4g(A) + d`), giving exactly criterion (3) of `proofs/cor-3-1-3.md`.
*Replaces:* the dependence of Corollary 3.1.3\* on Lemmas 3.2.2/3.2.7/3.2.8 and on
"invertible ⟺ locally principal". The frozen fraction-free `IsInvertibleIdeal` is exactly
the shape this argument needs.

**R4 — Transfer to the maximal order by a root bijection, not an ideal correspondence.**
`τ_d = f·τ_D + c₀` with `c₀ = Df(f − 1)/2 ∈ ℤ`, hence `g_d(f·y + c₀) = f²·g_D(y)`. For
`gcd(N, f) = 1`, `y ↦ f·y + c₀` is a bijection of `ℤ/N` matching roots of `g_D` with
roots of `g_d`. With R1 this gives `idealCount d n = idealCount D n` for `gcd(n, f) = 1`.
*Replaces:* the conductor-avoiding localization isomorphism and its norm-preserving ideal
correspondence (`proofs/infra-glue.md`, Part 2).

**R5 — Localization becomes a thesis-faithfulness track.**
Lemmas 3.2.2, 3.2.7, 3.2.8 are thesis results and stay in scope, but nothing on the way
to M2 consumes them. They also get short proofs: 3.2.2 from conjugation-stability of the
unique prime; 3.2.7 because the canonical ideal is primary (WP-A bridge) with the right
index (WP-C); 3.2.8 from 3.2.7 plus uniqueness of normal forms.

## 4. Milestones and critical path

| | Milestone | Packages | Meaning |
|--|-----------|----------|---------|
| M0 | Scaffold | WP-0 ✅ | Blueprint + CI + harness; statements frozen |
| M1 | Chapter 3 preliminaries | WP-A ✅, WP-B ✅, WP-A2, WP-C, WP-E, WP-D | Every §3.2 lemma + Prop 3.1.1 sorry-free |
| M2 | **Headline counting theorems** | WP-F, WP-G, WP-H | Thesis Ch. 3 fully formal (corrected statements) |
| M3 | Conjecture stated | WP-I (+WP-J stretch) | LV Conj 1.7 stated over audited axioms |
| M4 | Research | WP-K, WP-L, WP-M | Question 3.0.1 instrumentation + extensions |

```mermaid
flowchart LR
  WPA2[WP-A2 coords, conj, domain] --> WPC[WP-C normal form, every p]
  WPC --> RT[F1-F2 root-count table]
  RT --> WPF[WP-F Thm 3.1.2*]
  WPA2 --> G1[G1-G3 invertibility criterion]
  WPC --> G1
  G1 --> WPG[WP-G Cor 3.1.3*]
  RT --> WPG
  WPC --> WPE[WP-E Prop 3.1.1]
  WPC --> WPH[WP-H glue]
  G1 --> WPH
  WPA2 -.-> WPD[WP-D localization]
  WPC -.-> WPD
  WPG -. A_N interface .-> WPI[WP-I Ch.2 statements]
  WPH --> WPL[WP-L genus + Q3.0.1]
  WPI --> WPL
  WPH --> WPM[WP-M Ga/Gm/P1]
```

**Order of attack** (one owner): WP-A2 → WP-C → F1–F2 → WP-F → G1–G4 → WP-E → WP-H →
WP-D. Headline #1 is reached after four steps; headline #2 two steps later. With more
hands: WP-E, WP-H(H3) and WP-D start as soon as WP-C lands; G1 needs only WP-A2 + C1–C4.

## 5. Working agreements (every package)

1. **Statements are frozen before proofs start.** A package removes `sorry`s under its
   frozen statements *without changing them*. New general lemmas (§6) may be added
   freely; a change to a frozen statement needs a PR touching proof doc + blueprint,
   flagged as a statement change, with driver sign-off (Caleb/Claude).
2. **One PR train per package** into `main` (PR-gated, CI green). Small stacked PRs are
   encouraged.
3. **Definition of done** — AGENTS.md §5, uniformly: zero sorries in the package's files ·
   `#print axioms` on each headline = `[propext, Classical.choice, Quot.sound]` ·
   regression vectors pass (`Harness/Regression.lean`) · `python3 scripts/audit_counts.py`
   passes · proof docs and blueprint fragments updated, `\leanok` flipped ·
   `leanblueprint checkdecls` passes.
4. **Doc-first.** Each package's first PR is the prose: update `proofs/<id>.md` and
   `blueprint/src/results/<id>.tex` to the route in §6, *then* write Lean.
5. **Don't trust the thesis text** where ERRATA overrides it. Chapter 2 statements are
   checked against the source papers (ERRATA E7).
6. **Mathlib style**: module docstrings per AGENTS §3, 100 columns, one result per file,
   case analyses over ~400 lines split into case files.
7. **No automated upstream PRs** (AGENTS §6). Upstream candidates get a `TODO(upstream):`
   line; the human opens the PR.

## 6. Packages

Sizes: S ≈ days, M ≈ 1–2 weeks, L ≈ 2–4 weeks. Names of *new* lemmas are suggestions;
frozen names are marked ❄.

### WP-A2 — Coordinates, conjugation, domain (S) 🆕

**Goal:** the public coordinate API every lattice argument below stands on.
**Depends on:** nothing. **Unblocks:** WP-C, WP-G, WP-D.

- [ ] `Coords.lean` — promote the private lemmas of `Units.lean` and add the equivalence:
  ```lean
  theorem exists_eq_add_smul_tau (z : QuadraticOrder d) :
      ∃ x y : ℤ, z = (x : QuadraticOrder d) + y • tau
  theorem add_smul_tau_inj {x y x' y' : ℤ} :
      (x : QuadraticOrder d) + y • tau = x' + y' • tau ↔ x = x' ∧ y = y'
  noncomputable def coordEquiv : QuadraticOrder d ≃ₗ[ℤ] ℤ × ℤ
  ```
  plus the product formula (`mul_coords`) and `(n : 𝒪) ∣ x + y•τ ↔ n ∣ x ∧ n ∣ y`.
  `Units.lean` then imports these instead of its private copies.
- [ ] `Conj.lean` — `conj : QuadraticOrder d ≃+* QuadraticOrder d` with `conj tau = tauConj`,
  involutive, and `z * conj z = normForm d x y` (reuse `normForm_eq_mul_conj`).
- [ ] `theorem isDomain_of_isDiscriminant (hd : IsDiscriminant d) : IsDomain (QuadraticOrder d)`
  — the norm form is positive definite (`four_mul_normForm`), so `N(z) = 0 ⇒ z = 0`, and
  `N` is multiplicative. Not a global instance (it needs `hd`); consumers use `haveI`.
- [ ] Make `span_nat_le_of_idealIndex_eq` (`Index/Basic.lean`) public: `[𝒪 : I] = n ⇒ n ∈ I`.

**Docs first:** short new section in `proofs/notation.md` (coordinates, conjugation) and
a "domain" lemma in `proofs/infra-units.md`.
**Done when:** the three files build warning-clean; `Units.lean` has no private
coordinate lemmas left.

### WP-C — The normal form keystone (Lemma 3.2.4), for every prime (M) ⏭

**Goal:** the bijection `{I : [𝒪 : I] = p^m} ↔ {(k, [A])}` and the summation formula, for
every prime `p` and every `d` (R1).
**Depends on:** WP-A2. **Unblocks:** WP-F, WP-G, WP-E, WP-H, WP-D.

Already proved: `canonicalIdeal`, `CanonicalAdmissible`, `canonicalZSpan`,
`canonicalIdeal_eq_zSpan` (none needs `p` prime).

- [ ] **C1 membership.** For `k ≤ m ≤ 2k`, admissible `A`:
  `x + y•τ ∈ canonicalIdeal d p k m A ↔ p^(m−k) ∣ y ∧ p^k ∣ x + A·y`.
  From `canonicalIdeal_eq_zSpan` and coordinates.
- [ ] **C2 index.** The map `x + y•τ ↦ (x + A·y, y)` is a surjection
  `𝒪 → ZMod (p^k) × ZMod (p^(m−k))` with kernel the ideal (C1); so the index is `p^m`.
  (Alternative: `AddSubgroup.index_eq_natAbs_det` with the triangular basis.)
  ```lean
  theorem idealIndex_canonicalIdeal_of_prime {p : ℕ} (hp : p.Prime) {k m : ℕ} {A : ℤ}
      (h1 : m ≤ 2 * k) (h2 : k ≤ m) (hA : CanonicalAdmissible d p k m A) :
      idealIndex (canonicalIdeal d p k m A) = p ^ m
  ```
  ⇒ ❄ `idealIndex_canonicalIdeal`.
- [ ] **C3 integers in the ideal.** `(n : 𝒪) ∈ canonicalIdeal … ↔ p^k ∣ n` (C1 at `y = 0`)
  ⇒ ❄ `canonicalIdeal_minimal_pow`.
- [ ] **C4 uniqueness, both directions.**
  ```lean
  theorem canonicalIdeal_eq_iff_of_prime {p : ℕ} (hp : p.Prime) {k k' m : ℕ} {A B : ℤ}
      (h1 : m ≤ 2 * k) (h2 : k ≤ m) (h1' : m ≤ 2 * k') (h2' : k' ≤ m)
      (hA : CanonicalAdmissible d p k m A) (hB : CanonicalAdmissible d p k' m B) :
      canonicalIdeal d p k m A = canonicalIdeal d p k' m B ↔
        k = k' ∧ A ≡ B [ZMOD (p : ℤ) ^ (2 * k - m)]
  ```
  (⇒): `k = k'` by C3; then C1 applied to the generator `p^(m−k)(τ − B)`. ⇒ ❄ `canonicalIdeal_inj`.
  The (⇐) direction is not frozen anywhere but is needed by C6 and by Lemma 3.2.8.
- [ ] **C5 existence** — the one real argument:
  ```lean
  theorem exists_canonicalIdeal_eq_of_prime {p : ℕ} (hp : p.Prime) {m : ℕ}
      (I : Ideal (QuadraticOrder d)) (hI : idealIndex I = p ^ m) :
      ∃ (k : ℕ) (A : ℤ), m ≤ 2 * k ∧ k ≤ m ∧ CanonicalAdmissible d p k m A ∧
        I = canonicalIdeal d p k m A
  ```
  1. `p^m ∈ I` (Lagrange). `I ∩ ℤ = aℤ` with `a ∣ p^m`, so `a = p^k`, `k ≤ m`.
  2. The τ-coordinates of `I` form a subgroup `cℤ` containing `a` (as `aτ ∈ I`), so
     `c = p^j`, `j ≤ k`. Pick `b` with `b + cτ ∈ I`.
  3. `aτ − (a/c)(b + cτ) = −(a/c)b ∈ I ∩ ℤ`, so `c ∣ b`; set `A := −b/c`. Now `c(τ − A) ∈ I`.
  4. `I = ℤa + ℤc(τ − A)`: subtract the right multiple of `c(τ − A)` to land in `I ∩ ℤ`.
  5. `τ·c(τ − A) = (d − A)·c(τ − A) − c·g(A)`, so `c·g(A) ∈ aℤ`, i.e. `p^(k−j) ∣ g(A)`.
  6. By C2 (with `m' = k + j`) the index is `p^(k+j)`; hence `j = m − k` and `m ≤ 2k`.

  ⇒ ❄ `exists_canonicalIdeal_eq`.
- [ ] **C6 bijection and count.** An `Equiv` between `{I // idealIndex I = p^m}` and
  `Σ k ∈ Icc ⌈m/2⌉ m, {A : ZMod (p^(2k−m)) // g(A) = 0}` (well defined by C4 ⇐, injective
  by C4 ⇒, surjective by C5), then `Nat.card_sigma`:
  ```lean
  theorem idealCount_prime_pow_eq_sum_rootCount_of_prime (d : ℤ) {p : ℕ} (hp : p.Prime)
      (m : ℕ) :
      idealCount d (p ^ m) =
        ∑ k ∈ Finset.Icc ((m + 1) / 2) m, rootCountMod d (p ^ (2 * k - m))
  ```
  ⇒ ❄ `idealCount_prime_pow_eq_sum_rootCount`, as
  `idealCount_prime_pow_eq_sum_rootCount_of_prime d ConductorPrimeSetup.p_prime m`.
  Expect the friction here: lifting `A : ZMod N` to ℤ, the `N = p^0 = 1` corner, and
  `Nat.card` over a sigma type. Budget accordingly.

**Docs first:** rewrite Part (iv) of `proofs/lem-3-2-4.md` to the coordinate argument
(steps 1–6); demote Lemma D and the quotient ring `R_k` to a remark "the thesis's route";
state the result for every prime (the doc's own remark "`p`-uniformity and the role of
`p ∣ f`" already says this is true). Same in `lem-3-2-4.tex`.
**Done when:** `Bijection.lean` is sorry-free; the general lemmas exist; audit passes.

### F1–F2 — Root-count table for `g` (M) — shared by WP-F and WP-G

**Goal:** closed form for `R(i) := rootCountMod d (p^i)`, `p ∣ f`. New file, e.g.
`RootCounting/Order.lean`. **Depends on:** WP-B ✅ (no order theory needed).

- [ ] **F0 setup arithmetic** under `[ConductorPrimeSetup d D f p]`, `w = v_p(f)`:
  `valD4 d p` is `2w` (`p` odd, `p ∤ D`), `2w + 1` (`p` odd, `p ∣ D`), `2w − 2` (`p = 2`,
  `D` odd), `2w` (`p = 2`, `D ≡ 4 mod 8`), `2w + 1` (`p = 2`, `8 ∣ D`); and the unit part
  `u` of `d/4`: `(u/p) = (D/p)` for odd `p`; `u ≡ D (mod 8)` for `p = 2`, `D` odd;
  `u ≡ 3 (mod 4)` for `D ≡ 4 (mod 8)`. Tie each case to `kroneckerAtPrime`.
- [ ] **F1 completing the square.** `4g(x) = (2x − d)² − d`.
  Odd `p`: `x ↦ 2x − d` is a bijection of `ZMod (p^i)`, so
  `rootCountMod d (p^i) = cardSqrts (p^i) (d : ZMod (p^i))`.
  `p = 2` (so `4 ∣ d`): `g(x) = (x − d/2)² − d/4`, so
  `rootCountMod d (2^i) = cardSqrts (2^i) ((d/4 : ℤ) : ZMod (2^i))`.
- [ ] **F2 the table** (audited, label "WP-F root-count table"), `v = valD4 d p`:

  | Range | Case | `R(i)` |
  |---|---|---|
  | `i ≤ v` | any | `p^⌊i/2⌋` (`cardSqrts_zero`) |
  | `i > v` | `v` odd (`p ∣ D`, except `D ≡ 4 mod 8`) | `0` (`cardSqrts_odd_val_eq_zero`) |
  | `i > v` | `p` odd, `(D/p) = −1` | `0` |
  | `i > v` | `p` odd, `(D/p) = 1` | `2p^w` |
  | `i = v+1` | `p = 2`, `D ≡ 4 (mod 8)` | `2^w` — **the E2 term** |
  | `i ≥ v+2` | `p = 2`, `D ≡ 4 (mod 8)` | `0` |
  | `i = v+1, v+2` | `p = 2`, `D` odd | `2^(w−1)`, `2^w` — **the E1 terms** |
  | `i ≥ v+3` | `p = 2`, `D ≡ 5 (mod 8)` | `0` |
  | `i ≥ v+3` | `p = 2`, `D ≡ 1 (mod 8)` | `2^(w+1)` |

  From `cardSqrts_prime_pow_even_val` / `cardSqrts_two_pow_even_val` with `r = v/2`;
  the residual exponent is `i − v`, never `i` (ERRATA E3).

**Done when:** the table is a set of named lemmas; a `decide`/`native_decide` row per
table line is added to `Harness/Regression.lean`.

### WP-F — Theorem 3.1.2\* (headline #1) (M)

**Depends on:** WP-C, F1–F2. **Unblocks:** WP-H.

- [ ] **F3 reindex.** `idealCount d (p^m) = Σ_{i ≡ m (2), 0 ≤ i ≤ m} R(i)` (`i = 2k − m`).
- [ ] **F4 the four sums** ⇒ ❄ `idealCount_prime_pow_of_le`, `_ramified`, `_inert`, `_split`.
  Sub-boundary block: `Σ p^⌊i/2⌋` over the admissible `i ≤ min(m, v)` is a geometric sum;
  the tail is read off the table. Keep ℕ-subtraction honest: in the split statement
  `m + 1 − 2w − ε` never truncates when `v < m` (audited).
- [ ] Case files `IdealCount/{Trivial,Ramified,Inert,Split}.lean` if the file passes ~400 lines.

**Docs first:** `proofs/thm-3-1-2.md` already follows this route; update its
correspondence table and point Steps 2 and 5 at F1/F2 by name.
**Done when:** `IdealCount.lean` sorry-free; `#print axioms` clean; audit + regression green.

### WP-G — Invertibility + Corollary 3.1.3\* (headline #2) (M)

**Depends on:** WP-A2, WP-C, F1–F2. **Unblocks:** WP-H, WP-I (`A(N)`), WP-L.

- [ ] **G0 API** for the frozen `IsInvertibleIdeal`: principal nonzero ⇒ invertible;
  `I, J` invertible ⇒ `I * J` invertible; `I * J` invertible ⇒ `I` invertible.
- [ ] **G1 the criterion** (R3):
  ```lean
  theorem isInvertibleIdeal_canonicalIdeal_iff (hd : IsDiscriminant d) {p : ℕ}
      (hp : p.Prime) {k m : ℕ} {A : ℤ} (h1 : m < 2 * k) (h2 : k ≤ m)
      (hA : CanonicalAdmissible d p k m A) :
      IsInvertibleIdeal (canonicalIdeal d p k m A) ↔
        ¬ ((p : ℤ) ∣ 2 * A - d ∧ (p : ℤ) ^ (2 * k - m + 1) ∣ normEval d A)
  ```
  and the `m = 2k` case (`= (p^k)`, invertible). Only (⇒) uses the domain, so prove the
  two directions as separate lemmas: (⇐) must hold without `hd`, because G5's frozen
  statement carries no sign hypothesis.
- [ ] **G2** for `p ∣ f`: `p ∣ g(A) ⇒ p ∣ 2A − d`; so for `s = 2k − m ≥ 1` the criterion
  is `v_p(g(A)) = s`, well defined on classes mod `p^s`.
- [ ] **G3 invertible summation formula** (audited). The classes mod `p^s` with
  `p^(s+1) ∣ g(A)` are exactly the reductions of the roots mod `p^(s+1)`, `p` to one:
  ```lean
  theorem invertibleIdealCount_prime_pow_eq_sum [ConductorPrimeSetup d D f p] (m : ℕ) :
      (invertibleIdealCount d (p ^ m) : ℤ) =
        (if Even m then 1 else 0) +
          ∑ k ∈ Finset.Icc (m / 2 + 1) m,
            ((rootCountMod d (p ^ (2 * k - m)) : ℤ)
              - rootCountMod d (p ^ (2 * k - m + 1)) / p)
  ```
  (statement shape not frozen — a subtraction-free ℕ form is fine).
- [ ] **G4 the four sums** from the F2 table ⇒ ❄ `invertibleIdealCount_prime_pow_trivial`,
  `_ramified`, `_inert`, `_split`. Steps 4–6 of `proofs/cor-3-1-3.md` are this
  computation. The corrected regime falls out: for `p = 2`, `D` odd, the boundary
  `m = v` still lies in the telescoping block.
- [ ] **G5** ❄ `isInvertibleIdeal_of_coprime_conductor`, elementarily: split `I` into
  prime-power-index factors (WP-A's CRT decomposition), each is canonical (C5) and
  satisfies the criterion because `D` is fundamental (`ℓ² ∣ D` is impossible for odd `ℓ`;
  for `ℓ = 2` the residues of `D/4` mod 4 exclude it), then G0.

**Docs first:** replace Step 1 of `proofs/cor-3-1-3.md` by the R3 argument (keep the
3.2.7/3.2.8 derivation as a remark); in `proofs/infra-invertibility.md` add the criterion
as a numbered result and give Theorem 6 the elementary proof.
**Done when:** `InvertibleCount.lean` sorry-free and `isInvertibleIdeal_of_coprime_conductor`
proved. (`isInvertibleIdeal_iff_isLocallyPrincipal` moves to WP-D.)

### WP-E — Proposition 3.1.1 (S)

**Depends on:** WP-C. **Unblocks:** WP-H (closed forms at `p ∤ f`).

- [ ] **E1 root counts in the maximal order**, `D` fundamental, `i ≥ 1`:
  `(D/p) = 1 ⇒ 2`; `(D/p) = −1 ⇒ 0`; `(D/p) = 0 ⇒ 1` at `i = 1`, `0` for `i ≥ 2`.
  For `p ∤ D` the roots are simple (`g′(x)² ≡ D` at a root), so roots mod `p^(i+1)`
  biject with roots mod `p^i` — one Hensel step by hand, uniform in `p` including 2.
  For `p ∣ D`: `v_p(D) = 1` (odd `p`), or `D/4 ≡ 2, 3 (mod 4)` (`p = 2`), kills level 2.
- [ ] **E2 sums** ⇒ ❄ `maximalIdealCount_split`, `_inert`, `_ramified`.

**Docs first:** rewrite the proof in `proofs/prop-3-1-1.md` to R2; keep the thesis's
unique-factorization proof as a remark, noting it needs `D ≠ 1`.
**Done when:** `MaximalCase.lean` sorry-free.

### WP-H — Glue: counts for arbitrary norm `n` (S–M)

**Depends on:** WP-C, G0. **Unblocks:** WP-L, WP-M.

- [ ] **H1** ❄ `idealCount_eq_prod_primeFactors` from WP-A's `idealCount_multiplicative`
  via `Nat.multiplicative_factorization`.
- [ ] **H2** ❄ `invertibleIdealCount_eq_prod_primeFactors`: expose WP-A's private CRT
  `Equiv` (`Index/Basic.lean`) and restrict it to invertible ideals with G0.
- [ ] **H3** ❄ `idealCount_eq_of_coprime_conductor` (R4):
  ```lean
  theorem rootCountMod_eq_of_coprime_conductor {D : ℤ} {f : ℕ}
      (hdf : d = D * (f : ℤ) ^ 2) {N : ℕ} (hN : 0 < N) (hcop : N.Coprime f) :
      rootCountMod d N = rootCountMod D N
  ```
  then H1 on both sides and the general-prime summation formula.
- [ ] **H4** (was WP-0's promise) the bridge `idealCountBrute = idealCount`, making the
  harness a theorem rather than an oracle. Optional for M2.

**Docs first:** replace Part 2 of `proofs/infra-glue.md` by the root bijection.
**Done when:** `Glue.lean` sorry-free.

### WP-D — Localization suite (Lemmas 3.2.2, 3.2.7, 3.2.8) (M) — off critical path

**Depends on:** WP-A2, WP-C. **Unblocks:** nothing before M3; completes thesis coverage.

- [ ] **D1** Lemma 3.2.2 ⇒ ❄ `isUnit_algebraMap_atPrime_iff_not_dvd_norm`,
  ❄ `exists_int_denominator`. `conj P` is a prime over `p`, so `conj P = P`; hence
  `z ∉ P ⇒ z·conj z = N(z) ∉ P ⇒ p ∤ N(z)`; and `1/s = conj s / N(s)`.
- [ ] **D2** Lemma 3.2.7 ⇒ ❄ `comap_map_span_tau_sub_eq_canonicalIdeal`. The canonical
  ideal `I = (p^(r+ν), p^r(τ − a))` is primary with radical `P`
  (`isPrimary_of_idealIndex_prime_pow` + C2), so it is its own contraction; and
  `p^(r+ν)·u = p^r(τ − a)·(conj τ − a)` with `u ∉ P`.
- [ ] **D3** Lemma 3.2.8 ⇒ ❄ `map_span_tau_sub_eq_iff`, from D2 and C4.
- [ ] **D4** ❄ `isInvertibleIdeal_iff_isLocallyPrincipal`. (⇒): the localization is a
  local domain, so its class group is trivial (`ClassGroup.equivPic` + the Picard
  instance) and `ClassGroup.isPrincipal_of_isUnit_coeIdeal` applies. (⇐): local-to-global
  for `I·(𝒪 : I) = 𝒪`. **The one frozen statement that needs non-elementary Mathlib API —
  the main schedule risk; see §8.**
- [ ] **D5** (optional guardrail) `𝒪_P` is not a DVR for `p ∣ f`.

**Docs first:** shorten the proofs in `proofs/lem-3-2-2.md`, `lem-3-2-7.md`,
`lem-3-2-8.md` to the arguments above.
**Done when:** `Localization/*` and `Index/Invertible.lean` sorry-free.

### WP-I — Chapter 2 statement layer (L)

Unchanged in scope (state GZ 2.2.1, Dorman 2.3.1, LV 2.4.1/2.4.2, Conj 2.4.3 over
quarantined axioms; prove Cor 2.2.2 conditionally), with two updates:

- ERRATA E7 is partly resolved: the thesis PDF **renders** correctly; only its extracted
  text layer is damaged. The thesis's own Chapter 2 statements are transcribed in
  ERRATA E7 from the rendered pages. What still needs `papers/` is checking those
  transcriptions against GZ85, Dor88 and LV15b — E7 lists the places that look suspect.
- `A(N)` is stated against the frozen `IsInvertibleIdeal`; with R3 that interface no
  longer waits on localization.

### WP-J, WP-K, WP-L, WP-M

Unchanged; see PLAN §7 Phase 3–4. Notes from the pin check: the modular discriminant and
`UpperHalfPlane.qExpansion` named in PLAN are not on `v4.28.0` (WP-J needs a pin bump
first); WP-K still needs the embedding `𝒪_d ↪ 𝒪_D`, which R4 lets M2 skip.

## 7. Do not polish yet

Out of bounds until M2 is reached:

- Upstreaming prep for `ForMathlib/Data/ZMod/SqrtCard.lean` (and no automated upstream
  PRs ever — AGENTS §6).
- The `SingularModuli/` rename and layout migration sketched in PLAN §9.
- De-densifying the merged WP-A/WP-B proofs.
- Blueprint site/PDF styling and the proof-map layout.
- Generalizations beyond R1: composite-index normal forms, non-monogenic orders, real
  quadratic fields as a feature.
- A Lean-side closed-form grid in `Harness/` (the Python audit covers it for now).
- WP-I onward, except transcription checks once `papers/` is available.

## 8. Risks, ranked

1. **C6 plumbing** (WP-C). Mathematically trivial, Lean-fiddly: `ZMod` lifts, the
   modulus-1 corner, cardinality of a sigma type. *Mitigation:* prove C1–C5 over ℤ first;
   isolate C6 in its own file; fall back to an injection + surjection count if the
   `Equiv` fights back.
2. **D4 invertible ⟺ locally principal.** Needs fractional-ideal API outside the Dedekind
   setting. *Mitigation:* it is off the critical path (R3); if it stalls, it is the one
   place a statement change might be proposed (e.g. restrict to ideals of finite index).
3. **F0/F2 two-adic bookkeeping.** This is where the thesis went wrong. *Mitigation:* the
   table is audited line by line; add regression rows before proving.
4. **ERRATA not yet author-confirmed.** *Mitigation:* three independent enumerations
   agree; the audit script is in the repo for the author to run.
5. **ℕ-subtraction in frozen statements.** Audited on the grid with truncating
   semantics; keep the regime hypotheses in scope when unfolding.

## 9. Open decisions for the driver

| # | Decision | Recommendation |
|---|----------|----------------|
| O1 | Sign off R1–R5 (prose proofs of 3.2.4(iv), 3.1.1, 3.1.3 Step 1, infra-invertibility Thm 6, infra-glue Part 2, 3.2.7, 3.2.8 change) | Accept: fewer dependencies, no frozen statement touched |
| O2 | Generalize Lemma 3.2.2 to "`P` is the unique prime over `p`" (the thesis states it for every non-split prime; the frozen form covers `p ∣ f` only) | Defer to WP-D; statement change, needs sign-off |
| O3 | Drop the unused `hd : IsDiscriminant d` from the two `Glue.lean` multiplicativity statements | Cosmetic; leave frozen |
| O4 | Author confirmation of ERRATA E1–E5 | Needed before the blueprint is called ground truth |
| O5 | Source papers in `papers/` for WP-I | Needed for E7 |
| O6 | GitHub mirror hygiene: stale open PRs and issues from the pre-WP numbering, old `fleet/scan-*` branches | Close/delete after review |

## 10. Assignment sheet

| WP | Milestone | Size | Can start | Blocked by |
|----|-----------|------|-----------|------------|
| WP-A2 | M1 | S | now | — |
| WP-C | M1 | M | after WP-A2 | WP-A2 |
| F1–F2 | M2 | M | now (Mathlib + WP-B only) | — |
| WP-F | M2 | M | after WP-C + F2 | WP-C, F1–F2 |
| WP-G | M2 | M | G0–G1 after WP-A2 + C1–C4 | WP-A2, WP-C, F1–F2 |
| WP-E | M1 | S | after WP-C | WP-C |
| WP-H | M2 | S–M | H1 now; H3 after WP-C; H2 after G0 | WP-C, G0 |
| WP-D | M1 | M | after WP-C | WP-A2, WP-C |
| WP-I | M3 | L | transcription check when `papers/` exists | WP-G interface |
| WP-J | stretch | L | after a pin bump | — |
| WP-K | M4 | L | after M2 | WP-G |
| WP-L | M4 | XL | after WP-H + WP-I | WP-H, WP-I |
| WP-M | M4 | S | after WP-H | WP-H |

Two packages can start today in parallel: **WP-A2** and **F1–F2**.
