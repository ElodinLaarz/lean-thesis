#!/usr/bin/env python3
"""Independent brute-force audit of the frozen Chapter 3 statements.

This script is NOT part of the proof development.  It is an oracle, written
independently of `singular_moduli/QuadraticOrder/Harness/Enumerate.lean`, that
checks every frozen counting statement (and every structural claim the work
plan routes proofs through) against explicit enumeration on a grid of
discriminants.  Run it with no arguments:

    python3 scripts/audit_counts.py            # default grid (~1 min)
    python3 scripts/audit_counts.py --quick    # small grid (~5 s)

Exit status is 0 iff every check passes.  The checks are labelled with the
Lean declaration (or WORKPLAN route claim) they mirror; see WORKPLAN.md
"Statement audit" for how the results are used.

Conventions (identical to `proofs/notation.md`):
  O_d = Z[tau], tau^2 = d*tau - q, q = (d^2 - d)/4, g(x) = x^2 - d*x + q.
  An element x + y*tau is the vector (x, y).  A finite-index sublattice of Z^2
  has a unique Hermite basis (a, 0), (b, c) with a, c > 0, 0 <= b < a, and
  index a*c.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from functools import lru_cache
from math import gcd

# --------------------------------------------------------------------------
# Elementary arithmetic
# --------------------------------------------------------------------------


def vp(n: int, p: int) -> int:
    """p-adic valuation of a nonzero integer."""
    assert n != 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def squarefree(n: int) -> bool:
    n = abs(n)
    if n == 0:
        return False
    i = 2
    while i * i <= n:
        if n % (i * i) == 0:
            return False
        i += 1
    return True


def is_fundamental(D: int) -> bool:
    """Mirror of `IsFundamentalDiscriminant` (Defs/Setup.lean)."""
    if D % 4 == 1 and squarefree(D):
        return True
    return D % 4 == 0 and squarefree(D // 4) and (D // 4) % 4 in (2, 3)


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def kronecker_at_prime(D: int, p: int) -> int:
    """Mirror of `kroneckerAtPrime` (Defs/Setup.lean)."""
    if p == 2:
        return 1 if D % 8 == 1 else (-1 if D % 8 == 5 else 0)
    return legendre(D, p)


def val_d4(d: int, p: int) -> int:
    """Mirror of `valD4`, including the truncated natural subtraction."""
    return max(vp(d, 2) - 2, 0) if p == 2 else vp(d, p)


def eps_even(m: int) -> int:
    return 1 if m % 2 == 0 else 0


def geom(p: int, n: int) -> int:
    """sum_{i < n} p^i  (the Lean `Finset.range n` sum)."""
    return sum(p**i for i in range(n))


def nat_sub(a: int, b: int) -> int:
    return max(a - b, 0)


# --------------------------------------------------------------------------
# The order and its ideals, by brute force
# --------------------------------------------------------------------------


def qterm(d: int) -> int:
    return (d * d - d) // 4


def g(d: int, A: int) -> int:
    return A * A - d * A + qterm(d)


def mul(d: int, v: tuple[int, int], w: tuple[int, int]) -> tuple[int, int]:
    q = qterm(d)
    return (v[0] * w[0] - q * v[1] * w[1], v[0] * w[1] + v[1] * w[0] + d * v[1] * w[1])


def conj(d: int, v: tuple[int, int]) -> tuple[int, int]:
    # conj(tau) = d - tau
    return (v[0] + d * v[1], -v[1])


def norm(d: int, v: tuple[int, int]) -> int:
    return mul(d, v, conj(d, v))[0]


def hnf(vectors: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Hermite basis (a, b, c) of the lattice spanned by `vectors` (rank 2)."""
    cur = (0, 0)  # the vector carrying the tau-coordinate
    consts: list[int] = []
    for u in vectors:
        v, w = cur, u
        while w[1] != 0:
            t = v[1] // w[1]
            v, w = w, (v[0] - t * w[0], v[1] - t * w[1])
        cur = v
        consts.append(w[0])
    a = 0
    for x in consts:
        a = gcd(a, abs(x))
    b, c = cur
    if c < 0:
        b, c = -b, -c
    assert a > 0 and c > 0, "lattice is not of full rank"
    return (a, b % a, c)


def mem(h: tuple[int, int, int], v: tuple[int, int]) -> bool:
    a, b, c = h
    return v[1] % c == 0 and (v[0] - (v[1] // c) * b) % a == 0


def is_ideal(d: int, h: tuple[int, int, int]) -> bool:
    a, b, c = h
    tau = (0, 1)
    return mem(h, mul(d, tau, (a, 0))) and mem(h, mul(d, tau, (b, c)))


@lru_cache(maxsize=None)
def ideals(d: int, n: int) -> tuple[tuple[int, int, int], ...]:
    """All ideals of index n in O_d, as Hermite triples.  Pure brute force:
    every Hermite triple of index n is tested for closure under tau."""
    out = []
    for a in range(1, n + 1):
        if n % a:
            continue
        c = n // a
        for b in range(a):
            if is_ideal(d, (a, b, c)):
                out.append((a, b, c))
    return tuple(out)


def ideal_span(d: int, gens: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Hermite basis of the IDEAL generated by `gens`."""
    tau = (0, 1)
    return hnf(gens + [mul(d, tau, x) for x in gens])


def invertible_by_product(d: int, h: tuple[int, int, int]) -> bool:
    """I invertible  iff  I * conj(I) = N(I) * O   (method 1)."""
    a, b, c = h
    n = a * c
    basis = [(a, 0), (b, c)]
    prods = [mul(d, x, conj(d, y)) for x in basis for y in basis]
    return ideal_span(d, prods) == (n, 0, n)


def invertible_by_primitivity(d: int, h: tuple[int, int, int]) -> bool:
    """I = c * (a', tau - A) invertible iff gcd(a', 2A - d, g(A)/a') = 1
    (method 2: primitivity of the associated binary quadratic form)."""
    a, b, c = h
    assert a % c == 0 and b % c == 0
    a1, A = a // c, -(b // c)
    assert g(d, A) % a1 == 0
    return gcd(gcd(a1, 2 * A - d), g(d, A) // a1) == 1


def invertible_by_multiplier(d: int, h: tuple[int, int, int]) -> bool:
    """Fraction-free multiplier-ring test (method 3): I is NOT invertible iff
    some beta outside e*O has beta*I inside e*I, for a prime e | index.  It
    suffices to test beta in a transversal of O / e*O."""
    a, b, c = h
    n = a * c
    basis = [(a, 0), (b, c)]
    primes = [e for e in range(2, n + 1) if n % e == 0 and is_prime(e)]
    for e in primes:
        eI = (a * e, (b * e) % (a * e), c * e)
        for x in range(e):
            for y in range(e):
                if (x, y) == (0, 0):
                    continue
                if all(mem(eI, mul(d, (x, y), v)) for v in basis):
                    return False
    return True


@lru_cache(maxsize=None)
def ideal_count(d: int, n: int) -> int:
    return len(ideals(d, n))


@lru_cache(maxsize=None)
def invertible_count(d: int, n: int) -> int:
    return sum(1 for h in ideals(d, n) if invertible_by_product(d, h))


@lru_cache(maxsize=None)
def root_count(d: int, N: int) -> int:
    """Mirror of `rootCountMod`: #{A mod N : g(A) = 0 mod N}."""
    return sum(1 for A in range(N) if g(d, A) % N == 0)


@lru_cache(maxsize=None)
def primitive_root_count(d: int, p: int, i: int) -> int:
    """#{A mod p^i : p^i | g(A), and (p does not divide g'(A) or
    p^(i+1) does not divide g(A))}.  For i = 0 this is 1.  The predicate is
    well defined on residues mod p^i (i >= 1)."""
    if i == 0:
        return 1
    N = p**i
    cnt = 0
    for A in range(N):
        if g(d, A) % N:
            continue
        if (2 * A - d) % p != 0 or g(d, A) % (N * p) != 0:
            cnt += 1
    return cnt


# --------------------------------------------------------------------------
# Mirrors of the frozen closed forms
# --------------------------------------------------------------------------


def total_formula(d: int, D: int, f: int, p: int, m: int) -> int:
    """IdealCount.lean: the four `idealCount_prime_pow_*` statements."""
    w, v, K, e = vp(f, p), val_d4(d, p), kronecker_at_prime(D, p), eps_even(m)
    if m <= v:
        return geom(p, m // 2 + 1)
    if K == 0:
        return geom(p, w + 1)
    if K == -1:
        return geom(p, w + e)
    return geom(p, w + e) + p**w * nat_sub(nat_sub(m + 1, 2 * w), e)


def invertible_formula(d: int, D: int, f: int, p: int, m: int) -> list[int]:
    """InvertibleCount.lean: the four `invertibleIdealCount_prime_pow_*`
    statements.  Returns the value asserted by EVERY statement whose
    hypotheses hold (the regimes must cover each case exactly once)."""
    w, v, K = vp(f, p), val_d4(d, p), kronecker_at_prime(D, p)
    out = []
    if m < v or (m == v and v == nat_sub(2 * w, 2)):
        out.append(p ** (m // 2) if m % 2 == 0 else 0)
    if v < m or (m == v and 2 * w <= v):
        if K == 0:
            out.append(p**w)
        elif K == -1:
            out.append(p**w + p ** nat_sub(w, 1) if m % 2 == 0 else 0)
        else:
            out.append((p**w - p ** nat_sub(w, 1)) * nat_sub(m + 1, 2 * w))
    return out


def maximal_formula(D: int, p: int, m: int) -> int:
    """MaximalCase.lean: Proposition 3.1.1."""
    K = kronecker_at_prime(D, p)
    if K == 1:
        return m + 1
    if K == -1:
        return 1 if m % 2 == 0 else 0
    return 1


def root_table(d: int, D: int, f: int, p: int, i: int) -> int:
    """The closed form for rootCountMod d (p^i), p | f, that WP-F must prove
    (WORKPLAN "root-count table").  v = valD4, w = v_p(f)."""
    w, v = vp(f, p), val_d4(d, p)
    if i <= v:
        return p ** (i // 2)
    if v % 2 == 1:  # p | D with odd residual valuation: no roots beyond v
        return 0
    r, j = v // 2, i - v  # g ~ x^2 - p^(2r) u, u a p-adic unit; j = residual exponent
    if p != 2:
        return 2 * p**r if kronecker_at_prime(D, p) == 1 else 0
    # p = 2: u = D (D odd) or D/4 (D = 4 mod 8), times an odd square
    u = (D if D % 2 else D // 4) % 8
    if j == 1:
        return 2**r
    if j == 2:
        return 2 ** (r + 1) if u % 4 == 1 else 0
    return 2 ** (r + 2) if u == 1 else 0


# The thesis's ORIGINAL statements, to reproduce the errata.


def thesis_total(d: int, D: int, f: int, p: int, m: int) -> int | None:
    w, e, K = vp(f, p), eps_even(m), kronecker_at_prime(D, p)
    v = val_d4(d, p)
    if v >= m:
        return geom(p, m // 2 + 1)
    if p != 2:
        if K == 0:
            return geom(p, w + 1)
        if K == -1:
            return geom(p, w + e)
        return geom(p, w + e) + p**w * (m + 1 - 2 * w - e)
    if D % 8 == 0:
        return 2 ** (w + 1) - 1
    if D % 8 == 4:
        return 2 ** (w + e) - 1
    if K == -1:
        return 2 ** (w - 1 + e) - 1 if w != 1 else 2 ** (1 + e) - 1
    return 2 ** (w + e) - 1 + 2**w * (m + 1 - 2 * w - e)


def thesis_invertible(d: int, D: int, f: int, p: int, m: int) -> int | None:
    w, K, v = vp(f, p), kronecker_at_prime(D, p), val_d4(d, p)
    if v > m:
        return p ** (m // 2) if m % 2 == 0 else 0
    if K == 0:
        return p**w
    if K == -1:
        return p**w + p ** (w - 1) if m % 2 == 0 else None  # odd m not displayed
    return (p**w - p ** (w - 1)) * (m + 1 - 2 * w)


# --------------------------------------------------------------------------
# The audit
# --------------------------------------------------------------------------


class Audit:
    def __init__(self) -> None:
        self.passed: dict[str, int] = defaultdict(int)
        self.failed: dict[str, list[str]] = defaultdict(list)

    def check(self, label: str, ok: bool, witness: str) -> None:
        if ok:
            self.passed[label] += 1
        else:
            self.failed[label].append(witness)

    def report(self) -> bool:
        labels = sorted(set(self.passed) | set(self.failed))
        width = max(len(x) for x in labels)
        for label in labels:
            bad = self.failed.get(label, [])
            status = "ok  " if not bad else "FAIL"
            print(f"{status} {label:<{width}}  {self.passed[label]:>7} passed, {len(bad)} failed")
            for wit in bad[:5]:
                print(f"       counterexample: {wit}")
        return not self.failed


def main() -> int:
    quick = "--quick" in sys.argv
    max_absD = 40 if quick else 120
    max_f = 9 if quick else 18
    max_index = 600 if quick else 4200
    primes = [p for p in range(2, 14) if is_prime(p)]

    fundamentals = [D for D in range(-max_absD, 0) if is_fundamental(D)]
    # Proposition 3.1.1 and the conductor-transfer statements are frozen WITHOUT
    # a sign hypothesis, so they are also audited for positive fundamental D,
    # including the degenerate D = 1 (where O_D = Z x Z is not a domain).
    positive_fundamentals = [D for D in range(1, max_absD // 2) if is_fundamental(D)]
    audit = Audit()
    thesis_bad_total: list[str] = []
    thesis_bad_inv: list[str] = []

    # ---- A. statements under ConductorPrimeSetup (p | f) -------------------
    for D in fundamentals:
        for f in range(2, max_f + 1):
            d = D * f * f
            for p in primes:
                if f % p:
                    continue
                w, v = vp(f, p), val_d4(d, p)
                m = 0
                while p**m <= max_index:
                    tag = f"d={d} (D={D}, f={f}) p={p} m={m}"
                    n = p**m
                    brute = ideal_count(d, n)
                    inv = invertible_count(d, n)

                    audit.check("IdealCount.lean  idealCount_prime_pow_{of_le,ramified,inert,split}",
                                brute == total_formula(d, D, f, p, m),
                                f"{tag}: brute {brute}, formula {total_formula(d, D, f, p, m)}")

                    claims = invertible_formula(d, D, f, p, m)
                    audit.check("InvertibleCount.lean  regimes cover each case exactly once",
                                len(claims) == 1, f"{tag}: {len(claims)} statements apply")
                    audit.check("InvertibleCount.lean  invertibleIdealCount_prime_pow_*",
                                all(c == inv for c in claims),
                                f"{tag}: brute {inv}, formulas {claims}")

                    # the thesis as printed (for the errata record)
                    if thesis_total(d, D, f, p, m) != brute:
                        thesis_bad_total.append(f"{tag}: actual {brute}, thesis {thesis_total(d, D, f, p, m)}")
                    ti = thesis_invertible(d, D, f, p, m)
                    if ti is not None and ti != inv:
                        thesis_bad_inv.append(f"{tag}: actual {inv}, thesis {ti}")

                    # WP-F root-count table and the invertible summation route
                    for i in range(m % 2, m + 1, 2):
                        audit.check("route  rootCountMod d (p^i) closed form (WP-F root-count table)",
                                    root_count(d, p**i) == root_table(d, D, f, p, i),
                                    f"{tag} i={i}: brute {root_count(d, p**i)}, table {root_table(d, D, f, p, i)}")
                        if i >= 1 and p ** (i + 1) <= max_index * p:
                            audit.check("route  primitive roots = R(i) - R(i+1)/p  when p | f",
                                        primitive_root_count(d, p, i)
                                        == root_count(d, p**i) - root_count(d, p ** (i + 1)) // p
                                        and root_count(d, p ** (i + 1)) % p == 0,
                                        f"{tag} i={i}")

                    # Lemma 3.2.2: P unique over p; unit criterion via the norm
                    if m == 1:
                        audit.check("Prime/ConductorPrime  unique prime over p | f",
                                    brute == 1, f"{tag}: {brute} ideals of index p")
                        P = ideals(d, p)[0]
                        ok = all(mem(P, (x, y)) == (norm(d, (x, y)) % p == 0)
                                 for x in range(p) for y in range(p))
                        audit.check("Localization/Basic  isUnit_algebraMap_atPrime_iff_not_dvd_norm",
                                    ok, tag)
                    m += 1

                # Lemmas 3.2.7 / 3.2.8 (contraction form), small parameters
                for r in range(0, 2):
                    data = {}
                    for a in range(-p * p, p * p + 1):
                        nu = vp(g(d, a), p)
                        if p ** (2 * r + nu) > max_index:
                            continue
                        x = (-a * p**r, p**r)  # p^r (tau - a)
                        big = p ** (2 * r + nu)
                        contraction = ideal_span(d, [x, (big, 0)])  # p-primary part of (x)
                        canonical = ideal_span(d, [(p ** (r + nu), 0), x])
                        audit.check("Localization/PrincipalMin  comap_map_span_tau_sub_eq_canonicalIdeal",
                                    contraction == canonical and canonical[0] * canonical[2] == big,
                                    f"d={d} p={p} r={r} a={a}")
                        data[a] = (nu, contraction)
                    for a1, (nu1, c1) in data.items():
                        for a2, (nu2, c2) in data.items():
                            lhs = c1 == c2
                            rhs = nu1 == nu2 and (a1 - a2) % p**nu1 == 0
                            audit.check("Localization/PrincipalEq  map_span_tau_sub_eq_iff",
                                        lhs == rhs, f"d={d} p={p} r={r} alpha={a1} beta={a2}")

    # ---- B. structural claims for EVERY prime and every d ------------------
    all_d = [D * f * f for D in fundamentals for f in range(1, max_f + 1)]
    all_d += list(range(-23, 24))  # includes non-discriminants: O_d is defined for all d
    for d in sorted(set(all_d)):
        for p in primes:
            m = 0
            while p**m <= max_index // 4:
                n = p**m
                tag = f"d={d} p={p} m={m}"
                lo = (m + 1) // 2
                rhs = sum(root_count(d, p ** (2 * k - m)) for k in range(lo, m + 1))
                audit.check("CanonicalForm/Bijection  summation formula, ANY prime p, ANY d",
                            ideal_count(d, n) == rhs, f"{tag}: brute {ideal_count(d, n)}, sum {rhs}")
                for h in ideals(d, n):
                    a, b, c = h
                    k = vp(a, p) if a > 1 else 0
                    ok_shape = a == p**k and c == p ** (m - k) and 2 * k >= m
                    A = -(b // c) if ok_shape and b % c == 0 else None
                    ok = (A is not None and g(d, A) % p ** (2 * k - m) == 0
                          and ideal_span(d, [(p**k, 0), (-A * c, c)]) == h)
                    audit.check("CanonicalForm/Bijection  exists_canonicalIdeal_eq, ANY prime p",
                                ok, f"{tag} ideal {h}")
                    i1, i2 = invertible_by_product(d, h), invertible_by_primitivity(d, h)
                    audit.check("route  invertible  <=>  gcd(a', 2A - d, g(A)/a') = 1",
                                i1 == i2, f"{tag} ideal {h}: product {i1}, primitivity {i2}")
                    if n <= 130:
                        audit.check("route  invertible  <=>  no beta outside eO with beta*I in e*I",
                                    i1 == invertible_by_multiplier(d, h), f"{tag} ideal {h}")
                inv_rhs = sum(primitive_root_count(d, p, 2 * k - m) for k in range(lo, m + 1))
                audit.check("route  invertible summation formula, ANY prime p",
                            invertible_count(d, n) == inv_rhs,
                            f"{tag}: brute {invertible_count(d, n)}, sum {inv_rhs}")
                m += 1

    # ---- C. maximal order, glue --------------------------------------------
    for D in fundamentals + positive_fundamentals:
        for p in primes:
            m = 0
            while p**m <= max_index // 4:
                audit.check("MaximalCase.lean  maximalIdealCount_{split,inert,ramified}",
                            ideal_count(D, p**m) == maximal_formula(D, p, m),
                            f"D={D} p={p} m={m}: brute {ideal_count(D, p**m)}")
                audit.check("MaximalCase  every ideal of the maximal order is invertible",
                            invertible_count(D, p**m) == ideal_count(D, p**m), f"D={D} p={p} m={m}")
                m += 1

    glue_n = range(1, 61 if quick else 181)
    for D in fundamentals[:: (3 if quick else 1)]:
        for f in range(1, min(max_f, 10) + 1):
            d = D * f * f
            for n in glue_n:
                tag = f"d={d} (D={D}, f={f}) n={n}"
                fac = [(q, vp(n, q)) for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
                prod_t = prod_i = 1
                for q, e in fac:
                    prod_t *= ideal_count(d, q**e)
                    prod_i *= invertible_count(d, q**e)
                audit.check("Glue.lean  idealCount_eq_prod_primeFactors",
                            ideal_count(d, n) == prod_t, tag)
                audit.check("Glue.lean  invertibleIdealCount_eq_prod_primeFactors",
                            invertible_count(d, n) == prod_i, tag)
                gen = sum(root_count(d, n // (c * c)) for c in range(1, n + 1) if n % (c * c) == 0)
                audit.check("route  idealCount d n = sum_{c^2 | n} rootCountMod d (n/c^2)",
                            ideal_count(d, n) == gen, tag)
                if gcd(n, f) == 1:
                    audit.check("Glue.lean  idealCount_eq_of_coprime_conductor",
                                ideal_count(d, n) == ideal_count(D, n), tag)
                    audit.check("route  rootCountMod d N = rootCountMod D N  for gcd(N, f) = 1",
                                root_count(d, n) == root_count(D, n), tag)
                    audit.check("Index/Invertible  isInvertibleIdeal_of_coprime_conductor",
                                invertible_count(d, n) == ideal_count(d, n), tag)

    for D in positive_fundamentals:
        for f in range(1, min(max_f, 6) + 1):
            d = D * f * f
            for n in range(1, 41 if quick else 91):
                if gcd(n, f) != 1:
                    continue
                tag = f"d={d} (D={D} > 0, f={f}) n={n}"
                audit.check("Glue.lean  idealCount_eq_of_coprime_conductor",
                            ideal_count(d, n) == ideal_count(D, n), tag)
                audit.check("route  rootCountMod d N = rootCountMod D N  for gcd(N, f) = 1",
                            root_count(d, n) == root_count(D, n), tag)
                audit.check("Index/Invertible  isInvertibleIdeal_of_coprime_conductor",
                            invertible_count(d, n) == ideal_count(d, n), tag)

    ok = audit.report()

    print()
    print(f"Thesis as printed, Theorem 3.1.2: {len(thesis_bad_total)} grid points refuted")
    kinds = defaultdict(int)
    for s in thesis_bad_total:
        D = int(s.split("D=")[1].split(",")[0])
        p = int(s.split(" p=")[1].split(" ")[0])
        kinds[(p, D % 8)] += 1
    for (p, r), cnt in sorted(kinds.items()):
        print(f"    p = {p}, D = {r} mod 8: {cnt}")
    for s in thesis_bad_total[:4]:
        print("    e.g.", s)
    print(f"Thesis as printed, Corollary 3.1.3: {len(thesis_bad_inv)} grid points refuted")
    kinds = defaultdict(int)
    for s in thesis_bad_inv:
        D = int(s.split("D=")[1].split(",")[0])
        p = int(s.split(" p=")[1].split(" ")[0])
        kinds[(p, D % 8)] += 1
    for (p, r), cnt in sorted(kinds.items()):
        print(f"    p = {p}, D = {r} mod 8: {cnt}")
    for s in thesis_bad_inv[:4]:
        print("    e.g.", s)
    print()
    print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
