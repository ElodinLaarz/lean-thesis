#!/usr/bin/env python3
"""Check the computable Hilbert symbol against a search for zeros.

`hilbert_sym` is a port of the Lean function `QuadraticOrder.hilbertSym`
(`singular_moduli/QuadraticOrder/Extensions/GlobalFormula.lean`). Theorem 1 of
`proofs/thm-local-pair.md` says that `hilbert_sym(p, a, b) == 1` exactly when
z^2 = a x^2 + b y^2 has a nonzero solution in Z_p. Here that is compared with the
existence of a primitive solution modulo p^N, where

    N = 2 max(v_p(a), v_p(b)) + 2 v_p(2) + 1.

This N decides the question. A nonzero solution in Z_p can be scaled to a primitive one,
which is a primitive solution modulo every power of p. Conversely let (x, y, z) be a
primitive solution modulo p^N of F = z^2 - a x^2 - b y^2. One coordinate is a unit, and
the partial derivative of F in that coordinate (2z, -2ax or -2by) has valuation
k <= max(v_p(a), v_p(b)) + v_p(2), so v_p(F) >= N > 2k and Hensel's lemma in that one
variable gives a root of F in Z_p with the same coordinate still a unit.

The search uses that the solutions are stable under scaling: a primitive solution has
a unit coordinate, which is scaled to 1. So only the three charts z = 1, x = 1, y = 1
are searched, each by intersecting two sets of residues; the cost is linear in p^N.
All pairs (a, b) in the box are checked, in particular those with p dividing a or b.

Usage: python3 scripts/audit_hilbert_symbol.py
"""

from __future__ import annotations

import sys


def prime_val(p: int, n: int) -> int:
    if p < 2 or n == 0:
        return 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def legendre_euler(p: int, a: int) -> int:
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, p // 2, p) == 1 else -1


def hilbert_sym(p: int, a: int, b: int) -> int:
    al = prime_val(p, abs(a))
    be = prime_val(p, abs(b))
    u = a // p**al
    v = b // p**be
    if p == 2:
        e = ((u - 1) // 2) * ((v - 1) // 2) + al * ((v * v - 1) // 8) + be * ((u * u - 1) // 8)
        return 1 if e % 2 == 0 else -1
    s = -1 if (al % 2 == 1 and be % 2 == 1 and p % 4 == 3) else 1
    s *= legendre_euler(p, v) if al % 2 == 1 else 1
    s *= legendre_euler(p, u) if be % 2 == 1 else 1
    return s


def precision(p: int, a: int, b: int) -> int:
    return 2 * max(prime_val(p, abs(a)), prime_val(p, abs(b))) + (3 if p == 2 else 1)


_SQUARES: dict[int, frozenset[int]] = {}


def squares(modulus: int) -> frozenset[int]:
    if modulus not in _SQUARES:
        _SQUARES[modulus] = frozenset(t * t % modulus for t in range(modulus))
    return _SQUARES[modulus]


def has_primitive_zero(p: int, a: int, b: int) -> bool:
    """Is there (x, y, z), not all divisible by p, with z^2 = a x^2 + b y^2 mod p^N?"""
    modulus = p ** precision(p, a, b)
    sq = squares(modulus)
    ax2 = {a * s % modulus for s in sq}
    by2 = {b * s % modulus for s in sq}
    # z = 1: a x^2 + b y^2 = 1.   x = 1: z^2 - b y^2 = a.   y = 1: z^2 - a x^2 = b.
    return (
        any((1 - s) % modulus in by2 for s in ax2)
        or any((s - a) % modulus in by2 for s in sq)
        or any((s - b) % modulus in ax2 for s in sq)
    )


def has_primitive_zero_brute(p: int, a: int, b: int) -> bool:
    """The same question by enumerating all triples; used to cross-check the charts."""
    modulus = p ** precision(p, a, b)
    roots: dict[int, list[int]] = {}
    for z in range(modulus):
        roots.setdefault(z * z % modulus, []).append(z)
    for x in range(modulus):
        for y in range(modulus):
            for z in roots.get((a * x * x + b * y * y) % modulus, ()):
                if x % p or y % p or z % p:
                    return True
    return False


def main() -> int:
    bad = []
    total = 0
    for p, bound in ((2, 40), (3, 40), (5, 40), (7, 50), (11, 30), (13, 30)):
        plus = minus = ramified = 0
        for a in range(-bound, bound + 1):
            for b in range(-bound, bound + 1):
                if a == 0 or b == 0:
                    continue
                sym = hilbert_sym(p, a, b)
                plus += sym == 1
                minus += sym == -1
                ramified += a % p == 0 or b % p == 0
                if (sym == 1) != has_primitive_zero(p, a, b):
                    bad.append((p, a, b))
        total += plus + minus
        print(
            f"  p = {p:2d}, |a|, |b| <= {bound}: {plus + minus} pairs, "
            f"{plus} with symbol +1, {minus} with symbol -1, {ramified} with p | ab"
        )
    # The chart search against plain enumeration, where enumeration is affordable.
    cross = 0
    for p, bound in ((2, 4), (3, 6), (5, 5), (7, 7)):
        for a in range(-bound, bound + 1):
            for b in range(-bound, bound + 1):
                if a == 0 or b == 0 or p ** precision(p, a, b) > 130:
                    continue
                cross += 1
                if has_primitive_zero(p, a, b) != has_primitive_zero_brute(p, a, b):
                    bad.append((p, a, b, "chart search != enumeration"))
    print(f"  chart search = enumeration on {cross} pairs with p^N <= 130")
    print(f"audit_hilbert_symbol: {total} pairs checked, {len(bad)} disagreements")
    for row in bad[:20]:
        print("  disagreement at", row)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
