#!/usr/bin/env python3
"""Check the computable Hilbert symbol against a search for zeros.

`hilbert_sym` is a port of the Lean function `QuadraticOrder.hilbertSym`
(`singular_moduli/QuadraticOrder/Extensions/GlobalFormula.lean`). Theorem 1 of
`proofs/thm-local-pair.md` says that `hilbert_sym(p, a, b) == 1` exactly when
z^2 = a x^2 + b y^2 has a nonzero solution in Z_p. Here that is compared with the
existence of a primitive solution modulo p^N, N = v_p(a) + v_p(b) + 3 (+ 5 for p = 2).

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
    return prime_val(p, abs(a)) + prime_val(p, abs(b)) + (5 if p == 2 else 3)


def has_primitive_zero(p: int, a: int, b: int) -> bool:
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
    count = 0
    for p, bound in ((2, 9), (3, 13), (5, 8), (7, 8)):
        for a in range(-bound, bound + 1):
            for b in range(-bound, bound + 1):
                if a == 0 or b == 0 or p ** precision(p, a, b) > 600:
                    continue
                count += 1
                if (hilbert_sym(p, a, b) == 1) != has_primitive_zero(p, a, b):
                    bad.append((p, a, b))
    print(f"audit_hilbert_symbol: {count} pairs checked, {len(bad)} disagreements")
    for row in bad[:20]:
        print("  disagreement at (p, a, b) =", row)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
