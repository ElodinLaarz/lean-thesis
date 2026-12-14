#!/usr/bin/env python3
"""Numerical audit for Question 3.0.1 (thesis section 3.0) -- see proofs/q-3-0-1.md.

The claim under test.  For distinct discriminants d1, d2 of imaginary quadratic orders,
a prime l not dividing cond(d1), and m = (d1 d2 - x^2)/4 > 0:

    v_l(F(m)) = E_l(m) * prod_{p | m, p != l} N_p(m),                              (*)

where F is the Lauter-Viray function with J(d1,d2)^(8/(w1 w2)) = +- prod_x F(m_x),
E_l is the l-part of [LV15b, Thm 1.5], and the local factor N_p is the number of vertices
of the Bruhat-Tits tree of PGL_2(Q_p) at distance exactly w_i = v_p(cond(d_i)) from the
maximal-order locus A_i of Q_p[tau_i] (a vertex, an edge or a line according as p is
inert, ramified or split in Q(sqrt(d_i))).  The relative position of A_1 and A_2 depends
only on v_p(m), so N_p is an explicit function of

    (p; type_1, w_1; type_2, w_2; v_p(m)).

No hypothesis gcd(m, cond(d1)) = 1 is needed: that is the answer to Question 3.0.1.

Three independent computations are compared.

  Part L (pure Python).  The closed form `local_factor` against a direct enumeration:
      `tree_table` finds every maximal order of M_2(Q_p) containing Z_p[tau1, tau2] by
      breadth-first search over lattices in Q_p^2 (rational arithmetic, p-adic precision
      40 digits) and records, for each, the conductors of the two embedded orders.
  Part I (pure Python, odd p).  The same local factor as a weighted count of invertible
      ideals of O_{d1} in the normal form of Lemma 3.2.4 (proofs/q-3-0-1.md, Prop. D).
  Part E (pure Python).  Proposition E: the number of invertible ideals of norm p^m at a
      conductor prime, uniformly in p, against the enumerator of `audit_counts.py`.
  Part G (needs PARI through `cypari2`).  Summing (*) over x against the l-adic
      valuation of the resultant of the two Hilbert class polynomials, which is
      J(d1,d2) on the nose.  Every pair of discriminants up to the bound, every prime l.
  Part S.  The statements as printed in [LV15b] (and transcribed in ERRATA E7) are
      evaluated on the same data; see ERRATA E8-E10 for what this finds.
  Part U.  Theorem F of proofs/q-3-0-1.md: the factor at l with NO hypothesis on l or on
      the conductors (l may divide both, and l = 2 may ramify in both fields),

          v_l(F(m)) = I_l * prod_{p | m, p != l} N_p(m),

      where I_l is the intersection number of two divisors of quasi-canonical liftings,
      a second difference of Gross-Keating lengths, with the closed form `ell_factor`.
      Local part (pure Python): the closed form against the second difference, and the
      Gross-Keating invariants of Z_l + l^c1 O_1 + l^c2 O_2 (Lemma G) against a direct
      enumeration.  Global part (PARI): the sum over x against the resultants, for every
      pair and every prime up to the bound, and for the pairs with a common conductor
      prime up to a larger bound.

Usage:  python3 scripts/audit_singular_moduli.py            (bound 60, ~3 min)
        python3 scripts/audit_singular_moduli.py --quick    (bound 32, ~15 s)
        python3 scripts/audit_singular_moduli.py --bound 100
        python3 scripts/audit_singular_moduli.py --common-bound 1200   (Part U, longer)
        python3 scripts/audit_singular_moduli.py --local-only   (no PARI needed)
Exit status 0 iff every check passes.
"""
import argparse
import math
import sys
import time
from collections import Counter, deque
from fractions import Fraction as Fr
from functools import lru_cache

# --------------------------------------------------------------------------------------
# Elementary arithmetic
# --------------------------------------------------------------------------------------

def val(n, p):
    """p-adic valuation of a nonzero integer."""
    n = abs(int(n))
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def fval(q, p):
    """p-adic valuation of a rational number; a large sentinel for 0."""
    q = Fr(q)
    if q == 0:
        return 10**9
    return val(q.numerator, p) - val(q.denominator, p)


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def factor(n):
    n = abs(int(n))
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def kronecker(d, p):
    """Kronecker symbol (d/p) of a discriminant d at a prime p."""
    if p == 2:
        if d % 2 == 0:
            return 0
        return 1 if d % 8 == 1 else -1
    return legendre(d, p)


def hilbert(a, b, p):
    """Hilbert symbol (a, b)_p for nonzero integers a, b and a prime p."""
    va, vb = val(a, p), val(b, p)
    u, v = a // p**va, b // p**vb
    if p == 2:
        e = ((u - 1) // 2) * ((v - 1) // 2) + va * ((v * v - 1) // 8) + vb * ((u * u - 1) // 8)
        return 1 if e % 2 == 0 else -1
    r = 1
    if va % 2 and vb % 2 and p % 4 == 3:
        r = -r
    if va % 2:
        r *= legendre(v, p)
    if vb % 2:
        r *= legendre(u, p)
    return r


def is_disc(d):
    return d < 0 and d % 4 in (0, 1)


@lru_cache(maxsize=None)
def conductor(d):
    f = 1
    for p, e in factor(d).items():
        for k in range(e // 2, 0, -1):
            if (d // p**(2 * k)) % 4 in (0, 1):
                f *= p**k
                break
    return f


def units(d):
    return 6 if d == -3 else 4 if d == -4 else 2


def xs(d1, d2):
    """All x with x^2 < d1 d2 and x = d1 d2 (mod 2), both signs."""
    P = d1 * d2
    out = []
    x = P % 2
    while x * x < P:
        out.append(x)
        if x:
            out.append(-x)
        x += 2
    return sorted(out)


# --------------------------------------------------------------------------------------
# The local factor: closed form
# --------------------------------------------------------------------------------------

def local_type(d, p):
    """('V' | 'E' | 'L', w): p inert / ramified / split in Q(sqrt d), w = v_p(cond d)."""
    f = conductor(d)
    w = val(f, p) if f % p == 0 else 0
    D = d // p**(2 * w)
    return {1: 'L', -1: 'V', 0: 'E'}[kronecker(D, p)], w


def sphere(p, deg, h):
    """Vertices at height h >= 0 above a vertex y of a subtree Y in which y has degree
    `deg`, hanging off Y (their nearest point of Y is y)."""
    return 1 if h == 0 else (p + 1 - deg) * p**(h - 1)


DEG = {'V': 0, 'E': 1, 'L': 2}      # degree of a vertex of the locus inside the locus


def local_factor(p, T1, w1, T2, w2, mu):
    """N_p: the number of vertices at distance w1 from A_1 and w2 from A_2, where the
    loci A_i have types T_i and mu = v_p(m).  (proofs/q-3-0-1.md, Theorem B.)

    delta' = w1 + w2 + (e1 + e2)/2 - mu/2 is the distance between the loci, an edge-type
    locus being placed at the midpoint of its edge (e_i = 1 for type 'E')."""
    e1, e2 = int(T1 == 'E'), int(T2 == 'E')
    a1, a2 = DEG[T1], DEG[T2]
    twice_delta = 2 * (w1 + w2) + e1 + e2 - mu

    def side(T, w, t):
        # vertices hanging at height w off the points of a locus of type T that lie at
        # distance t >= 1 (inside the locus) from the point where the other locus attaches
        if t < 1:
            return 0
        if T == 'E':
            return p**w if t == 1 else 0
        if T == 'L':
            return 2 * sphere(p, 2, w)
        return 0

    if twice_delta > 0:                       # the loci are disjoint (as point sets)
        if mu % 2:
            return 0
        xi = mu // 2
        beta = w1 + w2 - xi                   # distance between the two vertex sets
        if beta < 0:
            return 0
        if beta == 0:                         # they touch in exactly one vertex
            total = sphere(p, a1 + a2, w1) if w1 == w2 else 0
            return total + side(T1, w1, w2 - w1) + side(T2, w2, w1 - w2)
        # A bridge of beta edges joins the loci.  Its vertex at distance i from A_1 carries
        # the solutions of height h with w1 - i = w2 - (beta - i) = h, i.e. h = xi/2.
        total = 0
        if xi % 2 == 0 and xi // 2 <= min(w1, w2):
            h = xi // 2
            if h < w1 and h < w2:
                total += sphere(p, 2, h)      # interior vertex of the bridge
            elif h == w1:
                total += sphere(p, 1 + a1, h) # the end of the bridge on A_1
            else:
                total += sphere(p, 1 + a2, h) # the end of the bridge on A_2
        # vertices hanging off the far parts of A_1 (height w1) and of A_2 (height w2)
        total += side(T1, w1, xi - 2 * w1) + side(T2, w2, xi - 2 * w2)
        return total

    # the loci meet.  Positions that do not exist get 0, as in Definition 1.
    if {T1, T2} == {'V', 'E'}:
        return 0
    n = mu - 2 * (w1 + w2)
    if {T1, T2} == {'V', 'L'} and n > 0:
        return 0                              # a vertex lies on a line only for n = 0
    if T1 == 'L' and T2 == 'L' and n == 0 and p == 2:
        return 0                              # two lines cannot cross in one vertex
    eq = (w1 == w2)
    if T1 == 'V' and T2 == 'V':
        return sphere(p, 0, w1) if eq else 0
    if T1 == 'E' and T2 == 'E':               # the same edge
        return 2 * p**w1 if eq else 0
    if T1 == 'L' and T2 == 'L':           # the lines share a segment of n edges
        if eq:
            if n == 0:
                return sphere(p, 4, w1)
            return (n - 1) * sphere(p, 2, w1) + 2 * sphere(p, 3, w1)
        return 2 * sphere(p, 2, min(w1, w2))
    # one point-like locus (vertex or edge) lying on a line
    Tp, wp, wl = (T1, w1, w2) if T2 == 'L' else (T2, w2, w1)
    npts = 1 if Tp == 'V' else 2
    if wp == wl:
        return npts * sphere(p, 2, wp)
    return 2 * sphere(p, 2, wl) if wp > wl else 0


def N_p(d1, d2, x, p):
    """The local factor at p for the triple (d1, d2, x); 0 if (d1, -m)_p = -1."""
    m = (d1 * d2 - x * x) // 4
    if hilbert(d1, -m, p) != 1:
        return 0
    T1, w1 = local_type(d1, p)
    T2, w2 = local_type(d2, p)
    return local_factor(p, T1, w1, T2, w2, val(m, p))


# --------------------------------------------------------------------------------------
# The local factor: direct enumeration in the Bruhat-Tits tree
# --------------------------------------------------------------------------------------

def sqrt_mod_p(u, p):
    u %= p
    if p == 2:
        return u
    if legendre(u, p) != 1:
        return None
    if p % 4 == 3:
        return pow(u, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    mm, c, t, r = s, pow(z, q, p), pow(u, q, p), pow(u, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (mm - i - 1), p)
        mm, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def padic_sqrt(c, p, prec):
    """A rational s with s^2 = c to relative p-adic precision `prec`; None if c is not a
    square in Q_p."""
    c = Fr(c)
    v = fval(c, p)
    if v % 2:
        return None
    u = c / Fr(p)**v
    mod = p**(prec + 3)
    ui = u.numerator * pow(u.denominator, -1, mod) % mod
    if p == 2:
        if ui % 8 != 1:
            return None
        r = 1
        for k in range(3, prec + 3):
            if (r * r - ui) % (1 << (k + 1)):
                r += 1 << (k - 1)
        return Fr(r) * Fr(2)**(v // 2)
    r = sqrt_mod_p(ui, p)
    if r is None:
        return None
    pk = p
    while pk < mod:
        pk = min(pk * pk, mod)
        r = (r - (r * r - ui) * pow(2 * r, -1, pk)) % pk
    return Fr(r) * Fr(p)**(v // 2)


def solve_norm(d1, m, p, prec):
    """Rational (s, t) with s^2 - d1 t^2 = -4m in Q_p to precision `prec`.  Exists exactly
    when the Hilbert symbol (d1, -m)_p is 1."""
    lim = 65 if p == 2 else (p * p + 1 if p < 12 else 2 * p)
    cands = [Fr(0)]
    for j in range(-6, val(4 * m, p) + 4):
        for i in range(1, lim):
            if i % p:
                cands.append(Fr(i) * Fr(p)**j)
    for t in cands:
        c = -4 * m + d1 * t * t
        if c != 0:
            s = padic_sqrt(c, p, prec)
            if s is not None:
                return s, t
    for s in cands:
        c = (s * s + 4 * m) / Fr(d1)
        if c != 0:
            t = padic_sqrt(c, p, prec)
            if t is not None:
                return s, t
    raise AssertionError(("norm equation not solved", d1, m, p))


def mat_mul(A, B):
    return [[A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
            [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]]]


def mat_inv(A):
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    return [[A[1][1] / det, -A[0][1] / det], [-A[1][0] / det, A[0][0] / det]]


def lattice(gens, p):
    """Canonical (key, basis) of the homothety class of the Z_p-lattice spanned by the
    given vectors of Q^2: a p-adic Hermite normal form."""
    gens = [(Fr(a), Fr(b)) for a, b in gens]
    P = min(gens, key=lambda g: fval(g[1], p))
    a = min(fval(g[0] - g[1] / P[1] * P[0], p) for g in gens)
    b = fval(P[1], p)
    c = P[0] * Fr(p)**b / P[1]
    vc = fval(c, p)
    if vc >= a:
        vc, r = None, 0
    else:
        c0 = c / Fr(p)**vc
        mod = p**(a - vc)
        r = c0.numerator * pow(c0.denominator, -1, mod) % mod
    e = min(a, b, vc if vc is not None else a)
    a, b = a - e, b - e
    if vc is not None:
        vc -= e
    cc = Fr(0) if vc is None else Fr(p)**vc * r
    return (a, b, vc, r), [[Fr(p)**a, cc], [Fr(0), Fr(p)**b]]


def stabilizes(T, g, p):
    C = mat_mul(mat_inv(g), mat_mul(T, g))
    return all(fval(C[i][j], p) >= 0 for i in range(2) for j in range(2))


@lru_cache(maxsize=None)
def tree_table(d1, d2, x, p, prec=40):
    """{(j1, j2): number of vertices v fixed by Z_p[tau1, tau2] at which the order
    End(v) cap Q_p[tau_i] has conductor exponent j_i}.  Empty if (d1, -m)_p = -1.

    Model: e1 = [[0, d1], [1, 0]], e2 = [[t, x - s], [(x + s)/d1, -t]] with
    s^2 - d1 t^2 = -4m, so that e_i^2 = d_i and e1 e2 + e2 e1 = 2x; tau_i = (d_i + e_i)/2.
    The fixed vertices form a finite subtree, found by breadth-first search from the
    lattice Z_p[tau1, tau2] . (1, 0)."""
    m = (d1 * d2 - x * x) // 4
    assert m != 0
    if hilbert(d1, -m, p) != 1:
        return ()
    s, t = solve_norm(d1, m, p, prec)
    one = [[Fr(1), Fr(0)], [Fr(0), Fr(1)]]
    E1 = [[Fr(0), Fr(d1)], [Fr(1), Fr(0)]]
    E2 = [[t, x - s], [(x + s) / d1, -t]]
    T1 = [[(d1 * one[i][j] + E1[i][j]) / 2 for j in range(2)] for i in range(2)]
    T2 = [[(d2 * one[i][j] + E2[i][j]) / 2 for j in range(2)] for i in range(2)]
    T12 = mat_mul(T1, T2)
    col = lambda A: (A[0][0], A[1][0])
    key0, g0 = lattice([(1, 0), col(T1), col(T2), col(T12)], p)
    assert stabilizes(T1, g0, p) and stabilizes(T2, g0, p), (d1, d2, x, p)

    def depth(T, g):
        # the largest j with (T - k)/p^j in End(g) for some integer k
        j = 0
        while True:
            for k in range(p):
                Tk = [[(T[a][b] - k * one[a][b]) / p for b in range(2)] for a in range(2)]
                if stabilizes(Tk, g, p):
                    T, j = Tk, j + 1
                    break
            else:
                return j

    seen = {key0: g0}
    queue = [g0]
    while queue:
        g = queue.pop()
        nbrs = [mat_mul(g, [[Fr(p), Fr(j)], [Fr(0), Fr(1)]]) for j in range(p)]
        nbrs.append(mat_mul(g, [[Fr(1), Fr(0)], [Fr(0), Fr(p)]]))
        for h in nbrs:
            k, hb = lattice([(h[0][0], h[1][0]), (h[0][1], h[1][1])], p)
            if k not in seen and stabilizes(T1, hb, p) and stabilizes(T2, hb, p):
                seen[k] = hb
                queue.append(hb)
                assert len(seen) < 500000
    w1, w2 = local_type(d1, p)[1], local_type(d2, p)[1]
    tab = Counter()
    for g in seen.values():
        tab[(w1 - depth(T1, g), w2 - depth(T2, g))] += 1
    return tuple(sorted(tab.items()))


def audit_local(primes, maxd, wmax, xmax):
    """Closed form vs enumeration.  The enumeration returns the whole table of conductor
    pairs (j1, j2) with j_i <= w_i; each entry is the local factor for the discriminants
    d_i p^(2(j_i - w_i)), so every entry is compared."""
    ok = bad = 0
    classes = set()
    first = []
    Ds = [d for d in range(-3, -maxd - 1, -1) if is_disc(d)]
    for p in primes:
        for d1 in Ds:
            for d2 in Ds:
                if d1 >= d2:
                    continue
                T1, w1 = local_type(d1, p)
                T2, w2 = local_type(d2, p)
                if w1 > wmax or w2 > wmax:
                    continue
                for x in range((d1 * d2) % 2, xmax, 2):
                    m = (d1 * d2 - x * x) // 4
                    if m == 0 or hilbert(d1, -m, p) != 1:
                        continue
                    tab = dict(tree_table(d1, d2, x, p))
                    mu = val(m, p)
                    classes.add((p, T1, w1, T2, w2, min(mu, 2 * (w1 + w2) + 3)))
                    for j1 in range(w1 + 1):
                        for j2 in range(w2 + 1):
                            # shrinking the conductors by p^(w_i - j_i) divides m by
                            # p^(2(w1 - j1) + 2(w2 - j2))
                            mu_j = mu - 2 * (w1 - j1) - 2 * (w2 - j2)
                            want = local_factor(p, T1, j1, T2, j2, mu_j) if mu_j >= 0 else 0
                            got = tab.get((j1, j2), 0)
                            if want == got:
                                ok += 1
                            else:
                                bad += 1
                                if len(first) < 5:
                                    first.append((p, d1, d2, x, (j1, j2), want, got))
    return ok, bad, len(classes), first


# --------------------------------------------------------------------------------------
# The local factor as a weighted count of invertible ideals of O_{d1} (odd p)
# --------------------------------------------------------------------------------------

def in_order(z, d1, p):
    """Is z = (a, b), meaning a + b sqrt(d1), in Z_p[tau1], tau1 = (d1 + sqrt d1)/2?"""
    a, b = z
    return fval(a - b * d1, p) >= 0 and fval(2 * b, p) >= 0


def ideal_form_factor(d1, d2, x, p, prec=30):
    """Proposition D for odd p.  Sum over the invertible ideals b = p^j (p^s, tau1 - A) of
    Z_p[tau1] of norm p^mu, mu = v_p(m) = 2j + s, and over signs sigma, of the indicator of
      (D0) -m / N(beta0) is a norm of a unit, beta0 = p^j (tau1 - A) (or p^j when s = 0);
           then beta = sigma e0 beta0, e0^2 = -m / N(beta0), is a generator of norm -m;
      (D1) beta = a  (mod sqrt(d1) O_p),            a  = (x + d2 sqrt(d1)) / 2;
      (D2) if p | cond(d2) and p | x:  beta != a' (mod p sqrt(d1) O_p),
                                                    a' = (x + (d2/p) sqrt(d1)) / 2.
    When p does not divide d1 the unit norms are all units and sqrt(d1) is a unit, so
    (D0), (D1) are empty, there is one sign, and (D2) says b is not inside p O."""
    assert p != 2
    m = (d1 * d2 - x * x) // 4
    mu = val(m, p)
    ramified_or_conductor = (d1 % p == 0)
    check_d2 = (conductor(d2) % p == 0 and x % p == 0)
    g = lambda A: A * A - d1 * A + (d1 * d1 - d1) // 4
    cands = [(mu // 2, 0, None)] if mu % 2 == 0 else []
    for s in range(1, mu + 1):
        if (mu - s) % 2:
            continue
        for A in range(p**s):
            if g(A) % p**s:
                continue
            # invertibility (WORKPLAN R3): not (p | 2A - d1 and p^(s+1) | g(A))
            if (2 * A - d1) % p == 0 and g(A) % p**(s + 1) == 0:
                continue
            while (2 * A - d1) % p and g(A) % p**(s + 1) == 0:
                A += p**s                   # simple root: representative with v_p(g(A)) = s
            cands.append(((mu - s) // 2, s, A))
    total = 0
    for j, s, A in cands:
        if not ramified_or_conductor:
            total += 0 if (check_d2 and j >= 1) else 1
            continue
        if s == 0:
            beta0, nrm = (Fr(p)**j, Fr(0)), Fr(p)**(2 * j)
        else:
            beta0, nrm = (Fr(p)**j * (Fr(d1, 2) - A), Fr(p)**j / 2), Fr(p)**(2 * j) * g(A)
        e0 = padic_sqrt(Fr(-m) / nrm, p, prec)
        if e0 is None:                      # (D0) fails: wrong local genus
            continue
        for sigma in (1, -1):
            b0, b1 = sigma * e0 * beta0[0], sigma * e0 * beta0[1]
            # (z0 + z1 sqrt d1) / (c sqrt d1) = z1/c + (z0 / (c d1)) sqrt d1
            if not in_order((b1 - Fr(d2, 2), (b0 - Fr(x, 2)) / d1), d1, p):
                continue                    # (D1)
            if check_d2 and in_order(((b1 - Fr(d2, 2 * p)) / p, (b0 - Fr(x, 2)) / (p * d1)),
                                     d1, p):
                continue                    # (D2): tau2 is not optimal there
            total += 1
    return total


def audit_ideal_form(primes, maxd, xmax):
    ok = bad = 0
    first = []
    Ds = [d for d in range(-3, -maxd - 1, -1) if is_disc(d)]
    for p in primes:
        for d1 in Ds:
            for d2 in Ds:
                if d1 == d2:
                    continue
                for x in range((d1 * d2) % 2, xmax, 2):
                    m = (d1 * d2 - x * x) // 4
                    if m == 0 or m % p or val(m, p) > 6:
                        continue
                    want, got = N_p(d1, d2, x, p), ideal_form_factor(d1, d2, x, p)
                    if want == got:
                        ok += 1
                    else:
                        bad += 1
                        if len(first) < 5:
                            first.append((p, d1, d2, x, want, got))
    return ok, bad, first


# --------------------------------------------------------------------------------------
# Proposition E: invertible ideals of norm p^m at a conductor prime
# --------------------------------------------------------------------------------------

def invertible_count_formula(D, f, p, m):
    """u_p(m) for d = D f^2, w = v_p(f) >= 1: p^(m/2) [m even] if m < 2w, and
    #T(Z/p^w) * r_D(p^(m - 2w)) if m >= 2w, with #T(Z/p^w) = p^(w-1) (p - chi_D(p)) and
    r_D the count in the maximal order (n + 1, [n even], 1 for split, inert, ramified)."""
    w = val(f, p)
    if m < 2 * w:
        return p**(m // 2) if m % 2 == 0 else 0
    chi = kronecker(D, p)
    n = m - 2 * w
    r_max = n + 1 if chi == 1 else (1 if n % 2 == 0 else 0) if chi == -1 else 1
    return p**(w - 1) * (p - chi) * r_max


def audit_invertible(max_abs_D, fmax, norm_bound):
    import os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import audit_counts                        # the independent enumerator of this repo
    ok = bad = 0
    first = []
    for D in range(-3, -max_abs_D - 1, -1):
        if not audit_counts.is_fundamental(D):
            continue
        for f in range(2, fmax + 1):
            for p in (q for q in range(2, f + 1) if is_prime(q) and f % q == 0):
                m = 0
                while p**m <= norm_bound:
                    want = audit_counts.invertible_count(D * f * f, p**m)
                    got = invertible_count_formula(D, f, p, m)
                    if want == got:
                        ok += 1
                    else:
                        bad += 1
                        if len(first) < 5:
                            first.append((D, f, p, m, want, got))
                    m += 1
    return ok, bad, first


# --------------------------------------------------------------------------------------
# The global formula
# --------------------------------------------------------------------------------------

def eps_l(d1, N, l):
    """epsilon_l(N) of [LV15b, Prop 7.12]; N a rational number."""
    N = Fr(N)
    if N.denominator != 1:
        return 0
    if d1 % l and val(N.numerator, l) % 2:
        return 0
    return 2 if d1 % l == 0 else 1


def E_l(d1, d2, m, l, printed_exponent=False):
    """The l-part of v_l(F(m)), base discriminant d1 (l must not divide cond(d1)).

    l not dividing cond(d2):  (1/e) sum_{r >= 1} eps_l(m / l^r),  e = 2 if l | d1 else 1.
    l dividing cond(d2):      eps_l(m / l^(1 + 2 v_l(cond d2))).
    [LV15b, (1.2)] prints the second exponent as 1 + v_l(cond d2) (ERRATA E8);
    `printed_exponent=True` evaluates that reading."""
    f2 = conductor(d2)
    if f2 % l:
        tot, r = Fr(0), 1
        while m % l**r == 0:
            tot += eps_l(d1, Fr(m, l**r), l)
            r += 1
        return tot / (2 if d1 % l == 0 else 1)
    s2 = val(f2, l)
    return Fr(eps_l(d1, Fr(m, l**(1 + (s2 if printed_exponent else 2 * s2))), l))


def unique_bad_prime(d1, m):
    """The prime l with (d1, -m)_l = -1 if there is exactly one finite such prime."""
    bad = [p for p in set(factor(m)) | set(factor(d1)) | {2} if hilbert(d1, -m, p) == -1]
    return bad[0] if len(bad) == 1 else None


class Oracle:
    """v_l(J(d1,d2)) from Hilbert class polynomials (PARI)."""

    def __init__(self):
        import cypari2
        self.pari = cypari2.Pari()
        self.pari.allocatemem(10**9, silent=True)
        self._poly, self._h, self._res = {}, {}, {}

    def poly(self, d):
        if d not in self._poly:
            self._poly[d] = self.pari.polclass(d)
        return self._poly[d]

    def h(self, d):
        if d not in self._h:
            self._h[d] = int(self.pari.qfbclassno(d))
        return self._h[d]

    def J(self, d1, d2):
        key = (min(d1, d2), max(d1, d2))
        if key not in self._res:
            self._res[key] = abs(int(self.pari.polresultant(self.poly(d1), self.poly(d2))))
        return self._res[key]

    def v(self, d1, d2, l):
        """v_l(J(d1,d2)^(8/(w1 w2)))."""
        return Fr(8 * val(self.J(d1, d2), l), units(d1) * units(d2))


def H_term(orc, d1, d2, l, printed=False):
    """The contribution of m = 0: nonzero only if d2 = d1 l^(2k), k > 0.  F(0) has
    valuation (2/w1) h(d1) and occurs twice in the product (x = +-sqrt(d1 d2)), so the
    contribution is (4/w1) h(d1); [LV15b, Cor 1.6, Conj 1.7] print (2/w1) h(d1)
    (ERRATA E9)."""
    q, k = d2, 0
    while q != d1 and q % (l * l) == 0 and is_disc(q // (l * l)):
        q //= l * l
        k += 1
    if q == d1 and k > 0:
        return Fr((2 if printed else 4) * orc.h(d1), units(d1))
    return Fr(0)


def predict(orc, d1, d2, l, factor_fn=N_p, printed_exponent=False, printed_H=False):
    """Right-hand side of (*) summed over x, plus the m = 0 term; base d1."""
    assert conductor(d1) % l
    total = H_term(orc, d1, d2, l, printed_H)
    rows = []
    for x in xs(d1, d2):
        m = (d1 * d2 - x * x) // 4
        if m % l or unique_bad_prime(d1, m) != l:
            continue
        E = E_l(d1, d2, m, l, printed_exponent)
        if E == 0:
            continue
        prod, facs = 1, {}
        for p in factor(m):
            if p != l:
                facs[p] = factor_fn(d1, d2, x, p)
                prod *= facs[p]
        total += E * prod
        rows.append((x, m, E, facs))
    return total, rows


def conj17_factor(d1, d2, x, p):
    """The local factor of [LV15b, Conjecture 1.7] as printed (coprime conductors)."""
    m = (d1 * d2 - x * x) // 4
    f1, f2 = conductor(d1), conductor(d2)
    dp = d1 if f1 % p else d2
    in_f = (f1 * f2) % p == 0
    k = kronecker(dp, p)
    if k == 1:
        return 2 if in_f else 1 + val(m, p)
    if k == -1:
        return 1 if (not in_f and val(m, p) % 2 == 0) else 0
    if hilbert(dp, -m, p) != 1:
        return 0
    if not in_f:
        return 2
    return 1 if val(m, p) == 2 else 0


def conj17_printed(orc, d1, d2, l):
    """[LV15b, Conjecture 1.7] with its printed epsilon_l and local factors, summed over all
    x; d_(p) is the discriminant whose conductor is prime to p.  Only H is corrected."""
    f1, f2 = conductor(d1), conductor(d2)
    dl = d1 if f1 % l else d2
    other = d2 if dl == d1 else d1
    total = H_term(orc, dl, other, l)
    for x in xs(d1, d2):
        m = (d1 * d2 - x * x) // 4
        vl = val(m, l)
        if (f1 * f2) % l and dl % l == 0:
            eps = Fr(vl)
        elif (f1 * f2 * dl) % l and vl % 2:
            eps = Fr(vl + 1, 2)
        elif dl % l and vl % 2 == 0:
            eps = Fr(0)
        else:
            eps = Fr(1)
        if eps == 0:
            continue
        prod = 1
        for p in factor(m):
            if p != l:
                prod *= conj17_factor(d1, d2, x, p)
                if prod == 0:
                    break
        total += eps * prod
    return total


def audit_global(orc, bound, verbose=True):
    Ds = [d for d in range(-3, -bound - 1, -1) if is_disc(d)]
    stats = Counter()
    fails = []
    printed = Counter()
    region = Counter()
    for d1 in Ds:
        for d2 in Ds:
            if d2 == d1:
                continue
            f1, f2 = conductor(d1), conductor(d2)
            for l in (q for q in range(2, d1 * d2 // 4 + 2) if is_prime(q)):
                if f1 % l == 0:
                    if f2 % l == 0 and d1 < d2:
                        stats["out of scope: l divides both conductors"] += 1
                    continue
                actual = orc.v(d1, d2, l)
                pred, rows = predict(orc, d1, d2, l)
                good = (pred == actual)
                stats["checks"] += 1
                if not good:
                    fails.append((d1, d2, l, pred, actual))
                # where does this check sit relative to the hypotheses of [LV15b]?
                meets = common = False
                for (x, m, E, facs) in rows:
                    for p in facs:
                        if f1 % p == 0:
                            meets = True
                            if f2 % p == 0:
                                common = True
                            if facs[p]:
                                region["nonzero terms with p | gcd(m, f1)" +
                                       (", p | f2 too" if f2 % p == 0 else "")] += 1
                if f1 == 1:
                    cls = "cond(d1) = 1  [LV Thm 1.5 applies]"
                elif not meets:
                    cls = "every contributing m coprime to cond(d1)  [LV Thm 1.5 applies]"
                elif not common:
                    cls = "some m meets cond(d1), not cond(d2)  [Question 3.0.1; LV Conj 1.7]"
                else:
                    cls = "some m meets both conductors  [beyond LV Conj 1.7]"
                if l == 2 and (d1 // f1**2) % 2 == 0 and (d2 // f2**2) % 2 == 0:
                    cls += "; l = 2 ramified in both fields"
                stats[(cls, good)] += 1
                # the printed statements on the same data
                if f2 % l == 0:
                    alt, _ = predict(orc, d1, d2, l, printed_exponent=True)
                    printed[("(1.2) exponent 1 + v_l(cond d2) as printed", alt == actual)] += 1
                    printed[("(1.2) exponent 1 + 2 v_l(cond d2)", good)] += 1
                if H_term(orc, d1, d2, l) != 0:
                    alt, _ = predict(orc, d1, d2, l, printed_H=True)
                    printed[("H = (2/w1) h(d1) as printed", alt == actual)] += 1
                    printed[("H = (4/w1) h(d1)", good)] += 1
                if math.gcd(f1, f2) == 1:
                    alt, _ = predict(orc, d1, d2, l, factor_fn=conj17_factor)
                    printed[("Conj 1.7 local factors as printed (H, l-part corrected)",
                             alt == actual)] += 1
                    if d1 < d2 or f2 % l == 0:      # each (unordered pair, l) once
                        printed[("Conj 1.7 with its printed epsilon_l (H corrected)",
                                 conj17_printed(orc, d1, d2, l) == actual)] += 1
    return stats, fails, printed, region


# --------------------------------------------------------------------------------------
# The factor at l for every pair of conductors (proofs/q-3-0-1.md, Theorem F)
# --------------------------------------------------------------------------------------

def gross_keating_length(a2, a3, l):
    """alpha_l(0, a2, a3) of Gross and Keating [GK93, Prop. 5.4, case a1 = 0]: the length of
    W[[t]]/(I(phi1) + I(phi2)), the locus in the deformation space of a supersingular
    formal group where two endomorphisms phi1, phi2 lift, when the lattice
    Z_l + Z_l phi1 + Z_l phi2 has Gross-Keating invariants (0, a2, a3)."""
    if a2 % 2 == 0:
        k = a2 // 2
        return sum((a2 + a3 - 4 * i) * l**i for i in range(k)) + Fr(a3 - a2 + 1, 2) * l**k
    return Fr(sum((a2 + a3 - 4 * i) * l**i for i in range((a2 + 1) // 2)))


def ell_factor_gk(l, dl1, s1, dl2, s2, mu):
    """I_l as it is defined: the intersection number of the quasi-canonical divisors of
    levels s1, s2, i.e. the second difference in (c1, c2) of the Gross-Keating lengths of
    Z_l + l^c1 O_1 + l^c2 O_2, whose invariants are (0, a2, a3) with
    a2 = min(2 c1 + dl1, 2 c2 + dl2), a2 + a3 = mu + 2 c1 + 2 c2   (Lemma G).
    dl_i = 1 if l ramifies in Q(sqrt(d_i)), else 0; mu = v_l of the reduced discriminant
    of Z_l[O_1, O_2] (the two maximal orders)."""
    def T(c1, c2):
        if c1 < 0 or c2 < 0:
            return 0
        a2 = min(2 * c1 + dl1, 2 * c2 + dl2)
        return gross_keating_length(a2, mu + 2 * c1 + 2 * c2 - a2, l)
    return T(s1, s2) - T(s1 - 1, s2) - T(s1, s2 - 1) + T(s1 - 1, s2 - 1)


def deg_quasi_canonical(l, dl, s):
    """Degree over W of the divisor of quasi-canonical liftings of level s: 1 or
    l^s + l^(s-1) if l is inert, 2 l^s if l is ramified."""
    if dl:
        return 2 * l**s
    return 1 if s == 0 else l**s + l**(s - 1)


def ell_factor(l, dl1, s1, dl2, s2, mu):
    """I_l in closed form (Theorem F).  With N_i = 2 s_i + dl_i:
    N1 != N2: the degree of the divisor of smaller N;
    N1 = N2, both ramified: mu l^s;
    N1 = N2, both inert:    (mu+1)/2 (l^s + l^(s-1)) + l^(s-1)  (s >= 1), (mu+1)/2  (s = 0)."""
    n1, n2 = 2 * s1 + dl1, 2 * s2 + dl2
    if n1 != n2:
        return Fr(deg_quasi_canonical(l, dl1, s1) if n1 < n2 else deg_quasi_canonical(l, dl2, s2))
    if dl1:
        return Fr(mu * l**s1)
    if s1 == 0:
        return Fr(mu + 1, 2)
    return Fr(mu + 1, 2) * (l**s1 + l**(s1 - 1)) + l**(s1 - 1)


def level_invariant(Delta, l):
    """n(phi) = max{n : phi in Z_l + pi^n O_B} for an element phi of the maximal order of
    the quaternion division algebra over Q_l whose minimal polynomial has discriminant
    Delta: the largest v_l of that polynomial at an integer.  None if Delta is a square
    in Q_l (no such phi)."""
    if Delta == 0:
        return None
    if l != 2:
        v = val(Delta, l)
        if v % 2 == 0 and legendre(Delta // l**v, l) == 1:
            return None
        return v
    if Delta % 4 == 1:
        return None if Delta % 8 == 1 else 0
    q, j = Delta // 4, 0                    # n = max_s v_2(s^2 - q)
    while q % 4 == 0:
        q //= 4
        j += 1
    if q % 4 in (2, 3):
        return 2 * j + 1
    return None if q % 8 == 1 else 2 * j + 2


def gk_invariants_enumerated(l, dt1, dt2, xt, c1, c2):
    """(a2, a3) of Z_l + l^c1 O_dt1 + l^c2 O_dt2 from the definition used in Lemma G:
    the least and the greatest level invariant of a primitive u tau_1 + v tau_2, whose
    discriminant is u^2 A + 2 u v B + v^2 C.

    Precision: n(phi + l^K phi') = n(phi) as soon as 2K > n(phi), and every n is at most
    a2 + a3 <= v_l(AC - B^2); so the points of P^1(Z/l^K) with K = v_l(AC - B^2)//2 + 1
    see every value."""
    A, B, C = l**(2 * c1) * dt1, l**(c1 + c2) * xt, l**(2 * c2) * dt2
    M = l**(val(A * C - B * B, l) // 2 + 1)
    lo = hi = None
    for u, v in [(1, v) for v in range(M)] + [(l * u, 1) for u in range(M // l)]:
        n = level_invariant(u * u * A + 2 * u * v * B + v * v * C, l)
        if n is None:
            return None
        lo = n if lo is None else min(lo, n)
        hi = n if hi is None else max(hi, n)
    return lo, hi


def audit_ell_factor(plan, maxd):
    """Pure Python.  (1) closed form of I_l = second difference of Gross-Keating lengths;
    (2) Lemma G: enumerated invariants = (min(2c1+dl1, 2c2+dl2), v_l(m) + 2c1 + 2c2 - a2),
    for the primes l and conductor exponents c1, c2 <= cmax in `plan` = [(l, cmax), ...]."""
    n1 = 0
    bad1 = []
    for l in (2, 3, 5, 7, 11):
        for dl1 in (0, 1):
            for dl2 in (0, 1):
                for mu in range(1, 14):
                    # what occurs: inert/inert mu odd; mixed mu = 1; ramified/ramified mu >= 2
                    if (dl1, dl2) == (0, 0) and mu % 2 == 0:
                        continue
                    if dl1 != dl2 and mu != 1:
                        continue
                    if (dl1, dl2) == (1, 1) and mu < 2:
                        continue
                    for s1 in range(6):
                        for s2 in range(6):
                            a = ell_factor(l, dl1, s1, dl2, s2, mu)
                            b = ell_factor_gk(l, dl1, s1, dl2, s2, mu)
                            n1 += 1
                            if a != b:
                                bad1.append((l, dl1, s1, dl2, s2, mu, a, b))
    n2 = 0
    bad2 = []
    seen = Counter()
    for l, cmax in plan:
        fund = [d for d in range(-3, -maxd - 1, -1)
                if is_disc(d) and conductor(d) % l and local_type(d, l)[0] != "L"]
        for i, d1 in enumerate(fund):
            for d2 in fund[i:]:
                dl1 = 1 if local_type(d1, l)[0] == "E" else 0
                dl2 = 1 if local_type(d2, l)[0] == "E" else 0
                for xt in xs(d1, d2):
                    mt = (d1 * d2 - xt * xt) // 4
                    if mt <= 0 or hilbert(d1, -mt, l) != -1:
                        continue
                    key = (l, dl1, dl2, val(mt, l))
                    if seen[key] >= 6:
                        continue
                    seen[key] += 1
                    for c1 in range(cmax + 1):
                        for c2 in range(cmax + 1):
                            got = gk_invariants_enumerated(l, d1, d2, xt, c1, c2)
                            a2 = min(2 * c1 + dl1, 2 * c2 + dl2)
                            want = (a2, val(mt, l) + 2 * c1 + 2 * c2 - a2)
                            n2 += 1
                            if got != want:
                                bad2.append((l, d1, d2, xt, c1, c2, got, want))
    return n1, bad1, n2, bad2, len(seen)


def H_uniform(orc, d1, d2, l):
    """The m = 0 term for every pair: if d1/d2 = l^(2k) with k != 0 it is (4/W) h of the
    discriminant of smaller absolute value, else 0."""
    a, b = (d1, d2) if abs(d1) < abs(d2) else (d2, d1)
    q, k = b, 0
    while q != a and q % (l * l) == 0 and is_disc(q // (l * l)):
        q //= l * l
        k += 1
    return Fr(4 * orc.h(a), units(a)) if (q == a and k > 0) else Fr(0)


def predict_uniform(orc, d1, d2, l):
    """v_l(J(d1,d2)^(8/(W1 W2))) by Theorem F: no hypothesis on l or on the conductors.
    The sum runs over the invariants xt of the pair of orders maximal at l."""
    (t1, s1), (t2, s2) = local_type(d1, l), local_type(d2, l)
    dt1, dt2 = d1 // l**(2 * s1), d2 // l**(2 * s2)
    total = H_uniform(orc, d1, d2, l)
    if "L" in (t1, t2):
        return total
    dl1, dl2 = int(t1 == "E"), int(t2 == "E")
    for xt in xs(dt1, dt2):
        mt = (dt1 * dt2 - xt * xt) // 4
        if mt % l or unique_bad_prime(dt1, mt) != l:
            continue
        x = xt * l**(s1 + s2)
        prod = 1
        for p in factor(mt):
            if p != l:
                prod *= N_p(d1, d2, x, p)
                if prod == 0:
                    break
        if prod:
            total += ell_factor(l, dl1, s1, dl2, s2, val(mt, l)) * prod
    return total


def audit_uniform(orc, bound, common_bound):
    """Theorem F against class-polynomial resultants: every unordered pair up to `bound`
    and every prime; then, up to `common_bound`, the pairs and primes with l dividing
    both conductors."""
    stats = Counter()
    fails = []

    def check(d1, d2, l):
        actual = orc.v(d1, d2, l)
        pred = predict_uniform(orc, d1, d2, l)
        (t1, s1), (t2, s2) = local_type(d1, l), local_type(d2, l)
        if s1 and s2:
            cls = "l divides both conductors  [new: outside Theorem A]"
        elif l == 2 and t1 == "E" and t2 == "E":
            cls = "l = 2 ramified in both fields  [outside the hypothesis of Theorem A]"
        elif s1 or s2:
            cls = "l divides one conductor"
        else:
            cls = "l divides neither conductor"
        stats[(cls, pred == actual, actual != 0)] += 1
        if pred != actual:
            fails.append((d1, d2, l, pred, actual))

    Ds = [d for d in range(-3, -bound - 1, -1) if is_disc(d)]
    for i, d1 in enumerate(Ds):
        for d2 in Ds[i + 1:]:
            for l in (q for q in range(2, d1 * d2 // 4 + 2) if is_prime(q)):
                check(d1, d2, l)
    Dc = [d for d in range(-3, -common_bound - 1, -1) if is_disc(d) and conductor(d) > 1]
    for i, d1 in enumerate(Dc):
        for d2 in Dc[i + 1:]:
            if max(abs(d1), abs(d2)) <= bound:
                continue
            for l in factor(math.gcd(conductor(d1), conductor(d2))):
                check(d1, d2, l)
    return stats, fails


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--bound", type=int, default=None,
                    help="max |d| for the global audit (default 60, or 32 with --quick)")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--local-only", action="store_true")
    ap.add_argument("--common-bound", type=int, default=None,
                    help="max |d| for pairs with a common conductor prime in Part U "
                         "(default 400, or 150 with --quick)")
    args = ap.parse_args()
    bound = args.bound if args.bound is not None else (32 if args.quick else 60)
    common_bound = args.common_bound if args.common_bound is not None else \
        (150 if args.quick else 400)
    t0 = time.time()
    failed = False

    print("Part L: closed-form local factor vs enumeration in the Bruhat-Tits tree")
    plan = [((2,), 44, 2, 60), ((3,), 60, 1, 60)] if args.quick else \
           [((2,), 100, 2, 160), ((3,), 120, 2, 200), ((5,), 110, 1, 130), ((7,), 110, 1, 110)]
    for primes, maxd, wmax, xmax in plan:
        ok, bad, ncls, first = audit_local(primes, maxd, wmax, xmax)
        print(f"  p = {primes[0]}: {ok} table entries agree, {bad} disagree "
              f"({ncls} classes (type1, w1, type2, w2, v_p(m)))")
        for f in first:
            print("    MISMATCH (p, d1, d2, x, (j1, j2), closed form, enumeration):", f)
        failed |= bad > 0

    print("\nPart I: local factor as a weighted count of invertible ideals (odd p)")
    for primes, maxd, xmax in ([((3,), 40, 50)] if args.quick else
                               [((3,), 110, 110), ((5,), 110, 80), ((7,), 110, 60)]):
        ok, bad, first = audit_ideal_form(primes, maxd, xmax)
        print(f"  p = {primes[0]}: {ok} triples (d1, d2, x) agree, {bad} disagree")
        for f in first:
            print("    MISMATCH (p, d1, d2, x, closed form, ideal form):", f)
        failed |= bad > 0

    print("\nPart E: invertible ideals of norm p^m at a conductor prime (Proposition E)")
    ok, bad, first = audit_invertible(*((40, 8, 600) if args.quick else (90, 12, 2500)))
    print(f"  {ok} cases (D, f, p, m) agree with enumeration, {bad} disagree")
    for f in first:
        print("    MISMATCH (D, f, p, m, enumeration, formula):", f)
    failed |= bad > 0

    print("\nPart U (local): the factor at l for every pair of conductors (Theorem F)")
    n1, bad1, n2, bad2, ncls = audit_ell_factor(*(([(2, 1), (3, 1)], 40) if args.quick else
                                                   ([(2, 2), (3, 2), (5, 2), (7, 1)], 90)))
    print(f"  closed form = second difference of Gross-Keating lengths: {n1} entries, "
          f"{len(bad1)} disagree")
    print(f"  Lemma G (invariants (0, a2, a3) by enumeration): {n2} lattices in {ncls} "
          f"classes (l, ram1, ram2, v_l(m)), {len(bad2)} disagree")
    for f in bad1[:5]:
        print("    MISMATCH (l, ram1, s1, ram2, s2, mu, closed, second difference):", f)
    for f in bad2[:5]:
        print("    MISMATCH (l, d1, d2, x, c1, c2, enumerated, Lemma G):", f)
    failed |= bool(bad1) or bool(bad2)

    if not args.local_only:
        try:
            orc = Oracle()
        except ImportError:
            print("\nParts G, S, U (global) skipped: cypari2 is not installed "
                  "(pip install cypari2).")
            print("FAILED" if failed else "LOCAL CHECKS PASSED (global part not run)")
            return 1 if failed else 0
        print(f"\nPart G: formula (*) vs class-polynomial resultants, |d1|, |d2| <= {bound}")
        stats, fails, printed, region = audit_global(orc, bound)
        print(f"  {stats['checks']} checks (ordered base d1, other d2, prime l); "
              f"{len(fails)} failures")
        for k in sorted(k for k in stats if isinstance(k, tuple)):
            print(f"    {'ok ' if k[1] else 'BAD'} {stats[k]:7d}  {k[0]}")
        print(f"    not covered by (*): {stats['out of scope: l divides both conductors']} "
              "(pair, l) with l dividing both conductors -- see Part U")
        for k in sorted(region):
            print(f"    {region[k]:7d}  {k}")
        for f in fails[:10]:
            print("    FAIL (d1, d2, l, predicted, actual):", f)
        failed |= bool(fails)
        print("\nPart S: the printed statements on the same data (agree / disagree)")
        names = sorted({k[0] for k in printed})
        for name in names:
            print(f"    {printed[(name, True)]:6d} / {printed[(name, False)]:<6d} {name}")

        print(f"\nPart U (global): Theorem F vs class-polynomial resultants; every pair with "
              f"|d| <= {bound} and every prime,\n  then pairs with a common conductor prime "
              f"up to |d| <= {common_bound}")
        ustats, ufails = audit_uniform(orc, bound, common_bound)
        print(f"  {sum(ustats.values())} checks (unordered pair, prime l); "
              f"{len(ufails)} failures")
        for cls in sorted({k[0] for k in ustats}):
            good = ustats[(cls, True, True)] + ustats[(cls, True, False)]
            badn = ustats[(cls, False, True)] + ustats[(cls, False, False)]
            print(f"    {'ok ' if not badn else 'BAD'} {good:7d} agree "
                  f"({ustats[(cls, True, True)]} with v_l(J) != 0), {badn} disagree  {cls}")
        for f in ufails[:10]:
            print("    FAIL (d1, d2, l, predicted, actual):", f)
        failed |= bool(ufails)

    print(f"\n{'FAILED' if failed else 'ALL CHECKS PASSED'}  ({time.time() - t0:.0f} s)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
