#!/usr/bin/env python3
"""Generate singular_moduli/QuadraticOrder/Extensions/GlobalFormulaVectors.lean.

Each row of that file is a fact

    valuationFormula d1 d2 l = 8 * v            (proved by `decide`)

where `valuationFormula` (Extensions/GlobalFormula.lean) is the right-hand side of
Theorem F of proofs/q-3-0-1.md multiplied by the unit counts W1 W2, and

    v = v_l(J(d1, d2)) = v_l(resultant of the class polynomials of d1 and d2)

is computed HERE, by PARI (`polclass`, `polresultant`), through the `Oracle` of
audit_singular_moduli.py.  The number on the right of a row never comes from the formula.
The Python port of the formula (`predict_uniform`) is evaluated only to report whether it
agrees with the oracle; a triple on which it does not is left out of the table and
printed on stderr (exit status 1).

The rows are chosen deterministically:

  * "classical" pairs of class number one, where J(d1, d2) is a difference of two
    rational j-invariants and can be checked by hand: every prime dividing J.  The last
    of them is the example of Gross and Zagier, J(-67, -163); its sums have about 100
    terms, and its rows raise `maxRecDepth` for `decide`;
  * then one triple (d1, d2, l) for each class
        (l = 2, l = 3 or l >= 5; which conductors l divides; the types of d1, d2 at l;
         the conductor exponents at l, capped at 2; whether H != 0;
         when l divides neither conductor: which conductors are nontrivial),
    namely the first in the order (v = 0 last, max |d|, |d1| + |d2|, l, d1) among the
    ordered pairs with |d| <= BOUND whose sum over x has at most MAX_TERMS terms (so that
    `decide` checks the row quickly).

Usage:  python3 scripts/gen_global_vectors.py            print the Lean file
        python3 scripts/gen_global_vectors.py --write    write it in place
        python3 scripts/gen_global_vectors.py --check    exit 1 if the file on disk differs
Needs `cypari2` (pip install cypari2).
"""
import argparse
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import audit_singular_moduli as A  # noqa: E402

TARGET = os.path.join(HERE, "..", "singular_moduli", "QuadraticOrder", "Extensions",
                      "GlobalFormulaVectors.lean")
BOUND = 400          # max |d| for the systematic rows
MAX_TERMS = 40       # max number of x in the sum (after removing the conductors at l)
DEEP_TERMS = 70      # above this, `decide` needs a larger `maxRecDepth`
CLASSICAL = [(-3, -4), (-4, -3), (-3, -7), (-4, -7), (-3, -8), (-4, -8), (-7, -8),
             (-3, -12), (-4, -12), (-4, -16), (-3, -27), (-7, -28), (-28, -7),
             (-11, -19), (-19, -43), (-43, -67), (-67, -163)]
NAMES = {"V": "inert", "E": "ramified", "L": "split"}


def info(orc, d1, d2, l):
    """What the table says about a triple; the value `v` is the oracle's."""
    (t1, s1), (t2, s2) = A.local_type(d1, l), A.local_type(d2, l)
    return {"d1": d1, "d2": d2, "l": l, "t": (t1, t2), "s": (s1, s2),
            "v": A.val(orc.J(d1, d2), l), "H": A.H_uniform(orc, d1, d2, l) != 0}


def python_agrees(orc, r):
    """Does the Python port of the formula give the oracle's value?"""
    w = A.units(r["d1"]) * A.units(r["d2"])
    return w * A.predict_uniform(orc, r["d1"], r["d2"], r["l"]) == 8 * r["v"]


def conductor_factors(r):
    """(a, b): the number of nonzero summands of the formula that contain a factor N_p at
    a prime p != l dividing the conductor of d1, and at one dividing both conductors."""
    d1, d2, l = r["d1"], r["d2"], r["l"]
    (t1, t2), (s1, s2) = r["t"], r["s"]
    if "L" in (t1, t2):
        return 0, 0
    f1, f2 = A.conductor(d1), A.conductor(d2)
    dt1, dt2 = d1 // l**(2 * s1), d2 // l**(2 * s2)
    a = b = 0
    for xt in A.xs(dt1, dt2):
        mt = (dt1 * dt2 - xt * xt) // 4
        if mt % l or A.unique_bad_prime(dt1, mt) != l:
            continue
        ps = [p for p in A.factor(mt) if p != l]
        if all(A.N_p(d1, d2, xt * l**(s1 + s2), p) for p in ps):
            a += any(f1 % p == 0 for p in ps)
            b += any(f1 % p == 0 and f2 % p == 0 for p in ps)
    return a, b


def regime(r):
    s1, s2 = r["s"]
    return 3 if (s1 and s2) else 2 if s2 else 1 if s1 else 0


def class_key(r):
    """The class of a triple; one row is produced per class."""
    f1, f2 = A.conductor(r["d1"]), A.conductor(r["d2"])
    types = ("L",) if "L" in r["t"] else r["t"]
    conds = (f1 > 1, f2 > 1, math.gcd(f1, f2) > 1) if regime(r) == 0 else ()
    return (regime(r), min(r["l"], 5), types, min(r["s"][0], 2), min(r["s"][1], 2), r["H"],
            conds)


def n_terms(d1, d2, l):
    (_, s1), (_, s2) = A.local_type(d1, l), A.local_type(d2, l)
    return len(A.xs(d1 // l**(2 * s1), d2 // l**(2 * s2)))


def systematic(orc):
    best = {}
    ds = [d for d in range(-3, -BOUND - 1, -1) if A.is_disc(d)]
    small_primes = [q for q in range(2, 100) if A.is_prime(q)]
    for d1 in ds:
        for d2 in ds:
            if d1 == d2:
                continue
            j, f = orc.J(d1, d2), A.conductor(d1) * A.conductor(d2)
            for l in small_primes:
                if (j % l and f % l and l > 7) or n_terms(d1, d2, l) > MAX_TERMS:
                    continue
                r = info(orc, d1, d2, l)
                rank = (r["v"] == 0, max(-d1, -d2), -d1 - d2, l, -d1)
                key = class_key(r)
                if key not in best or rank < best[key][0]:
                    best[key] = (rank, r)
    return [best[k][1] for k in sorted(best)]


def factored(n):
    return " · ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(A.factor(n).items()))


def row(r):
    (t1, t2), (s1, s2) = r["t"], r["s"]
    note = f"-- ℓ {NAMES[t1]} / {NAMES[t2]}"
    if s1 or s2:
        note += f", conductor exponents ({s1}, {s2})"
    if r["H"]:
        note += ", H ≠ 0"
    note += f"; v_{r['l']}(J) = {r['v']}\n"
    if n_terms(r["d1"], r["d2"], r["l"]) > DEEP_TERMS:
        note += "set_option maxRecDepth 4000 in\n"
    return (f"{note}example : valuationFormula ({r['d1']}) ({r['d2']}) {r['l']} = "
            f"8 * {r['v']} := by decide\n")


HEADER = '''import QuadraticOrder.Extensions.GlobalFormula

/-!
# Test vectors for the valuation formula, from resultants of class polynomials

**Thesis.** Question 3.0.1 (research layer; not a statement of the thesis).

**Human-readable companion.** `proofs/q-3-0-1.md`, Theorems A and F and "Evidence".

**This file states/proves:** {nrows} `decide` facts `valuationFormula d₁ d₂ ℓ = 8 * v`, where
`v = v_ℓ(J(d₁, d₂))`. By `valuationFormula_cast` each of them says that the right-hand
side of Theorem F is `8v/(W₁W₂) = v_ℓ(J(d₁,d₂)^(8/(W₁W₂)))` at that triple.

**Proof strategy.** No mathematics is proved here. The number `v` on the right of each
row is the `ℓ`-adic valuation of the resultant of the two class polynomials, computed by
PARI (`polclass`, `polresultant`) — NOT by the formula. The rows therefore pin
`valuationFormula` to the left-hand side of Theorems A and F, which cannot be defined on
the Mathlib pin. The file is generated by `scripts/gen_global_vectors.py`, which also
says how the triples are chosen: some classical pairs of class number one, with every
prime dividing `J` (the last pair is the example of Gross and Zagier, `J(−67, −163)`),
and then one triple for each class (`ℓ = 2`, `ℓ = 3` or `ℓ ≥ 5`; which conductors `ℓ`
divides; the types of `d₁`, `d₂` at `ℓ`; the conductor exponents at `ℓ`, capped at `2`;
whether `H ≠ 0`; and, when `ℓ` divides neither conductor, which of the conductors are
nontrivial). Do not edit the rows by hand: rerun the script.

**Coverage.**

{coverage}

**Status.** WP-N (item N7b), test vectors only.
-/

namespace QuadraticOrder
'''

SECTIONS = [
    "`ℓ` divides neither conductor",
    "`ℓ` divides the conductor of `d₁` only",
    "`ℓ` divides the conductor of `d₂` only",
    "`ℓ` divides both conductors",
]


def build(orc):
    classical = [info(orc, d1, d2, l) for d1, d2 in CLASSICAL
                 for l in sorted(A.factor(orc.J(d1, d2)))]
    seen = {(r["d1"], r["d2"], r["l"]) for r in classical}
    rest = [r for r in systematic(orc) if (r["d1"], r["d2"], r["l"]) not in seen]
    bad = [r for r in classical + rest if not python_agrees(orc, r)]
    classical = [r for r in classical if r not in bad]
    rest = [r for r in rest if r not in bad]
    rows = classical + rest
    meets = [conductor_factors(r) for r in rows]
    count = [sum(1 for r in rows if regime(r) == k) for k in range(4)]
    two = sum(1 for r in rows if r["l"] == 2)
    two_ram = sum(1 for r in rows if r["l"] == 2 and r["t"] == ("E", "E"))
    coverage = "\n".join([
        f"* `ℓ` divides neither conductor: {count[0]} rows; the conductor of `d₁` only: "
        f"{count[1]};",
        f"  the conductor of `d₂` only: {count[2]}; both conductors: {count[3]}",
        f"* `ℓ = 2`: {two} rows, {two_ram} of them with `2` ramified in both fields",
        f"* `H ≠ 0`: {sum(1 for r in rows if r['H'])} rows; value `0`: "
        f"{sum(1 for r in rows if r['v'] == 0)} rows",
        f"* a prime `p ≠ ℓ` dividing `m` and the conductor of `d₁` contributes a factor "
        f"`N_p ≠ 0`",
        f"  in {sum(1 for a, _ in meets if a)} rows (the situation of Question 3.0.1), and "
        f"one dividing both conductors in {sum(1 for _, b in meets if b)} rows"])
    out = [HEADER.format(nrows=len(rows), coverage=coverage)]
    out.append("\n/-! ### Class number one: `J` is a difference of two classical "
               "`j`-invariants -/\n")
    last = None
    for r in classical:
        if (r["d1"], r["d2"]) != last:
            last = (r["d1"], r["d2"])
            out.append(f"\n-- |J({r['d1']}, {r['d2']})| = {factored(orc.J(*last))}\n")
        out.append(row(r))
    for k, title in enumerate(SECTIONS):
        out.append(f"\n/-! ### {title} -/\n\n")
        out.extend(row(r) for r in rest if regime(r) == k)
    out.append("\nend QuadraticOrder\n")
    return "".join(out), bad, len(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--write", action="store_true", help="write the Lean file in place")
    ap.add_argument("--check", action="store_true", help="compare with the file on disk")
    args = ap.parse_args()
    try:
        orc = A.Oracle()
    except ImportError:
        print("cypari2 (PARI) is not installed: the table cannot be generated "
              "(pip install cypari2).", file=sys.stderr)
        return 2
    text, bad, nrows = build(orc)
    for r in bad:
        w = A.units(r["d1"]) * A.units(r["d2"])
        print(f"LEFT OUT: predict_uniform disagrees with the resultant at "
              f"(d1, d2, l) = ({r['d1']}, {r['d2']}, {r['l']}): W1 W2 * formula = "
              f"{w * A.predict_uniform(orc, r['d1'], r['d2'], r['l'])}, "
              f"8 * v_l(resultant) = {8 * r['v']}", file=sys.stderr)
    if args.check:
        with open(TARGET, encoding="utf-8") as fh:
            same = fh.read() == text
        print(f"{TARGET}: {'up to date' if same else 'STALE'} ({nrows} rows)", file=sys.stderr)
        return 0 if same and not bad else 1
    if args.write:
        with open(TARGET, "w", encoding="utf-8") as fh:
            fh.write(text)
        print(f"wrote {nrows} rows to {TARGET}", file=sys.stderr)
    else:
        sys.stdout.write(text)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
