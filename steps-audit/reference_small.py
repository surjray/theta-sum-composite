"""Literal reference values of the step quantities at small primes.

Each quantity is computed straight from the wording of the Lean statement (double sums over
j, no recursion), for every prime 3 <= p <= PMAX, and compared with the table that
steps_exact.c wrote. Usage: python3 -I reference_small.py table.csv [PMAX]
"""
import csv
import sys
from math import isqrt

import numpy as np


def is_prime(n: int) -> bool:
    """Trial division."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def literal(p: int) -> dict:
    """All quantities at the prime p, from their definitions."""
    j = np.arange(1, p, dtype=np.int64)
    a_all = np.arange(1, p, dtype=np.int64)
    # row(a) = sum_{j in Ico 1 p} (-1)^(a*j/p)
    fl = (a_all[:, None] * j[None, :]) // p
    row = (1 - 2 * (fl % 2)).sum(axis=1)          # row[a-1]
    odd = a_all[a_all % 2 == 1]
    S = int(row[odd - 1].sum())
    # T(p) of conjecture_1_1.R1
    T = 0
    for a in range(1, p):
        m = np.arange(1, a, dtype=np.int64)
        T += int((((-1) ** m) * ((m * p - 1) // a)).sum())
    T *= -2
    n = (p - 1) // 2
    s = isqrt(n)

    def inner(a: int) -> int:
        """sum_{j in Ico 1 (p % a)} (-1)^(a*j/(p % a))"""
        m = p % a
        jj = np.arange(1, m, dtype=np.int64)
        return int((1 - 2 * (((a * jj) // m) % 2)).sum()) if m > 1 else 0

    D = sum(p // a for a in range(1, p, 2))
    M = sum(p / a for a in range(1, p, 2))
    B1 = sum(inner(a) for a in range(3, p, 2) if p < 2 * a)
    B2 = sum(inner(a) for a in range(3, p, 2) if 2 * a < p)
    B2q2 = sum(inner(a) for a in range(3, p, 2) if 2 * a < p and p // a == 2)
    B2q3 = sum(inner(a) for a in range(3, p, 2) if 2 * a < p and p // a >= 3)
    # conjecture_1_1.R2.H1.R1.H2: sum over even r with 2r < p of (sum_j (-1)^(j + r*j%p + 1)) - 1
    B1t = 0
    excess = 0
    for r in range(2, p, 2):
        if 2 * r < p:
            B1t += int(((-1) ** (j + (r * j) % p + 1)).sum()) - 1
            card = int(((((p + r) * j) // p) % 2 == 0).sum())
            excess += 2 * card + 2 - p
    inv = {a: pow(a, -1, p) for a in range(1, p)}
    reps = sum(int(row[a - 1]) for a in range(1, p)
               if a % 2 == 1 and inv[a] % 2 == 1 and 3 < a < inv[a])
    long6 = sum(int(row[a - 1]) for a in range(1, p)
                if a % 2 == 1 and inv[a] % 2 == 1 and a < inv[a] and 6 * p < a * a)
    sga = -1
    if is_prime(2 * p + 1):
        sga = 0
        for a in range(1, p, 2):
            if a * a <= 2 * p + 1 and any(b % 2 == 1 and a < b < p and (a * b) % p == 1 for b in (inv[a],)):
                sga = a
                break

    def tail(c: int) -> int:
        return int(sum(int(row[2 * k]) for k in range(c, n)))

    lg = p.bit_length() - 1
    La = s // 2 + 1
    return {
        'S': S, 'T': T, 'B1': B1, 'B1t': B1t,
        'm_11_R1_H2': 2 * S - M,
        'm_11_R1_H2_R1_H2': tail(s + 1) - (s + 1) ** 2,
        'm_11_R2_H1': 5 * B1 + 2 * D,
        'm_11_R2_H2': 5 * B2 + 2 * D,
        'm_43_R2_H2': 10 * sum(int(row[2 * i]) for i in range(96, p // 2)) + p,
        'm_42_R1_H2_R2': 6 * reps - (p + 5) if p % 3 == 1 else 2 * reps - (p + 1),
        'v_42_R1_H2_R3_premise': 5 * sum(int(row[2 * k]) for k in range(224, p // 2)) + 7 * p,
        'pr317994_H2': tail(isqrt(n // 2)),
        'pr292645_R2H1R1H2R1_H1': p * (4 * lg + 2) - 29 * excess,
        'pr196865_H1': 5 * B2q2 + D,
        'pr196865_H2': 5 * B2q3 + D,
        'pr270323_H2': long6,
        'pr270323_H1_a': sga,
        'alt_tail': tail(La) - La * (La + 1) // 2,
    }


def main() -> None:
    table = sys.argv[1]
    pmax = int(sys.argv[2]) if len(sys.argv) > 2 else 700
    got = {}
    for rowd in csv.DictReader(open(table)):
        p = int(rowd['p'])
        if p <= pmax:
            got[p] = rowd
    bad = 0
    checked = 0
    for p in sorted(got):
        ref = literal(p)
        assert ref['S'] == ref['T'], (p, 'S != T', ref['S'], ref['T'])
        assert ref['B1'] == ref['B1t'], (p, 'B1 forms differ', ref['B1'], ref['B1t'])
        for key, val in ref.items():
            if key in ('T', 'B1', 'B1t'):
                continue
            g = float(got[p][key]) if key == 'm_11_R1_H2' else int(got[p][key])
            ok = abs(g - val) < 2e-3 if key == 'm_11_R1_H2' else g == val
            if not ok:
                bad += 1
                print('MISMATCH', p, key, 'table', g, 'literal', val)
        checked += 1
    print('primes checked against the literal definitions: %d (3 to %d); mismatches: %d' % (checked, max(got), bad))
    print('also at each: S(p) = T(p) of conjecture_1_1.R1, and the two forms of the upper block agree')


if __name__ == '__main__':
    main()
