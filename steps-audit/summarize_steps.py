"""Summarise the exact step tables written by steps_exact.c.

Reads every table given on the command line (CSV or CSV.gz, columns as documented in steps_exact.c),
adds F(p) = S(p)/p - log(p)/2 - c0, prints for each step the range it is stated on, the number of
primes at which its inequality fails, the smallest margin divided by p and where it occurs, and,
for the steps whose margin is a function of F(p) and log p, a least-squares fit on p >= 100000.
With --write PATH it also writes the merged table (gzip, with the F column).

Usage: python3 -I summarize_steps.py [--write merged.csv.gz] table1.csv [table2.csv ...]
"""
import csv
import gzip
import math
import sys

C0 = 0.239934103632069

STEPS = [
    # column, label, lower limit of p, strict?, kind
    ('m_11_R1_H2', 'conjecture_1_1.R1.H2', 100000, False),
    ('m_11_R1_H2_R1_H2', 'conjecture_1_1.R1.H2.R1.H2', 100000, False),
    ('m_11_R2_H1', 'conjecture_1_1.R2.H1 (= R2.H1.R1.H2 for p >= 128)', 3, False),
    ('m_11_R2_H2', 'conjecture_1_1.R2.H2', 3, False),
    ('m_43_R2_H2', 'conjecture_4_3.R2.H2', 100000, False),
    ('m_42_R1_H2_R2', 'conjecture_4_2.R1.H2.R2.H1/H2', 100000, True),
    ('v_42_R1_H2_R3_premise', 'premise of conjecture_4_2.R1.H2.R3 holds iff < 0', 100000, False),
    ('pr317994_H2', 'PR 317994 (R1.H2.R2) H2', 100000, False),
    ('pr292645_R2H1R1H2R1_H1', 'PR 292645 (R2.H1.R1.H2.R1) H1', 128, False),
    ('pr196865_H1', 'PR 196865 (R2.H2.R1) H1', 3, False),
    ('pr196865_H2', 'PR 196865 (R2.H2.R1) H2', 3, False),
    ('pr270323_H2', 'PR 270323 (4_1.R1.H2.R1) H2', 100000, False),
    ('alt_tail', 'variant: tail(isqrt(n)/2+1) - L(L+1)/2', 100000, False),
]
FIT = ['m_11_R1_H2', 'm_11_R1_H2_R1_H2', 'm_43_R2_H2', 'v_42_R1_H2_R3_premise', 'pr317994_H2', 'alt_tail',
       'm_11_R2_H1', 'm_11_R2_H2', 'pr270323_H2']


def solve3(a, b):
    """Solve a 3x3 linear system by Gauss-Jordan elimination."""
    m = [row[:] + [rhs] for row, rhs in zip(a, b)]
    for i in range(3):
        piv = max(range(i, 3), key=lambda k: abs(m[k][i]))
        m[i], m[piv] = m[piv], m[i]
        for k in range(3):
            if k != i:
                f = m[k][i] / m[i][i]
                m[k] = [x - f * y for x, y in zip(m[k], m[i])]
    return [m[i][3] / m[i][i] for i in range(3)]


def fit(rows, col):
    """Least squares margin/p = c0 + c1 F + c2 log p on the given rows."""
    s = [[0.0] * 3 for _ in range(3)]
    t = [0.0] * 3
    for r in rows:
        v = (1.0, r['F'], math.log(r['p']))
        y = r[col] / r['p']
        for i in range(3):
            t[i] += v[i] * y
            for j in range(3):
                s[i][j] += v[i] * v[j]
    c = solve3(s, t)
    res = [r[col] / r['p'] - (c[0] + c[1] * r['F'] + c[2] * math.log(r['p'])) for r in rows]
    rms = math.sqrt(sum(e * e for e in res) / len(res))
    return c, rms, max(abs(e) for e in res)


def main() -> None:
    args = sys.argv[1:]
    out = None
    if args and args[0] == '--write':
        out = args[1]
        args = args[2:]
    rows = []
    cols = None
    for fn in args:
        with (gzip.open(fn, 'rt') if fn.endswith('.gz') else open(fn)) as f:
            rd = csv.DictReader(f)
            cols = [c for c in rd.fieldnames if c != 'F']
            for r in rd:
                d = {k: (float(v) if k == 'm_11_R1_H2' else int(v)) for k, v in r.items() if k != 'F'}
                d['F'] = d['S'] / d['p'] - 0.5 * math.log(d['p']) - C0
                rows.append(d)
    rows.sort(key=lambda r: r['p'])
    ps = [r['p'] for r in rows]
    assert len(set(ps)) == len(ps), 'duplicate primes'
    print('primes: %d, from %d to %d' % (len(rows), ps[0], ps[-1]))
    big = [r for r in rows if r['p'] >= 100000]
    for col, label, lo, strict in STEPS:
        rr = [r for r in rows if r['p'] >= lo]
        bad = [r['p'] for r in rr if (r[col] <= 0 if strict else r[col] < 0)]
        w = min(rr, key=lambda r: r[col] / r['p'])
        print('%-52s p >= %-6d primes %6d  fails at %d %s  min margin/p %.4f at p = %d (F = %.3f)' % (
            label, lo, len(rr), len(bad), bad[:8], w[col] / w['p'], w['p'], w['F']))
    neg = [r['p'] for r in big if r['m_11_R1_H2'] < 0]
    print('premise 2 S(p) < M(p) (conjecture_4_1/4_2/4_3 .R1.H2, 4_2.R1.H2.R1.H1): holds at %d primes >= 100000 %s' % (len(neg), neg[:5]))
    sg = [r for r in big if r['pr270323_H1_a'] >= 0]
    worst = max(sg, key=lambda r: r['pr270323_H1_a']) if sg else None
    print('PR 270323 H1: primes p >= 100000 with 2p+1 prime: %d; with no short odd inverse pair: %d; largest least a: %s' % (
        len(sg), sum(1 for r in sg if r['pr270323_H1_a'] == 0), ('%d at p = %d' % (worst['pr270323_H1_a'], worst['p'])) if worst else '-'))
    print('min, max of F on p >= 100000: %.4f at %d, %.4f at %d' % (
        min(big, key=lambda r: r['F'])['F'], min(big, key=lambda r: r['F'])['p'],
        max(big, key=lambda r: r['F'])['F'], max(big, key=lambda r: r['F'])['p']))
    print('min S(p)/p on p >= 100000: %.4f; primes >= 100000 with S(p) <= 3p: %d' % (
        min(r['S'] / r['p'] for r in big), sum(1 for r in big if r['S'] <= 3 * r['p'])))
    print('fits on p >= 100000: margin/p = c0 + c1 F + c2 log p')
    for col in FIT:
        c, rms, mx = fit(big, col)
        print('  %-24s %+.4f %+.4f F %+.4f log p   rms %.4f  max |res| %.4f' % (col, c[0], c[1], c[2], rms, mx))
    if out:
        with gzip.GzipFile(out, 'wb', compresslevel=9, mtime=0) as g:
            g.write((','.join(cols[:2] + ['F'] + cols[2:]) + '\n').encode())
            for r in rows:
                vals = [str(r['p']), str(r['S']), '%.4f' % r['F'], '%.3f' % r['m_11_R1_H2']] + [str(r[c]) for c in cols[3:]]
                g.write((','.join(vals) + '\n').encode())
        print('wrote', out)


if __name__ == '__main__':
    main()
