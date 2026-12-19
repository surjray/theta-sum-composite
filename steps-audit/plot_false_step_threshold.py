"""Draw false_step_threshold.png from the tables in data/.

The figure shows F(p) = S(p)/p - log(p)/2 - c0 at primes p against the value that F must exceed
for four statements to hold: the false step conjecture_1_1.R1.H2.R1.H2, its proposed replacement
(pull request 317994 on Left to Solve), their parent step conjecture_1_1.R1.H2, and Conjecture 1.1.

Methods:
1. Grey dots: exact F at all 68,906 primes from 100,000 to one million and at the 82 lowest screened
   primes up to 4.2 million; the two red dots are the primes where the false step fails.
2. Open circles: the lowest value, in each doubling block from 4.2 million to one billion, of a
   screen of every prime (tangent expansion truncated at nu <= 1001, error at most about 0.17).
3. Lines: each statement holds where F lies above its line. For the false step and its replacement
   the line is c - log(p)/4 with c the mean of F + log(p)/4 - margin/p over the exact primes
   (largest deviation 0.02); the parent's line and the conjecture's are exact up to O(1/p).

Usage: python3 plot_false_step_threshold.py [output.png]   (needs numpy and matplotlib)
"""
import csv
import gzip
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
C0 = 0.239934103632069
RED, PURPLE, BLUE, GREY = '#c0392b', '#6a3d9a', '#2c7fb8', '#444444'


def main() -> None:
    with gzip.open(HERE / 'data' / 'steps_exact_3_999983.csv.gz', 'rt') as f:
        exact = [r for r in csv.DictReader(f) if int(r['p']) >= 100000]
    p = np.array([int(r['p']) for r in exact], dtype=float)
    fl = np.array([float(r['F']) for r in exact])
    with open(HERE / 'data' / 'steps_exact_screened_1e6_4.2e6.csv') as f:
        cand = list(csv.DictReader(f))
    pc = np.array([int(r['p']) for r in cand], dtype=float)
    fc = np.array([int(r['S']) for r in cand]) / pc - 0.5 * np.log(pc) - C0
    lowest = {}
    with open(HERE / 'data' / 'screen_lowest_F_per_block.csv') as f:
        for r in csv.DictReader(f):
            lo = int(r['block_lo'])
            if lo >= 4_194_304:
                v = (float(r['F_screened_V1001']), int(r['p']))
                lowest[lo] = min(lowest.get(lo, v), v)
    blocks = sorted((q, v) for v, q in lowest.values())

    def constant(col: str) -> float:
        margin = np.array([float(r[col]) for r in exact]) / p
        return float((fl + 0.25 * np.log(p) - margin).mean())

    c_old = constant('m_11_R1_H2_R1_H2')
    c_new = constant('pr317994_H2')
    c_par = float((fl + 0.25 * np.log(p) - np.array([float(r['m_11_R1_H2']) for r in exact]) / p / 2).mean())
    fails = [(q, v) for q, v in zip(p, fl) if int(q) in (750749, 810809)]

    plt.rcParams.update({
        'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 7, 'ytick.labelsize': 7,
        'axes.spines.top': False, 'axes.spines.right': False, 'xtick.direction': 'out', 'ytick.direction': 'out',
        'axes.titleweight': 'regular', 'axes.titlelocation': 'left', 'savefig.dpi': 400, 'savefig.bbox': 'tight',
    })
    fig, ax = plt.subplots(figsize=(7.2, 5.3))
    ax.scatter(p, fl, s=1.2, color='#b9b9b9', lw=0, zorder=1, rasterized=True)
    ax.scatter(pc, fc, s=2.5, color='#9a9a9a', lw=0, zorder=1)
    ax.scatter([q for q, _ in blocks], [v for _, v in blocks], s=16, facecolor='white', edgecolor='#555555', lw=0.8, zorder=3)
    x = np.logspace(5, 9, 200)
    lines = [
        (lambda t: c_old - 0.25 * np.log(t), RED, 1.6, '-', 'old step R1.H2.R1.H2 (false)', 'above', 1.6e8, 0.13),
        (lambda t: c_new - 0.25 * np.log(t), PURPLE, 1.2, (0, (5, 1.5, 1, 1.5)), 'proposed replacement, pull request 317994', 'above', 1.0e7, 0.22),
        (lambda t: c_par - 0.25 * np.log(t), BLUE, 1.2, '-', 'parent step R1.H2', 'below', 1.6e8, -0.15),
        (lambda t: -0.5 * np.log(t) - C0, GREY, 1.2, '--', 'Conjecture 1.1: S(p) > 0', 'above', 4e7, 0.14),
    ]
    for fn, col, lw, ls, _, _, _, _ in lines:
        ax.plot(x, fn(x), color=col, lw=lw, ls=ls, zorder=2)
    ax.scatter([q for q, _ in fails], [v for _, v in fails], s=30, color=RED, zorder=4)
    ax.set_xscale('log')
    ax.set_xlim(9e4, 1.2e9)
    ax.set_ylim(-11.1, 2.9)
    ax.set_xlabel('prime p')
    ax.set_ylabel('F(p) = S(p)/p − ½ log p − c₀')
    ax.set_title("Only the old step's bound cuts into F; its replacement and the conjecture stay clear")
    ax.annotate('750,749 and 810,809: the old step fails', xy=(7.8e5, -2.44), xytext=(1.2e5, -4.9), fontsize=8,
                color=RED, arrowprops=dict(arrowstyle='-', color=RED, lw=0.8), va='center')
    ax.text(1.05e5, 2.5, 'exact F at every prime from 10⁵ to 10⁶', fontsize=7, color='#666666', va='center')
    ax.text(5.5e6, -1.5, 'lowest screened F in each doubling of p', fontsize=7, color='#444444', va='center')
    fig.canvas.draw()
    for fn, col, _, _, label, side, x0, off in lines:
        p1 = ax.transData.transform((x0 / 3, fn(x0 / 3)))
        p2 = ax.transData.transform((x0 * 3, fn(x0 * 3)))
        angle = math.degrees(math.atan2(p2[1] - p1[1], p2[0] - p1[0]))
        ax.text(x0, fn(x0) + off, label, color=col, fontsize=8, rotation=angle, rotation_mode='anchor',
                ha='center', va='baseline' if side == 'above' else 'top')
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'false_step_threshold.png'
    fig.savefig(out)
    print('thresholds c - log(p)/4: false step %.4f, replacement %.4f, parent %.4f' % (c_old, c_new, c_par))


if __name__ == '__main__':
    main()
