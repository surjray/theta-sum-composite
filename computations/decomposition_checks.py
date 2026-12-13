#!/usr/bin/env python3
"""decomposition_checks.py

Numerical checks for Sections 7 to 10 of the note "The theta-function sum S(k) at composite k"
(fifth version): the reciprocity law and the decomposition A(k) = Psi(k) + T(k) at every modulus,
the mean values of A(k) and S(k), the fluctuation term, and the mean square of the fluctuation.

Usage:
    python3 decomposition_checks.py A_values_2_100000.csv [--large] [--save-model FILE.npz]

Requires NumPy only.  --large adds the truncated tangent-sum formula at fourteen moduli between
2.5e5 and 3.3e9.  The whole run takes about 35 seconds on two cores.

Notation (as in the note).  For odd nu >= 3,  F_nu(n) = sum_{t=1}^{(nu-1)/2} tan(pi n t / nu);
    I(lam)   = (1/pi) int_0^oo (cosh w - cosh lam w) / (sinh w sinh lam w) dw     (odd moduli),
    I_e(lam) = (1/pi) int_0^oo tanh(w/2) / sinh(lam w) dw                         (even moduli),
    D(lam)   = (1/pi) int_0^oo tanh(lam w / 2) / sinh w dw = I_e(lam) - I(lam),
    C_m(nu)  = sum_{0<a<m, a odd} cot(pi nu a / 2m),
    Psi(k)   = (2/k) sum_{nu odd < k} cot(pi nu / 2k) I_k(nu/k),   I_k = I (k odd), I_e (k even),
    T(k)     = 2 sum_{3 <= nu < k, nu odd} cot(pi nu / 2k) F_nu(k) / nu,
    sg_k(r)  = 1 if r mod 2k < k, and -1 otherwise  (Section 10).
"""
import math
import sys
import time
from math import gcd

import numpy as np

PI = math.pi
GAMMA = float(np.euler_gamma)
ZETA2 = PI ** 2 / 6
ZETA2P = -0.93754825431584375370          # zeta'(2)
C_I = GAMMA + math.log(4 / PI)            # constant in the expansion of I and I_e
C0 = C_I / 2 + math.log(2) / 6 + 3 / PI ** 2 * ZETA2P
C_P = 2 * GAMMA - 0.5 + 5 / 3 * math.log(2) - ZETA2P / ZETA2
C_Q = C_P - math.log(2)
C_1 = C0 / 2 + 3 / 8 - C_Q / PI ** 2

# ----------------------------------------------------------------------------------------------
# quadrature on [0, oo): Gauss-Legendre with 64 nodes on the panels [0, 1/8], [1/8, 1/4], ...
# ----------------------------------------------------------------------------------------------
_XG, _WG = np.polynomial.legendre.leggauss(64)
_BR = np.concatenate(([0.0], 0.125 * 2.0 ** np.arange(0, 30)))
W_NODES = np.concatenate([0.5 * (b - a) * _XG + 0.5 * (b + a) for a, b in zip(_BR[:-1], _BR[1:])])
W_WEIGHTS = np.concatenate([0.5 * (b - a) * _WG for a, b in zip(_BR[:-1], _BR[1:])])


def inv_sinh(x):
    """1 / sinh(x) for x > 0 without overflow."""
    return 2.0 * np.exp(-x) / (-np.expm1(-2.0 * x))


def coth(x):
    """coth(x) for x > 0 without overflow."""
    return (1.0 + np.exp(-2.0 * x)) / (-np.expm1(-2.0 * x))


def I_even(lam):
    """I_e(lam) for an array of lam > 0."""
    lam = np.atleast_1d(np.asarray(lam, float))
    out = np.empty(len(lam))
    for i in range(0, len(lam), 400):
        L = lam[i:i + 400, None]
        out[i:i + 400] = (np.tanh(W_NODES / 2.0) * inv_sinh(L * W_NODES)) @ W_WEIGHTS / PI
    return out


def I_odd(lam):
    """I(lam) for an array of lam > 0 (product form of the integrand for w <= 20)."""
    lam = np.atleast_1d(np.asarray(lam, float))
    out = np.empty(len(lam))
    small = W_NODES <= 20.0
    for i in range(0, len(lam), 400):
        L = lam[i:i + 400, None]
        with np.errstate(over="ignore", invalid="ignore"):
            f_small = (2.0 * np.sinh((1 + L) * W_NODES / 2) * np.sinh((1 - L) * W_NODES / 2)
                       * inv_sinh(W_NODES) * inv_sinh(L * W_NODES))
            f_big = coth(W_NODES) * inv_sinh(L * W_NODES) - coth(L * W_NODES) * inv_sinh(W_NODES)
        out[i:i + 400] = np.where(small, f_small, f_big) @ W_WEIGHTS / PI
    return out


def D_fun(lam):
    """D(lam) for an array of lam > 0."""
    lam = np.atleast_1d(np.asarray(lam, float))
    return np.array([(np.tanh(l * W_NODES / 2.0) * inv_sinh(W_NODES)) @ W_WEIGHTS / PI for l in lam])


def I_mod(m, lam):
    """The kernel that belongs to the modulus m."""
    return I_even(lam) if m % 2 == 0 else I_odd(lam)


# ----------------------------------------------------------------------------------------------
# finite sums, with exact reduction of the arguments
# ----------------------------------------------------------------------------------------------
def C_direct(m, nu):
    """C_m(nu) = sum over odd a in (0, m) of cot(pi nu a / 2m)."""
    a = np.arange(1, m, 2, dtype=np.int64)
    return float((1.0 / np.tan(PI * ((nu * a) % (2 * m)) / (2 * m))).sum())


def F_nu(nu, n):
    """F_nu(n) = sum_{t=1}^{(nu-1)/2} tan(pi n t / nu)."""
    if nu < 3:
        return 0.0
    t = np.arange(1, (nu - 1) // 2 + 1, dtype=np.int64)
    return float(np.tan(PI * (((n % nu) * t) % nu) / nu).sum())


def F_table(nu):
    """The values F_nu(0), ..., F_nu(nu - 1)."""
    r = np.arange(nu, dtype=np.int64)[:, None]
    t = np.arange(1, (nu - 1) // 2 + 1, dtype=np.int64)[None, :]
    return np.tan(PI * np.arange(nu) / nu)[(r * t) % nu].sum(axis=1)


def Psi(k):
    nus = np.arange(1, k, 2)
    return 2 / k * float(((1 / np.tan(PI * nus / (2 * k))) * I_mod(k, nus / k)).sum())


def T_sum(k, vmax=None):
    """T(k), or its truncation to nu <= vmax."""
    top = k - 1 if vmax is None else min(k - 1, vmax)
    return 2 * sum(F_nu(nu, k) / (nu * math.tan(PI * nu / (2 * k))) for nu in range(3, top + 1, 2))


def tau(n):
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def counts(nu):
    """N(b) = #{(t, y) in [1, M]^2 : 2 t y = b mod nu} and Delta(b) = N(b) - N(-b)."""
    M = (nu - 1) // 2
    t = np.arange(1, M + 1, dtype=np.int64)
    c = np.bincount(((2 * np.outer(t, t)) % nu).ravel(), minlength=nu)
    return c, c - c[(-np.arange(nu)) % nu]


def kloosterman(u, v, q):
    """K(u, v; q) = sum over x mod q, gcd(x, q) = 1, of e((u x + v x^{-1}) / q)."""
    if q == 1:
        return 1.0 + 0j
    x = np.array([x for x in range(1, q) if gcd(x, q) == 1])
    xi = np.array([pow(int(v_), -1, q) for v_ in x])
    return np.exp(2j * PI * (u * x + v * xi) / q).sum()


def pillai_table(n):
    """P(1), ..., P(n) by multiplicativity: P(p^a) = p^a + a (p^a - p^(a-1))."""
    sieve = np.ones(n + 1, bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    P = np.ones(n + 1, dtype=np.float64)
    for p in np.nonzero(sieve)[0]:
        p = int(p)
        pa, a, prev = p, 1, 1
        while pa <= n:
            val = pa + a * (pa - pa // p)
            P[pa::pa] *= val / prev
            prev = val
            pa *= p
            a += 1
    return np.rint(P).astype(np.int64), sieve


def two_adic(n):
    k = np.arange(n + 1, dtype=np.int64)
    v = np.zeros(n + 1, dtype=np.int64)
    t = k.copy()
    t[0] = 1
    while True:
        m = t % 2 == 0
        if not m.any():
            break
        v[m] += 1
        t[m] //= 2
    return v


def prime_factors(n):
    """The distinct prime factors of n."""
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def euler_phi(n):
    out = n
    for p in prime_factors(n):
        out -= out // p
    return out


def theta_fn(n):
    """The sum of log p / (p - 1) over the primes p dividing n."""
    return sum(math.log(p) / (p - 1) for p in prime_factors(n))


def pillai_factored(fact):
    """P(k) for k given as {prime: exponent}."""
    out = 1
    for p, a in fact.items():
        out *= p ** a + a * (p ** a - p ** (a - 1))
    return out


# exact values at large moduli: S(k) as in Table 2 of the note, A(k) from theta_A_single_k.c
def F_inverse_formula(nu, k):
    """Lemma 32: for gcd(nu, 2k) = 1,  F_nu(k) = - sum over odd j < nu of cot(pi j / 2 nu) sg_k(-j nubar),
    where nubar is the inverse of nu modulo 2k."""
    nubar = pow(nu, -1, 2 * k)
    j = np.arange(1, nu, 2, dtype=np.int64)
    rho = (-(j % (2 * k)) * nubar) % (2 * k)
    return -float((np.where(rho <= k - 1, 1.0, -1.0) / np.tan(PI * j / (2 * nu))).sum())


def tau_fast(n):
    out, d = 0, 1
    while d * d <= n:
        if n % d == 0:
            out += 1 if d * d == n else 2
        d += 1
    return out


def kloosterman_all(c):
    """|K(u, v; c)| for all u, v modulo c, by a two-dimensional discrete Fourier transform."""
    M = np.zeros((c, c))
    for x in range(c):
        if gcd(x, c) == 1:
            M[x, pow(x, -1, c) if c > 1 else 0] = 1.0
    return np.abs(np.fft.fft2(M))


def half_interval_fourth_moment(p):
    """(4p/(p-1)) * sum over odd characters chi mod p of |sum_{t < p/2} chi(t)|^4, divided by p^3 (p prime)."""
    fac, m, q = [], p - 1, 2
    while q * q <= m:
        if m % q == 0:
            fac.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        fac.append(m)
    g = 2
    while any(pow(g, (p - 1) // f, p) == 1 for f in fac):
        g += 1
    pw = np.empty(p - 1, dtype=np.int64)
    pw[0], n = 1, 1
    while n < p - 1:
        m = min(n, p - 1 - n)
        pw[n:n + m] = pw[:m] * pow(g, n, p) % p
        n += m
    sums = np.fft.fft((pw <= (p - 1) // 2).astype(np.float64))
    return 4 * p / (p - 1) * float((np.abs(sums[1::2]) ** 4).sum()) / p ** 3


LARGE_S = [
    (255255, {3: 1, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1}, -3115682),
    (4849845, {3: 1, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1}, -143828928),
    (111546435, {3: 1, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1}, -7254572114),
    (223092870, {2: 1, 3: 1, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1}, -14467970153),
    (3234846615, {3: 1, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1, 29: 1}, -442140174010),
    (4782969, {3: 14}, 17089288),
    (2097152, {2: 21}, 14969103),
    (3992003, {1997: 1, 1999: 1}, 25892038),
]
LARGE_A = [
    (334639304, {2: 3, 41829913: 1}, 2498007288),
    (669278609, {669278609: 1}, 5273986384),
    (669278611, {67: 1, 9989233: 1}, 8526653218),
    (1673196524, {2: 2, 347: 1, 1205473: 1}, 13606850196),
    (3346393049, {52627: 1, 63587: 1}, 28580992356),
    (3346393051, {353: 1, 1637: 1, 5791: 1}, 47302414182),
]


def twice_B(k, fact):
    """2 B(k) as an integer, where B(k) = k - 1 + [k odd]/2 - P(k) / (v2(k) + 2)."""
    e = fact.get(2, 0)
    P = pillai_factored(fact)
    if e == 0:
        return 2 * (k - 1) + 1 - P
    assert (2 * P) % (e + 2) == 0
    return 2 * (k - 1) - 2 * P // (e + 2)


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    path = argv[1]
    large = "--large" in argv
    save = argv[argv.index("--save-model") + 1] if "--save-model" in argv else None
    t_start = time.time()
    raw = np.loadtxt(path, delimiter=",", skiprows=1, dtype=np.int64)
    N = int(raw[:, 0].max())
    A = np.zeros(N + 1, dtype=np.int64)
    A[raw[:, 0]] = raw[:, 1]
    print(f"table: A(k) for 2 <= k <= {N}")
    print(f"constants: c_I = {C_I:.10f}, c0 = {C0:.12f}, c_P = {C_P:.6f}, c_Q = {C_Q:.6f}, "
          f"c0/2 - 1/8 = {C0 / 2 - 1 / 8:.6f}, 1/4 - 1/pi^2 = {0.25 - 1 / PI ** 2:.6f}, c1 = {C_1:.6f}")

    # ------------------------------------------------------------------ Section 7
    print("\n[1] Reciprocity law at every modulus: C_m(nu) = (m/nu) F_nu(m) + I_m(nu/m)")
    worst = (0.0, 0, 0)
    n_pairs = n_noncop = n_big = 0
    for m in range(2, 61):
        nus = np.arange(1, 2 * m + 6, 2)
        Iv = I_mod(m, nus / m)
        for nu, iv in zip(nus, Iv):
            err = abs(C_direct(m, int(nu)) - (m / nu * F_nu(int(nu), m) + iv))
            n_pairs += 1
            n_noncop += gcd(int(nu), m) > 1
            n_big += nu > m
            if err > worst[0]:
                worst = (err, m, int(nu))
    print(f"    all 2 <= m <= 60, odd nu <= 2m + 5: {n_pairs} pairs ({n_noncop} with gcd(nu, m) > 1, {n_big} with nu > m); "
          f"largest error {worst[0]:.1e} at (m, nu) = ({worst[1]}, {worst[2]})")
    print(f"    I(1/3) - cot(pi/6) = {I_odd(1 / 3)[0] - math.sqrt(3):+.1e};  I_e(1/2) - 1 = {I_even(0.5)[0] - 1:+.1e};  I(1) = {I_odd(1.0)[0]:+.1e}")

    print("\n[2] The kernels: I_e = I + D, 0 <= pi D(lam) <= pi^2 lam / 8, and")
    print("    pi I(lam) = (log(1/lam) + c_I)/lam + r(lam) with |r_e| <= 1.07 lam, |r_o| <= 1.87 lam on (0, 1]")
    grid = np.concatenate((np.geomspace(1e-4, 1e-2, 40), np.linspace(0.0101, 1.0, 400)))
    ie, io, dd = I_even(grid), I_odd(grid), D_fun(grid)
    main_t = (np.log(1 / grid) + C_I) / grid
    re, ro = (PI * ie - main_t) / grid, (PI * io - main_t) / grid
    print(f"    max |I_e - I - D| = {np.abs(ie - io - dd).max():.1e};  pi D / lam in [{(PI * dd / grid).min():.4f}, {(PI * dd / grid).max():.4f}], pi^2/8 = {PI ** 2 / 8:.4f}")
    print(f"    r_e / lam in [{re.min():.4f}, {re.max():.4f}] (pi^2/36 = {PI ** 2 / 36:.4f});  r_o / lam in [{ro.min():.4f}, {ro.max():.4f}] (-7 pi^2/72 = {-7 * PI ** 2 / 72:.4f})")
    xs = 40.0
    br = np.concatenate(([0.0], np.geomspace(1e-3, xs, 60)))
    val = sum(0.5 * (b - a) * np.dot(_WG, np.tanh((0.5 * (b - a) * _XG + 0.5 * (b + a)) / 2) / (0.5 * (b - a) * _XG + 0.5 * (b + a)))
              for a, b in zip(br[:-1], br[1:]))
    print(f"    int_0^40 tanh(w/2)/w dw - log 40 = {val - math.log(xs):.10f};  gamma + log(2/pi) = {GAMMA + math.log(2 / PI):.10f}")

    print("\n[3] Decomposition A(k) = Psi(k) + T(k) and the size of Psi(k) - (k/2) log k - c0 k")
    worst_dec = 0.0
    dev = {}
    for k in range(2, 301):
        p = Psi(k)
        worst_dec = max(worst_dec, abs(p + T_sum(k) - A[k]))
        dev[k] = p - k / 2 * math.log(k) - C0 * k
    ks = np.arange(2, 301)
    dv = np.array([dev[k] for k in ks])
    print(f"    every 2 <= k <= 300: largest |A - Psi - T| = {worst_dec:.1e}")
    print(f"    Psi(k) - (k/2) log k - c0 k: odd k in [{dv[ks % 2 == 1].min():.4f}, {dv[ks % 2 == 1].max():.4f}], "
          f"even k in [{dv[ks % 2 == 0].min():.4f}, {dv[ks % 2 == 0].max():.4f}]  (bound of the note: 3/2 in absolute value)")
    for k in (1000, 1001, 10000, 10001, 100000, 100001):
        print(f"    k = {k}: {Psi(k) - k / 2 * math.log(k) - C0 * k:+.5f}")
    for k in (1001, 3465, 4096, 10000):
        print(f"    k = {k}: A - Psi - T = {A[k] - Psi(k) - T_sum(k):+.1e}")
    worst_theta = 0.0
    for m in range(2, 3001):
        a = np.arange(1, m, 2)
        c_m = float((1 / np.tan(PI * a / (2 * m))).sum())
        worst_theta = max(worst_theta, abs((c_m - m / PI * (math.log(m) + C_I)) * m))
    kt = raw[:, 0]
    ratio = raw[:, 1] / (2 / PI ** 2 * kt * (np.log(kt) + C_I) ** 2 + 1)
    print(f"    C(m) = (m/pi)(log m + c_I) + theta_m/m: largest |theta_m| for 2 <= m <= 3000 is {worst_theta:.4f} (bound of the note: 0.6)")
    print(f"    A(k) / ((2/pi^2) k (log k + c_I)^2 + 1) is at most {ratio.max():.4f} for k <= {N}, attained at k = {kt[np.argmax(ratio)]}")

    # ------------------------------------------------------------------ Section 8
    print("\n[4] F_nu as a sine transform, for every odd nu from 3 to 201")
    w1 = w3 = w4 = w5 = 0.0
    ratio_max = 0.0
    phi_bad = 0
    for nu in range(3, 202, 2):
        M = (nu - 1) // 2
        n = np.arange(nu)
        F = F_table(nu)
        y = np.arange(1, M + 1)
        w1 = max(w1, np.abs(np.tan(PI * n / nu) + 2 * np.sin(4 * PI * np.outer(n, y) / nu).sum(axis=1)).max())
        _, Dl = counts(nu)
        sinm = np.sin(2 * PI * np.outer(n, n) / nu)
        w3 = max(w3, np.abs(F + sinm @ Dl).max())
        w4 = max(w4, abs((F ** 2).sum() - nu * (Dl.astype(float) ** 2).sum()) / nu ** 3)
        phi = np.zeros(nu)
        phi[1:M + 1] = 1
        phi[M + 1:] = -1
        if nu <= 61:
            tt, yy = np.meshgrid(n, n, indexing="ij")
            D2 = np.bincount(((2 * tt * yy) % nu).ravel(), weights=(phi[tt] * phi[yy]).ravel(), minlength=nu) / 2
            w5 = max(w5, np.abs(D2 - Dl).max())
        Phi = np.array([(phi * np.exp(2j * PI * m * n / nu)).sum() for m in range(nu)])
        mm = np.where(n <= M, n, n - nu)
        phi_bad += int(np.any(np.abs(Phi[1:]) > nu / np.abs(mm[1:]) + 1e-9))
        ratio_max = max(ratio_max, np.abs(Dl).max() / (2 * tau(nu) ** 3 * (1 + math.log(nu)) ** 2 * math.sqrt(nu)))
    print(f"    tan(pi a/nu) = -2 sum_y sin(4 pi a y/nu): error {w1:.1e};  F_nu(n) = -sum_b Delta(b) sin(2 pi n b/nu): error {w3:.1e}")
    print(f"    Delta(b) = (1/2) sum_(2ty = b) sigma(t) sigma(y) (nu <= 61): error {w5:.1e};  Parseval, relative error {w4:.1e}")
    print(f"    |sigma^(m)| <= nu/|m| fails for {phi_bad} moduli;  max |Delta(b)| / (2 tau^3 (1 + log nu)^2 sqrt(nu)) = {ratio_max:.4f}")

    print("\n[5] W(m, n; b) as a sum of Kloosterman sums, and Weil's bound")
    for nu in (9, 15, 21, 45):
        res = np.arange(nu)
        tt, yy = np.meshgrid(res, res, indexing="ij")
        bb = (2 * tt * yy) % nu
        worst_w = 0.0
        for b in range(nu):
            mask = bb == b
            ts, ys = tt[mask], yy[mask]
            for m in range(nu):
                for n_ in range(nu):
                    brute = np.exp(2j * PI * (m * ts + n_ * ys) / nu).sum()
                    form = 0j
                    for d in range(1, nu + 1):
                        if nu % d == 0 and b % d == 0 and n_ % d == 0:
                            q = nu // d
                            form += d * kloosterman(m, (n_ // d) * (b // d) * pow(2, -1, q) if q > 1 else 0, q)
                    worst_w = max(worst_w, abs(brute - form))
        print(f"    nu = {nu}: all b, m, n: largest |W - formula| = {worst_w:.1e}")
    worstq = (0, 0.0)
    for q in range(3, 152, 2):
        x = np.array([x for x in range(1, q) if gcd(x, q) == 1])
        xi = np.array([pow(int(v_), -1, q) for v_ in x])
        E1 = np.exp(2j * PI * np.outer(np.arange(q), x) / q)
        E2 = np.exp(2j * PI * np.outer(np.arange(q), xi) / q)
        Kmat = np.abs(E1 @ E2.T)
        g = np.gcd(np.gcd.outer(np.arange(q), np.arange(q)), q)
        r = (Kmat / (tau(q) * np.sqrt(g * q))).max()
        if r > worstq[1]:
            worstq = (q, r)
    print(f"    |K(u, v; q)| <= tau(q) gcd(u, v, q)^(1/2) q^(1/2): all odd q <= 151, all u, v: largest ratio {worstq[1]:.4f} at q = {worstq[0]}")

    print("\n[6] Size of Delta, of the partial sums and of the mean square of F_nu")
    print("    nu      tau   max|Delta|/sqrt(nu)   max |partial sum| / nu^(3/2)   sum F^2 / nu^3")
    for nu in (101, 105, 315, 1001, 1009, 3465, 10007, 15015):
        _, Dl = counts(nu)
        if nu <= 3465:
            F = F_table(nu)
        else:
            n = np.arange(nu)
            F = -np.array([np.dot(Dl, np.sin(2 * PI * ((k_ * n) % nu) / nu)) for k_ in range(nu)])
        pre = np.concatenate(([0.0], np.cumsum(F)))
        print(f"    {nu:6d}  {tau(nu):3d}   {np.abs(Dl).max() / math.sqrt(nu):8.3f}              {(pre.max() - pre.min()) / nu ** 1.5:8.4f}                     {(F ** 2).sum() / nu ** 3:.4f}")

    print("\n[7] Mean values")
    NQ = 4_000_000
    Pi_, _ = pillai_table(NQ)
    assert Pi_[12] == 40 and Pi_[15] == 45 and Pi_[945] == 9477
    v2 = two_adic(NQ)
    kq = np.arange(NQ + 1, dtype=np.int64)
    Q = Pi_ / (v2 + 2.0)
    Q[0] = 0.0
    cum = np.cumsum(Q)
    cum_odd = np.cumsum(np.where(kq % 2 == 1, Pi_, 0).astype(np.float64))
    print("    sum_{k<=x} P(k)/(v2(k)+2) - (x^2/pi^2)(log x + c_Q), and sum over odd m <= x of P(m) - (x^2/pi^2)(log x + c_P), divided by x^(3/2):")
    for x in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 2 * 10 ** 6, 4 * 10 ** 6):
        e1 = cum[x] - x * x / PI ** 2 * (math.log(x) + C_Q)
        e2 = cum_odd[x] - x * x / PI ** 2 * (math.log(x) + C_P)
        print(f"      x = {x:8d}: {e1 / x ** 1.5:+.5f}   {e2 / x ** 1.5:+.5f}")
    xs = np.arange(1000, NQ + 1, 997)
    d1 = (cum[xs] - xs.astype(float) ** 2 / PI ** 2 * (np.log(xs) + C_Q)) / xs ** 1.5
    print(f"      every 997th x in [1000, 4e6]: first quotient in [{d1.min():.4f}, {d1.max():.4f}]")
    wrong = 2 * GAMMA - 0.5 + 5 / 3 * math.log(2) - 6 * ZETA2P
    print(f"      with -36 zeta'(2) in place of -36 zeta'(2)/pi^2 the constant c_P would be {wrong:.4f}; at x = 10^6 the odd sum minus that main term is {(cum_odd[10 ** 6] - 1e12 / PI ** 2 * (math.log(1e6) + wrong)) / 1e12:+.4f} x^2")
    ks = np.arange(N + 1, dtype=np.int64)
    B = np.where(ks % 2 == 1, ks - (Pi_[:N + 1] + 1) // 2, ks - 1 - Pi_[:N + 1] // (v2[:N + 1] + 2))
    B[:2] = 0
    S = A + B
    assert S[7] == 10 and S[945] == -296 and S[10395] == -40726 and S[75075] == -610774
    cumA, cumS = np.cumsum(A.astype(np.float64)), np.cumsum(S.astype(np.float64))
    cA, cL = C0 / 2 - 1 / 8, 0.25 - 1 / PI ** 2
    print("    sum_{2<=k<=x} A(k) and S(k) against the main terms of the note:")
    print("      x        sum A          main term          error/x^(3/2)  error/(x log x)   sum S          main term          error/x^(3/2)")
    for x in (100, 1000, 10000, 30000, 100000):
        mA = x * x / 4 * math.log(x) + cA * x * x
        mS = cL * x * x * math.log(x) + C_1 * x * x
        print(f"      {x:6d}  {int(cumA[x]):12d}  {mA:16.1f}   {(cumA[x] - mA) / x ** 1.5:+.4f}        {(cumA[x] - mA) / (x * math.log(x)):+.3f}          {int(cumS[x]):12d}  {mS:16.1f}   {(cumS[x] - mS) / x ** 1.5:+.4f}")
    xs = np.arange(200, N + 1)
    dA = cumA[xs] - (xs ** 2 / 4 * np.log(xs) + cA * xs.astype(float) ** 2)
    dS = cumS[xs] - (cL * xs.astype(float) ** 2 * np.log(xs) + C_1 * xs.astype(float) ** 2)
    print(f"      all 200 <= x <= {N}: (sum A - main)/x^(3/2) in [{(dA / xs ** 1.5).min():.4f}, {(dA / xs ** 1.5).max():.4f}], "
          f"(sum S - main)/x^(3/2) in [{(dS / xs ** 1.5).min():.4f}, {(dS / xs ** 1.5).max():.4f}]")
    print(f"      (sum A - main)/(x log x) in [{(dA / (xs * np.log(xs))).min():.3f}, {(dA / (xs * np.log(xs))).max():.3f}]")
    neg = S[2:] < 0
    print(f"      S(k) < 0 for {int(neg.sum())} of the {N - 1} moduli; sum of the negative values / sum of all = {S[2:][neg].sum() / S[2:].sum():+.4f}")

    # ------------------------------------------------------------------ Section 9
    print("\n[8] The fluctuation term")
    QMAX = 1001
    Fstar = {}
    for q in range(3, QMAX + 1, 2):
        t = np.array([t for t in range(1, (q - 1) // 2 + 1) if gcd(t, q) == 1], dtype=np.int64)
        r = np.arange(q, dtype=np.int64)[:, None]
        Fstar[q] = np.tan(PI * np.arange(q) / q)[(r * t[None, :]) % q].sum(axis=1)
    worst_id = 0.0
    for k in (45, 105, 256, 1001, 2310):
        lhs = T_sum(k) / k
        rhs = 0.0
        for q in range(3, k, 2):
            j = np.arange(1, (k - 1) // q + 1, 2)
            wq = 2 / k * float((1 / (np.tan(PI * j * q / (2 * k)) * j * q)).sum())
            tq = np.array([t for t in range(1, (q - 1) // 2 + 1) if gcd(t, q) == 1], dtype=np.int64)
            rhs += wq * float(np.tan(PI * (((k % q) * tq) % q) / q).sum())
        worst_id = max(worst_id, abs(lhs - rhs))
    print(f"    T(k)/k = sum_q w_q(k) F*_q(k) at k = 45, 105, 256, 1001, 2310: largest error {worst_id:.1e}")
    w_lo, w_hi = math.inf, -math.inf
    for k in (10, 45, 100, 101, 1000, 1001, 30030):
        for q in range(3, k, 2):
            j = np.arange(1, (k - 1) // q + 1, 2)
            wq = 2 / k * float((1 / (np.tan(PI * j * q / (2 * k)) * j * q)).sum()) if len(j) else 0.0
            d = (PI / (2 * q * q) - wq) * q * k
            w_lo, w_hi = min(w_lo, d), max(w_hi, d)
    print(f"    (pi/(2 q^2) - w_q(k)) q k lies in [{w_lo:.3f}, {w_hi:.3f}] for k = 10, 45, 100, 101, 1000, 1001, 30030 and all q (the note proves [0, 4])")
    bad_ext, worst_f1 = 0, 0.0
    for q, tab in Fstar.items():
        if not (int(np.argmax(tab)) == 1 and int(np.argmin(tab)) == q - 1):
            bad_ext += 1
        worst_f1 = max(worst_f1, abs(tab[1] - euler_phi(q) / PI * (math.log(q) + C_I + theta_fn(q))))
    print(f"    odd q <= {QMAX} for which F*_q is not largest at 1 and smallest at -1: {bad_ext}")
    print(f"    largest |F*_q(1) - (phi(q)/pi)(log q + c_I + sum over p | q of log p/(p-1))| for odd q <= {QMAX}: {worst_f1:.4f}")
    for q_top in (25, 101, 1001):
        s_top = sum(PI / 2 * Fstar[q][1] / q ** 2 for q in range(3, q_top + 1, 2))
        print(f"    model at k = 1 modulo every odd q <= {q_top}: {s_top:.4f};  (log Q)^2/pi^2 = {math.log(q_top) ** 2 / PI ** 2:.4f}")
    k0 = 2500
    kk = np.arange(k0 + 1, N + 1)
    Fk = A[kk] / kk - 0.5 * np.log(kk) - C0
    is_prime = np.ones(N + 1, bool)
    is_prime[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i::i] = False
    pr = is_prime[kk]
    pred = np.zeros(len(kk))
    snaps = {}
    print(f"    periodic model  M_Q(k) = (pi/2) sum over odd 3 <= q <= Q of F*_q(k)/q^2,  {k0} < k <= {N}  ({len(kk)} moduli, {int(pr.sum())} primes)")
    print("      Q      corr(F, M_Q)   sd(F - M_Q)   sd(M_Q)   | primes: corr   sd(F - M_Q)")
    for q in range(3, QMAX + 1, 2):
        pred += PI / 2 * Fstar[q][kk % q] / q ** 2
        if q in (5, 15, 51, 101, 201, 501, 1001):
            snaps[q] = pred.copy()
            print(f"      {q:5d}  {np.corrcoef(Fk, pred)[0, 1]:.4f}         {np.std(Fk - pred):.4f}        {np.std(pred):.4f}    |         {np.corrcoef(Fk[pr], pred[pr])[0, 1]:.4f}  {np.std(Fk[pr] - pred[pr]):.4f}")
    print(f"      sd of F: {np.std(Fk):.4f} (all), {np.std(Fk[pr]):.4f} (primes);  mean of F: {np.mean(Fk):+.5f}")
    i_min, i_max = int(np.argmin(Fk)), int(np.argmax(Fk))
    print(f"      extremes of F for {k0} < k <= {N}: min {Fk[i_min]:+.3f} at k = {kk[i_min]} (model {snaps[1001][i_min]:+.3f}), max {Fk[i_max]:+.3f} at k = {kk[i_max]} (model {snaps[1001][i_max]:+.3f})")
    sign_model = (0.5 * np.log(kk) + C0 + 1 + snaps[1001] - Pi_[kk] / (kk * (v2[kk] + 2.0))) < 0
    sign_true = S[kk] < 0
    sign_flat = (0.5 * np.log(kk) + C0 + 1 - Pi_[kk] / (kk * (v2[kk] + 2.0))) < 0
    print(f"      sign of S(k): model with Q = 1001 wrong for {int((sign_model != sign_true).sum())} moduli, F = 0 wrong for {int((sign_flat != sign_true).sum())}; S(k) < 0 for {int(sign_true.sum())}")

    # ------------------------------------------------------------------ Section 10
    print("\n[9] The mean square of the fluctuation, and almost all moduli")
    rng = np.random.default_rng(20261213)
    worst, n_pairs = 0.0, 0
    for _ in range(4000):
        k = int(rng.integers(2, 4000))
        nu = int(rng.integers(1, 3000)) * 2 + 1
        if gcd(nu, 2 * k) != 1:
            continue
        direct = F_nu(nu, k)
        worst = max(worst, abs(direct - F_inverse_formula(nu, k)) / max(1.0, abs(direct)))
        n_pairs += 1
    print(f"    Lemma 32, F_nu(k) through the inverse of nu modulo 2k: {n_pairs} random pairs with gcd(nu, 2k) = 1, nu < 6000, k < 4000; largest relative difference {worst:.1e}")
    worst_sq, worst_b = 0.0, 0.0
    for k in (1009, 4096, 10007, 30030, 65536, 100003):
        units = np.array([v for v in range(1, k, 2) if gcd(v, k) == 1], dtype=np.int64)
        inv = np.array([pow(int(v), -1, 2 * k) for v in units], dtype=np.int64)
        t2k = tau_fast(2 * k)
        for j in (1, 3, 5, 15, 105, 1001):
            if j >= k:
                continue
            pre = np.concatenate(([0], np.cumsum(np.where((-(j * inv)) % (2 * k) <= k - 1, 1, -1))))
            span = float(pre.max() - pre.min())
            worst_sq = max(worst_sq, span / math.sqrt(k))
            worst_b = max(worst_b, span / (t2k ** 2 * (1 + math.log(k)) * (gcd(j, k) + math.sqrt(2 * k) * (2 + math.log(k)))))
    print(f"    Lemma 33, sums of sg_k(-j nubar) over intervals, k = 1009, 4096, 10007, 30030, 65536, 100003 and j = 1, 3, 5, 15, 105, 1001: at most {worst_sq:.2f} k^(1/2), and at most {worst_b:.4f} times the bound of the lemma")
    print("    Proposition 34, tail(Y) = 2 sum over odd nu in (Y, k) of cot(pi nu/2k) F_nu(k)/nu:")
    print("          k   tau(2k)   T(k)/k   tail/k at Y = k^0.5, k^0.6, k^0.75      sup_Y |tail(Y)| Y / k^1.5   (same, Y >= k^0.5)")
    sup_all = 0.0
    for k in (1009, 3465, 4096, 10007, 15015, 30030, 32768, 50021):
        nus = np.arange(3, k, 2)
        a = np.array([2 / math.tan(PI * v / (2 * k)) * F_nu(int(v), k) / v for v in nus])
        tail = np.cumsum(a[::-1])[::-1]                    # tail[i] = sum over nu >= nus[i]
        cols = []
        for th in (0.5, 0.6, 0.75):
            i = int(np.searchsorted(nus, k ** th, side="right"))
            cols.append(tail[i] / k)
        sup1 = float(np.max(np.abs(tail) * nus / k ** 1.5))
        sel = nus >= k ** 0.5
        sup2 = float(np.max(np.abs(tail[sel]) * nus[sel] / k ** 1.5))
        sup_all = max(sup_all, sup1)
        print(f"      {k:6d}   {tau_fast(2 * k):4d}    {a.sum() / k:+.4f}   " + "  ".join(f"{c:+.5f}" for c in cols) + f"        {sup1:.4f}                      {sup2:.4f}")
    print(f"      largest value of sup_Y |tail(Y)| Y / k^1.5: {sup_all:.4f}  (the proposition proves at most 2 tau(2k)^2 (2 + log k)^3)")
    worst, cache = 0.0, {}
    for _ in range(3000):
        v1 = int(rng.integers(1, 150)) * 2 + 1
        v2_ = v1 if rng.random() < 0.15 else int(rng.integers(1, 150)) * 2 + 1
        if rng.random() < 0.3 and 3 * v1 < 400:
            v2_ = 3 * v1
        for v in (v1, v2_):
            if v not in cache:
                cache[v] = (F_table(v), float(np.abs(counts(v)[1]).max()))
        (f1, d1), (f2, d2) = cache[v1], cache[v2_]
        K0, n_terms = int(rng.integers(0, 5000)), int(rng.integers(1, 20000))
        ks = np.arange(K0 + 1, K0 + n_terms + 1)
        lhs = abs(float((f1[ks % v1] * f2[ks % v2_]).sum()))
        worst = max(worst, lhs / (d1 * d2 * (gcd(v1, v2_) * n_terms + v1 * v2_ * (1 + math.log(v1 * v2_)))))
    print(f"    Lemma 35, with max |Delta| in place of the bound of Lemma 24: 3000 random (nu, nu', interval); largest quotient of the two sides {worst:.4f}")
    worst_all, worst_even = (0.0, 0), (0.0, 0)
    for c in range(2, 257):
        K = kloosterman_all(c)
        idx = np.arange(c)
        g3 = np.gcd(np.gcd(idx[:, None], idx[None, :]), c)
        ratio = float((K / (tau_fast(c) * np.sqrt(g3 * c))).max())
        if ratio > worst_all[0]:
            worst_all = (ratio, c)
        if c % 2 == 0 and ratio > worst_even[0]:
            worst_even = (ratio, c)
    print(f"    bound of Weil and Estermann, all moduli 2 <= c <= 256 and all u, v: largest |K| / (tau(c) gcd(u,v,c)^(1/2) c^(1/2)) = {worst_all[0]:.4f} at c = {worst_all[1]}; over even c: {worst_even[0]:.4f} at c = {worst_even[1]}")
    k_all = np.arange(2, N + 1)
    dev = A[k_all] - 0.5 * k_all * np.log(k_all) - C0 * k_all
    F_all = dev / k_all
    tau_tab = np.zeros(N + 1, dtype=np.int64)
    for d in range(1, N + 1):
        tau_tab[d::d] += 1
    delta0 = 1 - (1 + math.log(math.log(2))) / math.log(2)
    theta0 = -math.log(math.log(2)) / math.log(2)
    print(f"    Theorem 36 and Corollary 37 (delta_0 = {delta0:.6f}, theta_0 = {theta0:.6f}):")
    print("           x   sum (A - k/2 log k - c0 k)^2 / x^3   sum F^2 / x   #{A <= 0}   #{S <= 0}   share    share * (log x)^delta_0   sum tau^theta_0 / (x (log x)^(1/log 2 - 1))")
    for x in (10 ** 3, 10 ** 4, 10 ** 5):
        if x > N:
            continue
        m = k_all <= x
        neg_s = int((S[2:x + 1] <= 0).sum())
        rankin = float((tau_tab[1:x + 1] ** theta0).sum()) / (x * math.log(x) ** (1 / math.log(2) - 1))
        print(f"      {x:6d}   {float((dev[m] ** 2).sum()) / x ** 3:.4f}                               {float((F_all[m] ** 2).sum()) / x:.4f}        {int((A[2:x + 1] <= 0).sum()):4d}        {neg_s:5d}       {neg_s / x:.4f}   {neg_s / x * math.log(x) ** delta0:.4f}                    {rankin:.4f}")
    big_T = [(T_, int((np.abs(F_all) > T_).sum())) for T_ in (1.0, 1.5, 2.0)]
    print(f"      number of k <= {N} with |F(k)| > 1, 1.5, 2: " + ", ".join(str(c) for _, c in big_T) + f";  sum of F^2 over all k: {float((F_all ** 2).sum()):.1f}")
    best = (0.0, 0)
    for v in range(3, 1002, 2):
        msq = float((counts(v)[1].astype(np.float64) ** 2).sum()) / v ** 2      # = sum_n F_v(n)^2 / v^3
        if msq > best[0]:
            best = (msq, v)
    print(f"    sum over n mod nu of F_nu(n)^2 / nu^3, every odd nu <= 1001: largest value {best[0]:.4f}, at nu = {best[1]}")
    for p in (101, 1009):
        print(f"    prime nu = {p}: sum over n of F_p(n)^2 / p^3 = {float((F_table(p) ** 2).sum()) / p ** 3:.10f}; through the characters: {half_interval_fourth_moment(p):.10f}")
    print("    the same quotient through the characters: " + ", ".join(f"{half_interval_fourth_moment(p):.5f} (p = {p})" for p in (10007, 100003, 1000003)))

    big_rows = []
    if large:
        print("\n[10] Large moduli: exact F(k) against the truncated formula T_V(k)/k, V = 30001")
        rows = []
        for k, fact, s in LARGE_S:
            twoB = twice_B(k, fact)
            a_val = (2 * s - twoB) // 2
            assert (2 * s - twoB) % 2 == 0
            rows.append((k, fact, a_val, s, "S"))
        for k, fact, a_val in LARGE_A:
            twoB = twice_B(k, fact)
            assert (2 * a_val + twoB) % 2 == 0
            rows.append((k, fact, a_val, (2 * a_val + twoB) // 2, "A"))
        assert dict((r[0], r[2]) for r in rows)[111546435] == 1071373014
        V = 30001
        print("      k            A(k)            S(k)             A/k       F exact    F from nu <= V   difference")
        errs = []
        for k, fact, a_val, s_val, src in rows:
            f_exact = a_val / k - 0.5 * math.log(k) - C0
            tot = 0.0
            for nu in range(3, V + 1, 2):
                tot += F_nu(nu, k) / (nu * math.tan(PI * nu / (2 * k)))
            f_pred = 2 * tot / k
            errs.append(f_exact - f_pred)
            big_rows.append((k, a_val, s_val, f_exact, f_pred))
            print(f"      {k:11d}  {a_val:14d}  {s_val:15d}  {a_val / k:9.4f}  {f_exact:+.4f}    {f_pred:+.4f}          {f_exact - f_pred:+.4f}")
        errs = np.array(errs)
        print(f"      root mean square difference: {np.sqrt((errs ** 2).mean()):.4f} (all 14), {np.sqrt((errs[8:] ** 2).mean()):.4f} (the last six); largest {np.abs(errs).max():.4f}")
    if save:
        np.savez(save, kk=kk, Fk=Fk, M5=snaps[5], M15=snaps[15], M1001=snaps[1001],
                 big=np.array([(r[0], r[3], r[4]) for r in big_rows], dtype=float))
        print(f"\nmodel values saved to {save}")
    print(f"\ndone in {time.time() - t_start:.0f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
