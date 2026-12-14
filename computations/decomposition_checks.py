#!/usr/bin/env python3
"""decomposition_checks.py

Numerical checks for Sections 7 to 12 of the note "The theta-function sum S(k) at composite k"
(sixth version): the reciprocity law and the decomposition A(k) = Psi(k) + T(k) at every modulus,
the mean values of A(k) and S(k), the fluctuation term, the mean square of the fluctuation, its
mean values on residue classes of the modulus, and the number of negative values of S(k).

Usage:
    python3 decomposition_checks.py A_values_2_100000.csv [--large] [--save-model FILE.npz]

Requires NumPy only.  --large adds the truncated tangent-sum formula at fourteen moduli between
2.5e5 and 3.3e9.  The whole run takes about 40 seconds on two cores.

Notation (as in the note).  For odd nu >= 3,  F_nu(n) = sum_{t=1}^{(nu-1)/2} tan(pi n t / nu);
    I(lam)   = (1/pi) int_0^oo (cosh w - cosh lam w) / (sinh w sinh lam w) dw     (odd moduli),
    I_e(lam) = (1/pi) int_0^oo tanh(w/2) / sinh(lam w) dw                         (even moduli),
    D(lam)   = (1/pi) int_0^oo tanh(lam w / 2) / sinh w dw = I_e(lam) - I(lam),
    C_m(nu)  = sum_{0<a<m, a odd} cot(pi nu a / 2m),
    Psi(k)   = (2/k) sum_{nu odd < k} cot(pi nu / 2k) I_k(nu/k),   I_k = I (k odd), I_e (k even),
    T(k)     = 2 sum_{3 <= nu < k, nu odd} cot(pi nu / 2k) F_nu(k) / nu,
    sg_k(r)  = 1 if r mod 2k < k, and -1 otherwise  (Section 10),
    m(c; q)  = the mean value of F(k) = A(k)/k - (1/2) log k - c0 over k = c mod q  (Section 11).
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
    """The values F_nu(0), ..., F_nu(nu - 1), computed in blocks of rows."""
    if nu < 3:
        return np.zeros(max(nu, 1))
    tanv = np.tan(PI * np.arange(nu) / nu)
    t = np.arange(1, (nu - 1) // 2 + 1, dtype=np.int64)[None, :]
    out = np.empty(nu)
    step = max(1, 4_000_000 // t.shape[1])
    for a in range(0, nu, step):
        r = np.arange(a, min(nu, a + step), dtype=np.int64)[:, None]
        out[a:a + step] = tanv[(r * t) % nu].sum(axis=1)
    return out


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


def mobius_table(n):
    """mu(0), ..., mu(n) as small integers."""
    sieve = np.ones(n + 1, bool)
    sieve[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    mu = np.ones(n + 1, dtype=np.int8)
    for p in np.nonzero(sieve)[0]:
        p = int(p)
        mu[p::p] *= -1
        if p * p <= n:
            mu[p * p::p * p] = 0
    return mu


def odd_prime_divisors(n):
    out = []
    while n % 2 == 0:
        n //= 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        out.append(n)
    return out


class ClassMeans:
    """The mean value m(c; q) of Section 11, formula (13), with the sum over f cut at f_max."""

    def __init__(self, f_max=1_000_001):
        mu = mobius_table(f_max)
        self.f_odd = np.arange(1, f_max + 1, 2, dtype=np.int64)
        self.w_odd = mu[self.f_odd] / self.f_odd.astype(float) ** 2
        self.tables = {}

    def table(self, nu):
        if nu not in self.tables:
            self.tables[nu] = F_table(nu)
        return self.tables[nu]

    def C(self, d):
        """C(d) = F_d(1)."""
        return float(self.table(d)[1])

    def odd_divisors(self, q):
        while q % 2 == 0:
            q //= 2
        return [d for d in range(3, q + 1, 2) if q % d == 0], q

    def m(self, c, q):
        divs, q1 = self.odd_divisors(q)
        tot = 0.0
        for d in divs:
            w = self.w_odd.copy()
            z = PI ** 4 / 64
            for p in odd_prime_divisors(q1 // d):
                w[self.f_odd % p == 0] = 0.0
                z *= (1 - p ** -2) ** 2
            tot += z / d ** 2 * float((w * self.table(d)[(c * self.f_odd) % d]).sum())
        return 4 / PI * tot

    def Sigma(self, q):
        return sum(self.C(d) / d ** 2 for d in self.odd_divisors(q)[0])


def elementary_symmetric(a, r):
    e = np.zeros(r + 1)
    e[0] = 1.0
    for x in a:
        e[1:] = e[1:] + x * e[:-1]
    return float(e[r])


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
    Pi_, sieve_q = pillai_table(NQ)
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

    # ------------------------------------------------------------------ Section 11
    print("\n[10] Residue classes of the modulus: mean values of F, and large values of both signs")
    kall = np.arange(N + 1, dtype=np.int64)
    Ffl = np.zeros(N + 1)
    Ffl[2:] = A[2:] / kall[2:] - 0.5 * np.log(kall[2:]) - C0
    cm = ClassMeans()
    mu_s = mobius_table(2000)
    tau_s = np.zeros(2001, dtype=np.int64)
    for d in range(1, 2001):
        tau_s[d::d] += 1

    sqf_divisors = {}

    def E_mean(nu, c, d):
        """E_nu(c; d) = sum over f | j of mu(f) tau(j/f) F_d(c f), j = nu/d."""
        j = nu // d
        if j not in sqf_divisors:
            sqf_divisors[j] = [f for f in range(1, j + 1) if j % f == 0 and mu_s[f] != 0]
        Fd = cm.table(d)
        return float(sum(int(mu_s[f]) * int(tau_s[j // f]) * Fd[(c * f) % d] for f in sqf_divisors[j]))

    # Lemma 39
    worst_b = 0.0
    for nu in range(3, 602, 2):
        tab = cm.table(nu)
        worst_b = max(worst_b, float(np.abs(tab).max() / tab[1]))
    th_max, lo_min = 0.0, 9.0
    for nu in range(3, 20002, 2):
        a = np.arange(1, nu, 2)
        Cnu = float((1 / np.tan(PI * a / (2 * nu))).sum())
        th_max = max(th_max, abs((Cnu - nu / PI * (math.log(nu) + C_I)) * nu))
        lo_min = min(lo_min, Cnu * PI / nu - math.log(nu))
    print(f"    Lemma 39(b): largest |F_nu(n)| / F_nu(1) over odd nu <= 601 and all n: {worst_b:.12f}")
    print(f"    Lemma 39(c), all odd nu <= 20001: C(nu) = (nu/pi)(log nu + c_I) + theta/nu with |theta| <= {th_max:.4f} (bound 0.6); "
          f"smallest pi C(nu)/nu - log nu = {lo_min:.4f} (bound 1/2)")

    # Lemma 40
    n_tr, worst = 0, 0.0
    for nu in range(3, 602, 2):
        tab = cm.table(nu)
        for d in range(1, nu + 1, 2):
            if nu % d:
                continue
            for c in range(d):
                exact = float(tab[c::d].mean())
                worst = max(worst, abs(exact - (E_mean(nu, c, d) if d > 1 else 0.0)) / (1 + abs(exact)))
                n_tr += 1
    print(f"    Lemma 40, mean of F_nu over n = c mod d: all {n_tr} triples (odd nu <= 601, d | nu, c mod d); largest relative difference {worst:.1e}")

    # Lemma 41
    print("    Lemma 41, F(k) = (4/pi) sum_{3 <= nu <= Y} F_nu(k)/nu^2 + R_Y(k) with Y = k^(3/4):")
    print("           k       Y     F(k)     short sum    R_Y(k)    bound of the lemma")
    worst_R = (0.0, 0)
    for k in (1009, 3465, 4096, 10007, 15015, 30030, 30031, 32768, 45045, 50021, 60061, 65536, 75075, 90090, 90091, 99991, 100000):
        Y = k ** 0.75
        short = 4 / PI * sum(F_nu(nu, k) / nu ** 2 for nu in range(3, int(Y) + 1, 2))
        R = Ffl[k] - short
        bound = 3 / (2 * k) + 2 * tau_fast(2 * k) ** 2 * (2 + math.log(k)) ** 3 * math.sqrt(k) / Y + 2 * Y * Y * (2 + math.log(Y)) / (PI ** 2 * k * k)
        if abs(R) > worst_R[0]:
            worst_R = (abs(R), k)
        print(f"      {k:7d}  {int(Y):6d}  {Ffl[k]:+.4f}    {short:+.4f}    {R:+.4f}    {bound:10.1f}")
    print(f"      largest |R_Y(k)|: {worst_R[0]:.4f} at k = {worst_R[1]}; the bound is far from sharp in this range, as in Proposition 34")

    # Theorem 42
    L2 = float(sum(1 / (3 * n + 1) ** 2 - 1 / (3 * n + 2) ** 2 for n in range(4_000_000)))
    kappa = 4 / PI * (2 - 12 / PI ** 2)
    print(f"    Theorem 42(c): L(2, chi_3) = {L2:.7f}; sqrt(3) pi^3 / (180 L(2, chi_3)) = {math.sqrt(3) * PI ** 3 / (180 * L2):.6f}; formula (13) at q = 3: {cm.m(1, 3):.6f}")
    print(f"    Theorem 42(d): kappa = {kappa:.4f}, 3 pi / 4 = {3 * PI / 4:.4f}")
    print("         q      c    m(c;q)    mean of F over 1000 <= k <= 1e5, k = c mod q   (st. error, number)    kappa Sigma(q)   (3 pi/4) Sigma(q)")
    sel0 = kall >= 1000
    zs = []
    for q, cs in ((3, (1, 2, 0)), (5, (1, 2)), (7, (1, 2, 3)), (9, (1, 2, 4)), (15, (1, 2, 4, 7)), (21, (1,)), (35, (1,)), (45, (1,)),
                  (105, (1, 2, 104)), (315, (1,)), (1155, (1, 1154)), (3465, (1,)), (15015, (1,))):
        sig = cm.Sigma(q)
        for c in cs:
            vals = Ffl[sel0 & (kall % q == c)]
            mc = cm.m(c, q)
            se = float(vals.std() / math.sqrt(len(vals)))
            zs.append((vals.mean() - mc) / se)
            assert abs(mc) <= 3 * PI / 4 * sig + 1e-9 and (c != 1 or mc >= kappa * sig)
            print(f"      {q:6d} {c:5d}   {mc:+.4f}        {vals.mean():+.4f}   ({se:.4f}, {len(vals):5d})" + (f"                     {kappa * sig:.4f}          {3 * PI / 4 * sig:.4f}" if c == 1 else ""))
    print(f"      (table - formula) / st. error over these {len(zs)} classes: mean {np.mean(zs):+.2f}, largest {max(abs(z) for z in zs):.2f}")
    par = [float(Ffl[sel0 & (kall % q == c)].mean()) for q, c in ((2, 0), (2, 1), (6, 1), (6, 4), (12, 7), (12, 10))]
    print(f"    Theorem 42(b), the same means on even k, odd k: {par[0]:+.4f}, {par[1]:+.4f} (formula 0);  on k = 1 mod 6, 4 mod 6, 7 mod 12, 10 mod 12: "
          f"{par[2]:+.4f}, {par[3]:+.4f}, {par[4]:+.4f}, {par[5]:+.4f} (formula m(1;3) = {cm.m(1, 3):+.4f} each; m(1;6) = {cm.m(1, 6):+.4f}, m(7;12) = {cm.m(7, 12):+.4f})")
    Kd = 50000
    dy = (kall > Kd) & (kall <= 2 * Kd)
    worst_dy = 0.0
    line = []
    for q, c in ((3, 1), (3, 2), (5, 1), (7, 1), (9, 1), (15, 1), (21, 1), (35, 1), (45, 1), (105, 1), (105, 104), (315, 1), (1155, 1)):
        val = q / Kd * float(Ffl[dy & (kall % q == c)].sum())
        diff = val - cm.m(c, q)
        worst_dy = max(worst_dy, abs(diff) / (math.sqrt(q) * Kd ** -0.25))
        line.append(f"{diff:+.4f} ({q}, {c})")
    print("    Theorem 42(a), K = 50000: (q/K) sum of F over K < k <= 2K, k = c mod q, minus m(c;q), for (q, c):")
    print("      " + ", ".join(line))
    print(f"      largest |difference| / (q^(1/2) K^(-1/4)): {worst_dy:.4f}")
    worst_block = 0.0
    for q in (3, 15, 105):
        kset = np.arange(Kd + 1 + ((1 - (Kd + 1)) % q), 2 * Kd + 1, q)
        for nu in range(3, 302, 2):
            d = gcd(nu, q)
            lhs = float(cm.table(nu)[kset % nu].sum()) - Kd / q * (E_mean(nu, 1, d) if d > 1 else 0.0)
            worst_block = max(worst_block, abs(lhs) / (3 * (nu // d) * cm.C(nu)))
    print(f"      inequality (15), q = 3, 15, 105, c = 1, odd nu <= 301: largest left side / right side {worst_block:.4f}")
    V = 20001
    mu_v = mobius_table(V)
    tau_v = np.zeros(V + 1)
    for d in range(1, V + 1):
        tau_v[d::d] += 1
    worst_tail = 0.0
    for q in (3, 15, 105):
        absE = np.zeros(V + 1)
        for d in cm.odd_divisors(q)[0]:
            J = V // d
            conv = np.zeros(J + 1)
            Fd = cm.table(d)
            for f in range(1, J + 1, 2):
                if mu_v[f] != 0 and gcd(f, q // d) == 1:
                    conv[f::f] += int(mu_v[f]) * Fd[f % d] * tau_v[1:J // f + 1]
            for j in range(1, J + 1, 2):
                if gcd(j, q // d) == 1:
                    absE[d * j] = abs(conv[j])
        nus = np.arange(V + 1, dtype=float)
        nus[0] = 1.0
        csum = np.cumsum((absE / nus ** 2)[::-1])[::-1]
        for Y in (3, 10, 100, 1000):
            worst_tail = max(worst_tail, 4 / PI * float(csum[Y + 1]) / (14 * tau(q) / math.sqrt(Y)))
    print(f"      tail in Step 3, q = 3, 15, 105, Y = 3, 10, 100, 1000, terms up to nu = {V}: largest quotient by 14 tau(q) Y^(-1/2): {worst_tail:.4f}")

    # Theorem 43 and Remark 44
    order = np.argsort(Ffl[1000:]) + 1000
    top, bot = order[-200:], order[:200]
    PRS = (3, 5, 7, 11, 13, 17, 19, 23)

    def where(k):
        plus = ", ".join(str(p) for p in PRS if k % p == 1) or "none of them"
        minus = ", ".join(str(p) for p in PRS if k % p == p - 1) or "none of them"
        return f"k = +1 modulo {plus}; k = -1 modulo {minus} (primes 3 to 23)"

    print(f"    extremes of F for 1000 <= k <= {N}:")
    for k in list(order[-3:][::-1]) + list(order[:3]):
        print(f"      F({int(k)}) = {Ffl[k]:+.4f};  {where(int(k))}")
    print(f"      of the 200 largest values: {int((top % 3 == 1).sum())} at k = 1 mod 3, {int((top % 15 == 1).sum())} at k = 1 mod 15; "
          f"of the 200 smallest: {int((bot % 3 == 2).sum())} at k = 2 mod 3, {int((bot % 15 == 14).sum())} at k = -1 mod 15")
    print("      F(k) at the k = -1 mod 15015: " + " ".join(f"{Ffl[k]:+.2f}" for k in range(15014, N + 1, 15015)))
    print(f"      (2/3) m(1;3)^2 = {2 / 3 * cm.m(1, 3) ** 2:.4f};  mean of F^2 over 2 <= k <= {N}: {float((Ffl[2:] ** 2).mean()):.4f}")
    cstar = 4 / PI ** 2 * (2 - 12 / PI ** 2) * 4 * math.exp(GAMMA) / PI ** 2
    primes_all = np.nonzero(sieve_q[:10 ** 6 + 1])[0]
    print(f"    Theorem 43: c* = {cstar:.4f}.  For q = product of the odd primes up to y:")
    print("             y   (kappa/pi) sum_{d | q} (log d)/d   divided by (log y)^2      m(1;q) / (log y)^2")
    for y in (3, 5, 7, 11, 13, 101, 1009, 10007, 10 ** 5, 10 ** 6):
        ps = primes_all[(primes_all >= 3) & (primes_all <= y)].astype(float)
        low = kappa / PI * float((np.log(ps) / (ps + 1)).sum()) * float(np.exp(np.log1p(1 / ps).sum()))
        qy = int(np.prod(ps)) if y <= 13 else 0
        print(f"      {y:8d}          {low:8.4f}                     {low / math.log(y) ** 2:.4f}" + (f"                  {cm.m(1, qy) / math.log(y) ** 2:.4f}" if qy else ""))

    def divisor_list(fact):
        ds = [1]
        for p, a in fact:
            ds = [d * p ** i for d in ds for i in range(a + 1)]
        return ds

    def C_any(d):
        """C(d): exact for d <= 20001, and (d/pi)(log d + c_I) beyond (Remark 23: the error is at most 0.6/d)."""
        return C_direct(d, 1) if d <= 20001 else d / PI * (math.log(d) + C_I)

    def sigma_parts(fact):
        """q, Sigma(q) and the terms f = 1 of (13) for c = 1."""
        q = int(np.prod([p ** a for p, a in fact]))
        sig = lead = 0.0
        for d in divisor_list(fact):
            if d < 3:
                continue
            z = PI ** 4 / 64
            for p, _ in fact:
                if (q // d) % p == 0:
                    z *= (1 - p ** -2) ** 2
            sig += C_any(d) / d ** 2
            lead += z * C_any(d) / d ** 2
        return q, sig, 4 / PI * lead

    print("    Remark 44: the terms f = 1 of (13) against m(1;q), and two large q against exact values of Table 5")
    line = []
    for y in (3, 5, 7, 11, 13):
        q, sig, lead = sigma_parts([(int(p), 1) for p in primes_all[(primes_all >= 3) & (primes_all <= y)]])
        line.append(f"{cm.m(1, q) / lead:.4f} (q = {q})")
    print("      m(1;q) / (terms f = 1): " + ", ".join(line))
    large_exact = {k: a_val / k - 0.5 * math.log(k) - C0 for k, _, a_val in LARGE_A}
    eight = [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
    for fact, mult in ((eight, 6), ([(3, 2), (5, 2)] + eight[2:], 2)):
        q, sig, lead = sigma_parts(fact)
        print(f"      q = {q}: kappa Sigma(q) = {kappa * sig:.4f}, terms f = 1: {lead:.4f}, (3 pi/4) Sigma(q) = {3 * PI / 4 * sig:.4f};  "
              f"exact F({mult * q + 1}) = {large_exact[mult * q + 1]:+.4f}, F({mult * q - 1}) = {large_exact[mult * q - 1]:+.4f}")

    # ------------------------------------------------------------------ Section 12
    print("\n[11] The number of negative values of S(k)")
    omega = np.zeros(N + 1, dtype=np.int64)
    for p in primes_all[primes_all <= N]:
        omega[int(p)::int(p)] += 1
    print(f"    S(k) < 0 for {int((S[2:] < 0).sum())} of the moduli 2 <= k <= {N}; by the number of distinct prime factors:")
    print("      omega(k)   number of k   with S(k) < 0    share")
    for w in range(1, int(omega.max()) + 1):
        sel = (omega == w) & (kall >= 2)
        neg = sel & (S < 0)
        print(f"         {w}         {int(sel.sum()):6d}        {int(neg.sum()):6d}      {100 * neg.sum() / sel.sum():6.2f}%")
    lam = 1 / math.log(2)
    print(f"    lambda = 1/log 2 = {lam:.6f};  lambda (1 - log lambda) = {lam * (1 - math.log(lam)):.6f} = 1 - delta_0 = {1 - delta0:.6f};  1/2 + lambda = {0.5 + lam:.4f}")
    x5 = 10 ** 5
    L5 = math.log(x5) + 2 * math.sqrt(math.log(x5)) + 3
    R5 = math.ceil(math.log2(L5)) + 1
    first = [int(p) for p in primes_all if p > R5][:R5]
    print(f"    x = 10^5: L = {L5:.2f}, R = {R5}; smallest product of R primes above R: {' * '.join(map(str, first))} = {int(np.prod(first))}")
    print(f"    (log x)^(-delta_0) at x = 10^5 and x = 10^100: {math.log(1e5) ** -delta0:.3f}, {(100 * math.log(10)) ** -delta0:.3f}")
    ok_step1 = True
    for Rr in range(2, 9):
        cand = [int(p) for p in primes_all if p > Rr][:Rr + 4]
        vals = np.array([2 - 1 / p for p in cand])
        ok_step1 &= float(np.sort(vals)[:Rr].prod()) > 2 ** (Rr - 1)
    print(f"    Step 1, P(k)/k > 2^(R-1) for odd squarefree k with R prime factors above R, R = 2, ..., 8 (smallest primes, the worst case): {bool(ok_step1)}")
    rng2 = np.random.default_rng(20261214)
    worst_el = 9.0
    for _ in range(400):
        n_ = int(rng2.integers(3, 40))
        r_ = int(rng2.integers(2, min(n_, 9) + 1))
        a_ = rng2.random(n_) ** 3
        S1, S2 = float(a_.sum()), float((a_ * a_).sum())
        worst_el = min(worst_el, (math.factorial(r_) * elementary_symmetric(a_, r_) - (S1 ** r_ - r_ * (r_ - 1) / 2 * S2 * S1 ** (r_ - 2))) / S1 ** r_)
    line = []
    for lo_, hi_, r_ in ((5, 1000, 4), (6, 20000, 5), (7, 200000, 6)):
        a_ = 1 / primes_all[(primes_all > lo_) & (primes_all <= hi_)].astype(float)
        S1, S2 = float(a_.sum()), float((a_ * a_).sum())
        line.append(f"r = {r_}, {lo_} < p <= {hi_}: {math.factorial(r_) * elementary_symmetric(a_, r_):.5f} >= {S1 ** r_ - r_ * (r_ - 1) / 2 * S2 * S1 ** (r_ - 2):.5f}")
    assert worst_el > -1e-12
    print(f"    inequality (16): 400 random cases, smallest (left - right) / S_1^r = {max(worst_el, 0.0):.1e} (equality for r = 2); reciprocals of primes: " + "; ".join(line))

    big_rows = []
    if large:
        print("\n[12] Large moduli: exact F(k) against the truncated formula T_V(k)/k, V = 30001")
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
