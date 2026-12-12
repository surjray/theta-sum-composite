#!/usr/bin/env python3
"""Evidence tables for the note "The theta-function sum S(k) at composite k".

The script reads the table of exact values of A(k), 2 <= k <= K, written by
``theta_A_all_k.c`` and prints the numbers that the note (fourth version)
quotes for that range.  S(k) is obtained from A(k) by the split identity of
Theorem 3 of the note,

    S(k) = A(k) + k - 1 + [k odd]/2 - P(k)/(v2(k) + 2),

where P is Pillai's gcd-sum function and v2(k) is the exponent of 2 in k.  The
primitive sums S*(n) are obtained from A by Moebius inversion of Theorem 3(b),
and the half-range sums rest(k), rest_e(k) by Proposition 16:

    A(k) = k - 1 + E(k) + 2 rest(k)             (k odd),
    A(k) = k + [k = 2 mod 4] + 2 rest_e(k)      (k even, k >= 4).

Usage
-----
    python3 evidence_tables.py A_values_2_100000.csv [half_range_sums_3_5000.csv]

The optional second file holds half-range sums computed from the definition
by ``half_range_check.c``; they are compared with the values derived from the
table.  Only NumPy is required.
"""

import math
import sys

import numpy as np

EULER_GAMMA = 0.5772156649015329
ZETA_PRIME_AT_2 = -0.9375482543158438
#: Constant term of Fraser's expansion Psi(p) = (p/2) log p + c0 p + O(1).
C0 = (
    (EULER_GAMMA + math.log(4.0 / math.pi)) / 2.0
    + math.log(2.0) / 6.0
    + 3.0 / math.pi**2 * ZETA_PRIME_AT_2
)
#: Largest modulus for which sums are recomputed from their definitions.
BRUTE_LIMIT = 150


def load_table(path):
    """Return the array ``a`` with ``a[k] = A(k)`` for 2 <= k <= K.

    Parameters
    ----------
    path : str
        CSV file with a header line and rows ``k,A`` for k = 2, 3, ..., K.

    Returns
    -------
    numpy.ndarray
        int64 array of length K + 1 with ``a[0] = a[1] = 0``.
    """
    data = np.loadtxt(path, delimiter=",", skiprows=1, dtype=np.int64)
    ks, values = data[:, 0], data[:, 1]
    if not np.array_equal(ks, np.arange(2, ks[-1] + 1)):
        raise ValueError("the table must list k = 2, 3, ..., K without gaps")
    a = np.zeros(int(ks[-1]) + 1, dtype=np.int64)
    a[2:] = values
    return a


def smallest_prime_factors(limit):
    """Return ``spf`` with ``spf[n]`` the smallest prime factor of n >= 2."""
    spf = np.zeros(limit + 1, dtype=np.int64)
    for p in range(2, limit + 1):
        if spf[p] == 0:
            block = spf[p::p]
            block[block == 0] = p
    return spf


def prime_power_split(n, spf):
    """Return ``(p, a, m)`` with n = p**a * m, p the smallest prime factor, p not dividing m."""
    p = int(spf[n])
    m, a = n // p, 1
    while m % p == 0:
        m //= p
        a += 1
    return p, a, m


def arithmetic_functions(limit, spf):
    """Return Euler's phi, Pillai's P, omega (distinct primes) and v2 up to ``limit``."""
    phi = np.ones(limit + 1, dtype=np.int64)
    pillai = np.ones(limit + 1, dtype=np.int64)
    omega = np.zeros(limit + 1, dtype=np.int64)
    v2 = np.zeros(limit + 1, dtype=np.int64)
    phi[0] = pillai[0] = 0
    for n in range(2, limit + 1):
        p, a, m = prime_power_split(n, spf)
        prime_power = n // m
        phi[n] = phi[m] * (prime_power - prime_power // p)
        # P(p^a) = p^(a-1) ((a + 1) p - a)
        pillai[n] = pillai[m] * (prime_power // p) * ((a + 1) * p - a)
        omega[n] = omega[m] + 1
        if p == 2:
            v2[n] = a
    return phi, pillai, omega, v2


def split_sum(a, pillai, v2):
    """Return S(k) for 2 <= k <= K from A(k) and the closed form of B(k)."""
    k = np.arange(len(a), dtype=np.int64)
    b = np.zeros_like(a)
    odd = (k % 2 == 1) & (k >= 3)
    even = (k % 2 == 0) & (k >= 2)
    twice_b_odd = 2 * k - 1 - pillai
    if np.any(twice_b_odd[odd] % 2) or np.any(pillai[even] % (v2[even] + 2)):
        raise ArithmeticError("B(k) is not an integer")
    b[odd] = twice_b_odd[odd] // 2
    b[even] = k[even] - 1 - pillai[even] // (v2[even] + 2)
    return a + b


def odd_correction(limit, phi):
    """Return E(k): the sum of phi(d) over divisors d > 1 of odd k with k/d = 3 mod 4."""
    e = np.zeros(limit + 1, dtype=np.int64)
    for q in range(3, limit // 3 + 1, 4):
        d = np.arange(3, limit // q + 1, 2)
        e[q * d] += phi[d]
    return e


def odd_correction_closed_form(limit, spf):
    """Return E(k) = (k - g(k))/2 - [k = 3 mod 4] for odd k, g = chi_4 * phi multiplicative."""
    g = np.ones(limit + 1, dtype=np.int64)
    for n in range(3, limit + 1, 2):
        p, a, m = prime_power_split(n, spf)
        prime_power = n // m
        if p % 4 == 1:
            g_local = prime_power
        else:
            g_local = ((p - 1) * prime_power + 2 * (-1) ** a) // (p + 1)
        g[n] = g[m] * g_local
    k = np.arange(limit + 1, dtype=np.int64)
    e = (k - g) // 2 - (k % 4 == 3)
    e[::2] = 0
    return e


def primitive_sums(a, spf):
    """Return S*(n), 2 <= n <= K, by Moebius inversion of A(2^e m) = sum_{d | m} S*(2^e d)."""
    limit = len(a) - 1
    sstar = np.zeros_like(a)
    odd_primes = [p for p in range(3, limit + 1) if spf[p] == p]
    e = 0
    while (1 << e) <= limit:
        top = limit >> e
        f = np.zeros(top + 1, dtype=np.int64)
        m = np.arange(1, top + 1, 2)
        f[m] = a[(1 << e) * m]          # a[1] = 0 is the empty sum for 2^e m = 1
        for p in odd_primes:
            if p > top:
                break
            idx = np.arange(1, top // p + 1)
            f[p * idx] = f[p * idx] - f[idx]
        sstar[(1 << e) * m] = f[m]
        e += 1
    sstar[1] = 0
    return sstar


def hardy_sum(h, k):
    """Return S(h,k) from the definition."""
    j = np.arange(1, k, dtype=np.int64)
    return int(np.sum(1 - 2 * ((j + 1 + (h * j) // k) % 2)))


def brute_force_checks(a, s, sstar, limit):
    """Compare A, S and S* with their definitions for 2 <= k <= limit; return mismatch count."""
    bad = 0
    for k in range(2, limit + 1):
        rows = [hardy_sum(h, k) for h in range(1, k)]
        a_def = sum(r for h, r in enumerate(rows, start=1) if (h + k) % 2)
        s_def = sum(rows)
        sstar_def = sum(r for h, r in enumerate(rows, start=1) if math.gcd(h, k) == 1)
        bad += (a_def != a[k]) + (s_def != s[k]) + (sstar_def != sstar[k])
    return bad


def factorization(n, spf):
    """Return the factorization of n as a string such as ``3^3.5.7``."""
    parts = []
    while n > 1:
        p, a, n = prime_power_split(n, spf)
        parts.append(f"{p}^{a}" if a > 1 else f"{p}")
    return ".".join(parts)


def report_negative_values(s, upper):
    """Print the counts of negative S(k) for 2 <= k <= upper."""
    k = np.arange(2, upper + 1)
    neg = k[s[2:upper + 1] < 0]
    only3 = int(np.sum((neg % 3 == 0) & (neg % 5 != 0)))
    only5 = int(np.sum((neg % 5 == 0) & (neg % 3 != 0)))
    both = int(np.sum(neg % 15 == 0))
    neither = neg[(neg % 3 != 0) & (neg % 5 != 0)]
    print(f"  k <= {upper}: {len(neg)} negative values; odd {int(np.sum(neg % 2 == 1))}, "
          f"even {int(np.sum(neg % 2 == 0))}; multiples of 3 only {only3}, of 5 only {only5}, "
          f"of 15 {both}, coprime to 15 {len(neither)}")
    return neither


def report_class_table(a, s, pillai, v2, lower, upper):
    """Print the table of the fluctuation F(k) by class of k modulo powers of 2."""
    k = np.arange(lower + 1, upper + 1)
    kf = k.astype(float)
    fluct = a[k] / kf - 0.5 * np.log(kf) - C0
    predicted = 0.5 * kf * np.log(kf) + (C0 + 1.0) * kf - pillai[k] / (v2[k] + 2.0)
    agree = (predicted < 0) == (s[k] < 0)
    classes = [
        ("odd", k % 2 == 1),
        ("k = 2 mod 4", k % 4 == 2),
        ("k = 4 mod 8", k % 8 == 4),
        ("8 | k", k % 8 == 0),
        ("all", np.ones(len(k), dtype=bool)),
    ]
    print(f"  fluctuation F(k) = A(k)/k - (1/2) log k - c0 for {lower} < k <= {upper}")
    print("  class         number    mean     sd      min     max   sign predicted  S(k)<0")
    for name, mask in classes:
        f = fluct[mask]
        print(f"  {name:12s} {int(mask.sum()):7d} {f.mean():8.4f} {f.std():6.3f} "
              f"{f.min():7.2f} {f.max():7.2f} {100.0 * agree[mask].mean():10.2f}% "
              f"{int(np.sum(s[k][mask] < 0)):8d}")
    return fluct


def main(argv):
    """Print every number that the note quotes for the range of the table."""
    a = load_table(argv[1])
    limit = len(a) - 1
    spf = smallest_prime_factors(limit)
    phi, pillai, omega, v2 = arithmetic_functions(limit, spf)
    s = split_sum(a, pillai, v2)
    sstar = primitive_sums(a, spf)
    k_all = np.arange(limit + 1, dtype=np.int64)
    is_prime = spf == k_all
    is_prime[:2] = False

    print(f"table: A(k) for 2 <= k <= {limit};  c0 = {C0:.6f}")
    print(f"definitions vs table, split identity and Moebius inversion for k <= {BRUTE_LIMIT}: "
          f"{brute_force_checks(a, s, sstar, BRUTE_LIMIT)} mismatches")

    print("\n[1] positivity of A(k)")
    k = k_all[2:]
    print(f"  number of k with A(k) <= 0: {int(np.sum(a[2:] <= 0))}")
    print(f"  number of k with A(k) < k - 1: {int(np.sum(a[2:] < k - 1))}")
    print(f"  k with A(k) <= k: {k[a[2:] <= k].tolist()}")
    for c in range(1, 6):
        below = k[a[2:] <= c * k]
        below_p = below[is_prime[below]]
        print(f"  largest k with A(k) <= {c}k: {int(below.max())};  largest prime: {int(below_p.max())}")

    print("\n[2] negative values of S(k)")
    for upper in (10000, 20000, limit):
        neither = report_negative_values(s, upper)
    print("  first negative values at k coprime to 15: "
          + ", ".join(f"S({int(n)}) = {int(s[n])} [{factorization(int(n), spf)}]" for n in neither[:5]))
    print(f"  number of k with S(k) = 0: {int(np.sum(s[2:] == 0))}")
    ratio = s[2:] / k.astype(float)
    order = np.argsort(ratio)[:5]
    print("  smallest S(k)/k: "
          + ", ".join(f"k = {int(k[i])} [{factorization(int(k[i]), spf)}]: {ratio[i]:.3f}" for i in order))
    for upper in (20000, limit):
        few = [int(n) for n in range(2, upper + 1) if s[n] < 0 and omega[n] <= 2]
        print(f"  k <= {upper} with S(k) < 0 and at most two distinct prime factors: "
              + ", ".join(f"{n} [{factorization(n, spf)}]" for n in few))

    print("\n[3] the fluctuation and the predicted sign")
    for upper in (20000, limit):
        report_class_table(a, s, pillai, v2, 500, upper)
        kk = np.arange(2, upper + 1)
        kf = kk.astype(float)
        predicted = 0.5 * kf * np.log(kf) + (C0 + 1.0) * kf - pillai[kk] / (v2[kk] + 2.0)
        share = 100.0 * np.mean((predicted < 0) == (s[kk] < 0))
        primes = kk[is_prime[kk] & (kk > 500)]
        fp = a[primes] / primes.astype(float) - 0.5 * np.log(primes.astype(float)) - C0
        print(f"  sign predicted for 2 <= k <= {upper}: {share:.2f}%;  primes in (500, {upper}]: "
              f"{len(primes)}, mean of F {fp.mean():.4f}, sd {fp.std():.3f}")
    kk = np.arange(501, limit + 1)
    raw = a[kk] / kk.astype(float) - 0.5 * np.log(kk.astype(float))
    print(f"  A(k)/k - (1/2) log k for 501 <= k <= {limit}: mean {raw.mean():.5f}, sd {raw.std():.4f}")

    print("\n[4] individual values")
    print("       k  factorization            S(k)     S(k)/k  predicted   P(k)/k")
    for n in (945, 3465, 10125, 10395, 15015, 17325, 2310, 4620, 18480, 17017, 19019,
              int(k[np.argmin(ratio)])):
        pred = 0.5 * math.log(n) + C0 + 1.0 - pillai[n] / (n * (v2[n] + 2.0))
        print(f"  {n:6d}  {factorization(n, spf):20s} {int(s[n]):10d} {s[n] / n:9.3f} {pred:9.3f} "
              f"{pillai[n] / n:8.2f}")

    print("\n[5] primitive sums S*(n): mean of S*(n)/(eps_n phi(n)/2) - log n - theta(n)")
    theta = np.zeros(limit + 1)
    for p in range(3, limit + 1):
        if is_prime[p]:
            theta[p::p] += math.log(p) / (p - 1)
    for upper in (20000, limit):
        n = np.arange(201, upper + 1)
        eps = np.where(n % 2 == 1, 1.0, 2.0)
        dev = sstar[n] / (eps * phi[n] / 2.0) - np.log(n.astype(float)) - theta[n]
        odd_prime = is_prime[n]
        odd_comp = (n % 2 == 1) & ~is_prime[n]
        even = n % 2 == 0
        print(f"  200 < n <= {upper}: odd primes {dev[odd_prime].mean():.3f}, odd composite "
              f"{dev[odd_comp].mean():.3f}, even {dev[even].mean():.3f};  2 c0 = {2 * C0:.4f}")

    print("\n[6] half-range sums (Proposition 16)")
    e_div = odd_correction(limit, phi)
    e_closed = odd_correction_closed_form(limit, spf)
    odd_k = np.arange(3, limit + 1, 2)
    print(f"  E(k), divisor sum vs closed form, odd k <= {limit}: "
          f"{int(np.sum(e_div[odd_k] != e_closed[odd_k]))} mismatches")
    twice_rest = a[odd_k] - (odd_k - 1) - e_div[odd_k]
    rest = twice_rest // 2
    print(f"  odd k in [3, {limit}]: {len(odd_k)} values; 2 rest(k) odd for {int(np.sum(twice_rest % 2))}; "
          f"rest(k) < 0 for {int(np.sum(rest < 0))}; zeros at {odd_k[rest == 0].tolist()}; "
          f"rest(k) = 1 at {odd_k[rest == 1].tolist()}")
    big = odd_k > 9
    i = int(np.argmin(rest[big] / odd_k[big]))
    print(f"  smallest rest(k)/k for odd k > 9: k = {int(odd_k[big][i])}, rest = {int(rest[big][i])}, "
          f"ratio {rest[big][i] / odd_k[big][i]:.4f}")
    i = int(np.argmax(e_div[odd_k] / odd_k))
    print(f"  largest E(k)/k: k = {int(odd_k[i])} [{factorization(int(odd_k[i]), spf)}], "
          f"E = {int(e_div[odd_k[i]])}, ratio {e_div[odd_k[i]] / odd_k[i]:.4f};  "
          f"E(k) > (k - 1)/2 for {int(np.sum(2 * e_div[odd_k] > odd_k - 1))}")
    odd_comp = odd_k[~is_prime[odd_k]]
    has_prime_three_mod_four = np.zeros(limit + 1, dtype=bool)
    for p in range(3, limit + 1, 4):
        if is_prime[p]:
            has_prime_three_mod_four[p::p] = True
    all_one_mod_four = ~has_prime_three_mod_four[odd_comp]
    print(f"  odd composite k with E(k) = 0: {int(np.sum(e_div[odd_comp] == 0))}; "
          f"of these with every prime factor = 1 mod 4: "
          f"{int(np.sum((e_div[odd_comp] == 0) & all_one_mod_four))}; "
          f"with every prime factor = 1 mod 4 in all: {int(all_one_mod_four.sum())}")
    print(f"  E(p) = 0 for all odd primes p: {bool(np.all(e_div[odd_k[is_prime[odd_k]]] == 0))}")

    even_k = np.arange(4, limit + 1, 2)
    twice_rest_e = a[even_k] - even_k - (even_k % 4 == 2)
    rest_e = twice_rest_e // 2
    print(f"  even k in [4, {limit}]: {len(even_k)} values; 2 rest_e(k) odd for "
          f"{int(np.sum(twice_rest_e % 2))}; rest_e(k) < 0 for {int(np.sum(rest_e < 0))}; "
          f"zeros at {even_k[rest_e == 0].tolist()}; rest_e(k) = 1 at {even_k[rest_e == 1].tolist()}")
    big = even_k > 14
    i = int(np.argmin(rest_e[big] / even_k[big]))
    print(f"  smallest rest_e(k)/k for even k > 14: k = {int(even_k[big][i])}, "
          f"rest_e = {int(rest_e[big][i])}, ratio {rest_e[big][i] / even_k[big][i]:.4f}")

    if len(argv) > 2:
        data = np.loadtxt(argv[2], delimiter=",", skiprows=1, dtype=np.int64)
        from_table = np.zeros(limit + 1, dtype=np.int64)
        from_table[odd_k] = rest
        from_table[even_k] = rest_e
        bad = int(np.sum(from_table[data[:, 0]] != data[:, 1]))
        print(f"  half-range sums from the definition ({argv[2]}): k = {int(data[0, 0])} to "
              f"{int(data[-1, 0])}, {bad} mismatches with the values derived from the table")


if __name__ == "__main__":
    main(sys.argv)
