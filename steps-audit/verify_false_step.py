"""Quick check that the Left to Solve step Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H2 is false.

The step says: for every n with p = 2n+1 prime and p >= 100000,

    (isqrt(n) + 1)^2  <=  sum_{k = isqrt(n)+1}^{n-1}  sum_{j=1}^{p-1} (-1)^floor((2k+1) j / p).

This script evaluates the right-hand side at p = 750749 and p = 810809 with Python integers,
by three methods:

  1. every row by the Euclid-type recursion (the one proved correct in lean/OMADisproof/Core.lean);
  2. every row by floor sums:  sum_{j=1}^{p-1} (-1)^floor(a j/p) = (p-1) - 2 [FS(p,p,a) - 2 FS(p,2p,a)],
     FS(n,m,a) = sum_{j=0}^{n-1} floor(a j/m), a standard O(log) routine that shares nothing with 1;
  3. a sample of rows straight from the definition (a sum of p-1 signs).

Standard library only. About ten seconds.  Usage: python3 verify_false_step.py
"""
import random
from math import isqrt


def is_prime(n: int) -> bool:
    """Trial division."""
    if n < 2 or n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def g_euclid(x: int, y: int) -> int:
    """G(x, y) = sum_{j=1}^{y-1} (-1)^floor(x j / y) for coprime x, y, by the Euclid-type recursion.

    Tag 0 holds G; tag 1 holds H(h, k) = sum_{j=1}^{k-1} (-1)^(j + floor(h j / k)).
    Rules: G(1, y) = y - 1; G(x, y) = 0 for even x < y; G(x, y) = floor(y/x) + G(x, y mod x) for odd x < y;
    both are periodic in the first argument with period 2y, and shifting it by y swaps G and H;
    H(h, k) = 0 for odd h, k and H(h, k) = -1 - H(k, h) for h + k odd (Hardy's reciprocity).
    """
    acc, sign, tag = 0, 1, 0
    while True:
        if y <= 1:
            return acc
        if tag == 0:
            if x == 1:
                return acc + sign * (y - 1)
            if x < y:
                if x % 2 == 0:
                    return acc
                acc += sign * (y // x)
                y %= x
            else:
                xr = x % (2 * y)
                if xr < y:
                    x = xr
                else:
                    x, tag = xr - y, 1
        else:
            if x < y:
                if (x + y) % 2 == 0:
                    return acc
                acc -= sign
                sign = -sign
                x, y = y, x
            else:
                xr = x % (2 * y)
                if xr < y:
                    x = xr
                else:
                    x, tag = xr - y, 0


def floor_sum(n: int, m: int, a: int, b: int = 0) -> int:
    """sum_{j=0}^{n-1} floor((a j + b) / m)."""
    ans = 0
    while True:
        if a >= m:
            ans += (n - 1) * n // 2 * (a // m)
            a %= m
        if b >= m:
            ans += n * (b // m)
            b %= m
        y_max = a * n + b
        if y_max < m:
            return ans
        n, b = divmod(y_max, m)
        m, a = a, m


def row_euclid(a: int, p: int) -> int:
    """Row a at the prime p: floor(p/a) + G(a, p mod a) for a >= 3, and p - 1 for a = 1."""
    return p - 1 if a == 1 else p // a + g_euclid(a, p % a)


def row_floor_sum(a: int, p: int) -> int:
    """Row a at p by floor sums."""
    odd = floor_sum(p, p, a) - 2 * floor_sum(p, 2 * p, a)
    return (p - 1) - 2 * odd


def row_direct(a: int, p: int) -> int:
    """Row a at p from the definition."""
    return sum(1 if (a * j // p) % 2 == 0 else -1 for j in range(1, p))


def check(p: int, sample: int = 25) -> bool:
    """Evaluate the step at p = 2n+1; return True when the step's inequality FAILS."""
    assert is_prime(p) and p >= 100000
    n = (p - 1) // 2
    s = isqrt(n)
    tail1 = sum(row_euclid(2 * k + 1, p) for k in range(s + 1, n))
    tail2 = sum(row_floor_sum(2 * k + 1, p) for k in range(s + 1, n))
    rng = random.Random(p)
    ks = [s + 1, s + 2, n - 2, n - 1] + [rng.randrange(s + 1, n) for _ in range(sample)]
    direct_ok = all(row_direct(2 * k + 1, p) == row_euclid(2 * k + 1, p) == row_floor_sum(2 * k + 1, p) for k in ks)
    need = (s + 1) ** 2
    print('p = %d (prime), n = %d, isqrt(n) = %d' % (p, n, s))
    print('  sum of the rows %d <= k < %d: %d (Euclid recursion), %d (floor sums)' % (s + 1, n, tail1, tail2))
    print('  %d rows recomputed from the definition agree: %s' % (len(ks), direct_ok))
    print('  the step requires at least (isqrt(n)+1)^2 = %d: %s' % (need, 'FAILS by %d' % (need - tail1) if tail1 < need else 'holds'))
    return tail1 == tail2 and direct_ok and tail1 < need


if __name__ == '__main__':
    results = [check(750749), check(810809)]
    print('step refuted at both primes:', all(results))
