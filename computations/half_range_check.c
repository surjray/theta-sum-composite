/* Checks, straight from the definitions, the identities of the section
 * "A(k) as a sum over half of the range" of the note on the theta-function sum S(k).
 *
 * Notation.  For 1 <= h < k and 1 <= j < k put u(h,j) = (-1)^floor(hj/k) and
 *   S(h,k) = sum_{j=1}^{k-1} (-1)^(j+1) u(h,j)                 (Hardy sum)
 *   b(h)   = sum over odd j < k of u(h,j)
 *   c(h)   = sum over the j with k | hj of u(h,j)
 *   S(k)   = sum_{h=1}^{k-1} S(h,k),   A(k) = sum over h with h + k odd of S(h,k).
 *
 * Checked statements.
 *   (L)  S(h,k) + S(k-h,k) = 2 b(h) - 2 c(h), and with g = gcd(h,k):
 *        c(h) = g - 1 if h/g is even;  0 if h/g and g are odd;  -1 if h/g is odd, g even.
 *   (a)  k odd:  S(k) = k - 1 + 2 rest(k) - 2 Ge(k),   A(k) = k - 1 + E(k) + 2 rest(k), where
 *        rest(k) = sum_{h=2}^{(k-1)/2} b(h),
 *        Ge(k)   = sum over even h < k/2 of (gcd(h,k) - 1),
 *        E(k)    = sum over divisors d > 1 of k with k/d = 3 mod 4 of phi(d)
 *                = sum_{h < k/2} (-1)^(h+1) (gcd(h,k) - 1).
 *   (b)  k even, k >= 4:  A(k) = k + [k = 2 mod 4] + 2 rest_e(k),
 *        rest_e(k) = sum over odd h with 3 <= h < k/2 of b(h).
 *
 * Usage: half_range_check KFULL KHALF out.csv
 *   KFULL  all rows (h,k) with k <= KFULL are computed and (L), (a), (b) are checked;
 *   KHALF  for k <= KHALF the half-range sums rest(k), rest_e(k) are computed from the
 *          definition and written to out.csv (columns k, half_sum).
 * Exit status 0 if no statement failed.
 */
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>

typedef long long i64;

static i64 gcd_i64(i64 a, i64 b) {
    while (b) { i64 t = a % b; a = b; b = t; }
    return a;
}

static i64 euler_phi(i64 n) {
    i64 result = n;
    for (i64 p = 2; p * p <= n; p++) {
        if (n % p == 0) {
            while (n % p == 0) n /= p;
            result -= result / p;
        }
    }
    if (n > 1) result -= result / n;
    return result;
}

/* S(h,k), b(h), c(h) for one pair.  The parity q of floor(hj/k) is updated with j:
 * hj = k floor(hj/k) + r and h < k, so the quotient grows by at most 1 per step. */
static inline void row(i64 h, i64 k, i64 *S, i64 *b, i64 *c) {
    i64 s = 0, bb = 0, cc = 0, r = 0;
    int q = 0;
    for (i64 j = 1; j < k; j++) {
        r += h;
        if (r >= k) { r -= k; q ^= 1; }
        int u = q ? -1 : 1;
        if (j & 1) { s += u; bb += u; } else { s -= u; }
        if (r == 0) cc += u;
    }
    *S = s; *b = bb; *c = cc;
}

/* The same three sums with floor(hj/k) computed by integer division (self-test). */
static void row_division(i64 h, i64 k, i64 *S, i64 *b, i64 *c) {
    i64 s = 0, bb = 0, cc = 0;
    for (i64 j = 1; j < k; j++) {
        int u = (((h * j) / k) & 1) ? -1 : 1;
        s += ((j + 1) & 1) ? -u : u;
        if (j & 1) bb += u;
        if ((h * j) % k == 0) cc += u;
    }
    *S = s; *b = bb; *c = cc;
}

/* b(h) alone. */
static inline i64 row_b(i64 h, i64 k) {
    i64 bb = 0, r = 0;
    int q = 0;
    for (i64 j = 1; j < k; j++) {
        r += h;
        if (r >= k) { r -= k; q ^= 1; }
        if (j & 1) bb += q ? -1 : 1;
    }
    return bb;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s KFULL KHALF out.csv\n", argv[0]); return 2; }
    i64 KFULL = atoll(argv[1]), KHALF = atoll(argv[2]);

    /* 0. self-test of the incremental floor against integer division */
    i64 bad_self = 0, n_self = 0;
    for (i64 k = 2; k <= 300 && k <= KFULL; k++)
        for (i64 h = 1; h < k; h++) {
            i64 S1, b1, c1, S2, b2, c2;
            row(h, k, &S1, &b1, &c1);
            row_division(h, k, &S2, &b2, &c2);
            n_self++;
            if (S1 != S2 || b1 != b2 || c1 != c2) bad_self++;
        }
    printf("self-test (incremental floor vs division): %lld pairs with k <= 300, mismatches %lld\n",
           n_self, bad_self);

    /* 1. all rows for k <= KFULL: statements (L), (a), (b) */
    i64 bad_L = 0, bad_c = 0, bad_aS = 0, bad_aA = 0, bad_E = 0, bad_b = 0;
    i64 n_pairs = 0, n_odd = 0, n_even = 0;
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 8) \
        reduction(+:bad_L, bad_c, bad_aS, bad_aA, bad_E, bad_b, n_pairs, n_odd, n_even)
    for (i64 k = 2; k <= KFULL; k++) {
        i64 *S = malloc((size_t)k * sizeof(i64));
        i64 *b = malloc((size_t)k * sizeof(i64));
        i64 *c = malloc((size_t)k * sizeof(i64));
        for (i64 h = 1; h < k; h++) row(h, k, &S[h], &b[h], &c[h]);

        i64 Sk = 0, Ak = 0;
        for (i64 h = 1; h < k; h++) {
            i64 g = gcd_i64(h, k), hp = h / g;
            i64 c_closed = (hp % 2 == 0) ? g - 1 : ((g % 2 == 0) ? -1 : 0);
            n_pairs++;
            if (c[h] != c_closed) bad_c++;
            if (S[h] + S[k - h] != 2 * b[h] - 2 * c[h]) bad_L++;
            Sk += S[h];
            if ((h + k) & 1) Ak += S[h];
        }
        if (k & 1) {                                   /* statement (a) */
            i64 rest = 0, Ge = 0, E_alt = 0, E_div = 0;
            for (i64 h = 2; h <= (k - 1) / 2; h++) rest += b[h];
            for (i64 h = 1; h <= (k - 1) / 2; h++) {
                i64 g = gcd_i64(h, k);
                if (h % 2 == 0) { Ge += g - 1; E_alt -= g - 1; } else { E_alt += g - 1; }
            }
            for (i64 d = 2; d <= k; d++)
                if (k % d == 0 && (k / d) % 4 == 3) E_div += euler_phi(d);
            n_odd++;
            if (Sk != k - 1 + 2 * rest - 2 * Ge) bad_aS++;
            if (Ak != k - 1 + E_div + 2 * rest) bad_aA++;
            if (E_alt != E_div) bad_E++;
        } else if (k >= 4) {                           /* statement (b) */
            i64 rest_e = 0;
            for (i64 h = 3; 2 * h < k; h += 2) rest_e += b[h];
            n_even++;
            if (Ak != k + (k % 4 == 2 ? 1 : 0) + 2 * rest_e) bad_b++;
        }
        free(S); free(b); free(c);
    }
    printf("all rows for 2 <= k <= %lld (%lld pairs) in %.1f s on %d threads\n",
           KFULL, n_pairs, omp_get_wtime() - t0, omp_get_max_threads());
    printf("(L) reflection identity: mismatches %lld; closed form of c(h): mismatches %lld\n", bad_L, bad_c);
    printf("(a) odd k (%lld values): S(k) formula mismatches %lld, A(k) formula mismatches %lld, "
           "two forms of E(k) mismatches %lld\n", n_odd, bad_aS, bad_aA, bad_E);
    printf("(b) even k >= 4 (%lld values): A(k) formula mismatches %lld\n", n_even, bad_b);

    /* 2. half-range sums from the definition for 3 <= k <= KHALF */
    i64 *half = calloc((size_t)KHALF + 1, sizeof(i64));
    t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 8)
    for (i64 k = 3; k <= KHALF; k++) {
        i64 s = 0;
        if (k & 1) { for (i64 h = 2; h <= (k - 1) / 2; h++) s += row_b(h, k); }
        else       { for (i64 h = 3; 2 * h < k; h += 2) s += row_b(h, k); }
        half[k] = s;
    }
    printf("half-range sums for 3 <= k <= %lld in %.1f s\n", KHALF, omp_get_wtime() - t0);
    i64 n_neg = 0;
    for (i64 k = 3; k <= KHALF; k++) if (half[k] < 0) n_neg++;
    printf("number of k in [3, %lld] with negative half-range sum: %lld\n", KHALF, n_neg);
    printf("zeros of the half-range sum:");
    for (i64 k = 3; k <= KHALF; k++) if (half[k] == 0) printf(" %lld", k);
    printf("\n");

    FILE *f = fopen(argv[3], "w");
    if (!f) return 4;
    fprintf(f, "k,half_sum\n");
    for (i64 k = 3; k <= KHALF; k++) fprintf(f, "%lld,%lld\n", k, half[k]);
    fclose(f);
    free(half);
    return (bad_self || bad_L || bad_c || bad_aS || bad_aA || bad_E || bad_b) ? 1 : 0;
}
