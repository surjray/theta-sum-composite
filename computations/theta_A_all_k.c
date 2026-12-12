/* Exact values of A(k) = sum over 1 <= h < k with h + k odd of the Hardy sum
 *   S(h,k) = sum_{j=1}^{k-1} (-1)^(j + 1 + floor(h j / k)).
 *
 * Method: (-1)^n = 1 - 2n + 4 floor(n/2) with n = floor((h+k) j / k) gives
 *   S(h,k) = -(k-1) + 2 F1 - 4 F2,
 *   F1 = sum_j floor((h+k) j / k)  = k(k-1)/2 + ((h-1)(k-1) + gcd(h,k) - 1)/2,
 *   F2 = sum_j floor((h+k) j / 2k)  (Euclidean floor-sum algorithm, O(log k)).
 *
 * Usage: theta_A_all_k K BRUTE out.csv
 *   K      largest modulus;  BRUTE  compare with the definition for k <= BRUTE.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <omp.h>

typedef unsigned long long u64;
typedef long long i64;

static inline u64 gcd_u64(u64 a, u64 b) {
    while (b) { u64 t = a % b; a = b; b = t; }
    return a;
}

/* sum_{i=0}^{n-1} floor((a i + b) / m) for m > 0 (all arguments nonnegative). */
static inline u64 floor_sum(u64 n, u64 m, u64 a, u64 b) {
    u64 ans = 0;
    for (;;) {
        if (a >= m) { ans += (n - 1) * n / 2 * (a / m); a %= m; }
        if (b >= m) { ans += n * (b / m); b %= m; }
        u64 y_max = a * n + b;
        if (y_max < m) break;
        n = y_max / m;
        b = y_max % m;
        u64 t = m; m = a; a = t;
    }
    return ans;
}

static inline i64 hardy_S(u64 h, u64 k) {
    i64 g = (i64)gcd_u64(h, k);
    i64 hh = (i64)h, kk = (i64)k;
    i64 F1 = kk * (kk - 1) / 2 + ((hh - 1) * (kk - 1) + g - 1) / 2;
    i64 F2 = (i64)floor_sum(k, 2 * k, h + k, 0);
    return -(kk - 1) + 2 * F1 - 4 * F2;
}

static i64 hardy_S_def(u64 h, u64 k) {
    i64 s = 0;
    for (u64 j = 1; j < k; j++) s += ((j + 1 + (h * j) / k) & 1ULL) ? -1 : 1;
    return s;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s K BRUTE out.csv\n", argv[0]); return 2; }
    u64 K = strtoull(argv[1], NULL, 10), BRUTE = strtoull(argv[2], NULL, 10);
    i64 *A = calloc(K + 1, sizeof(i64));
    if (!A) return 3;

    /* 1. the fast formula against the definition, every pair (h, k), k <= BRUTE */
    u64 bad = 0, pairs = 0;
    for (u64 k = 1; k <= BRUTE && k <= K; k++)
        for (u64 h = 1; h < k; h++) { pairs++; if (hardy_S(h, k) != hardy_S_def(h, k)) bad++; }
    printf("formula vs definition: %llu pairs with k <= %llu, mismatches %llu\n", pairs, BRUTE, bad);

    /* 2. A(k) for 2 <= k <= K */
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 32)
    for (u64 k = 2; k <= K; k++) {
        i64 s = 0;
        for (u64 h = 1 + (k & 1ULL); h < k; h += 2) s += hardy_S(h, k);  /* h + k odd */
        A[k] = s;
    }
    printf("A(k) computed for 2 <= k <= %llu in %.1f s on %d threads\n", K, omp_get_wtime() - t0, omp_get_max_threads());

    /* 3. summary */
    u64 nonpos = 0, last_le[7] = {0}, argmin = 2;
    for (u64 k = 2; k <= K; k++) {
        if (A[k] <= 0) nonpos++;
        for (int c = 1; c <= 6; c++) if (A[k] <= (i64)c * (i64)k) last_le[c] = k;
        if ((__int128)A[k] * (i64)argmin < (__int128)A[argmin] * (i64)k) argmin = k;
    }
    printf("number of k in [2, %llu] with A(k) <= 0: %llu\n", K, nonpos);
    printf("smallest A(k)/k: k = %llu, A = %lld, ratio %.6f\n", argmin, A[argmin], (double)A[argmin] / (double)argmin);
    for (int c = 1; c <= 6; c++) printf("largest k with A(k) <= %d k: %llu\n", c, last_le[c]);
    printf("A(k) for k = 2..12:");
    for (u64 k = 2; k <= 12 && k <= K; k++) printf(" %lld", A[k]);
    printf("\n");
    if (K >= 945) printf("A(945) = %lld (expected 3498 from S(945) = -296)\n", A[945]);

    FILE *f = fopen(argv[3], "w");
    if (!f) return 4;
    fprintf(f, "k,A\n");
    for (u64 k = 2; k <= K; k++) fprintf(f, "%llu,%lld\n", k, A[k]);
    fclose(f);
    free(A);
    return (bad || nonpos) ? 1 : 0;
}
