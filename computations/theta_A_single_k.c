/* theta_A_single_k.c: exact A(k) = sum of S(h,k) over 0 < h < k with h + k odd, for single moduli k < 2^32.
   S(h,k) = -(k-1) + 2 F1 - 4 F2,  F1 = sum_{j<k} floor((h+k) j / k) = k(k-1)/2 + ((h-1)(k-1) + gcd(h,k) - 1)/2,
   F2 = sum_{j<k} floor((h+k) j / (2k)) by the Euclidean floor-sum algorithm.
   Build: gcc -O3 -march=native -fopenmp theta_A_single_k.c -o theta_A_single_k ;  run: ./theta_A_single_k k1 k2 ...
   Output: one line "k A(k)" per modulus.  Written 2026-12-13.  Checked against the table A_values_2_100000.csv at
   k = 2, 3, 4, 7, 12, 945, 4096, 65536, 75075, 99991, 99999, 100000 and against A(111546435) = 1071373014
   (from S(111546435) = -7254572114 and the split identity).  Time on 2 cores: 41 s at k = 6.7e8, 219 s at k = 3.3e9. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef uint64_t u64;
static inline u128 floor_sum(u64 n, u64 m, u64 a, u64 b) {
    u128 ans = 0;
    for (;;) {
        if (a >= m) { ans += (u128)n * (n - 1) / 2 * (a / m); a %= m; }
        if (b >= m) { ans += (u128)n * (b / m); b %= m; }
        u128 y = (u128)a * n + b;
        if (y < m) break;
        if ((u64)(y >> 64) == 0) { u64 yy = (u64)y; n = yy / m; b = yy % m; }
        else { n = (u64)(y / m); b = (u64)(y % m); }
        u64 t = m; m = a; a = t;
    }
    return ans;
}
static inline u64 gcd64(u64 a, u64 b) {
    if (!a) return b;
    if (!b) return a;
    int sh = __builtin_ctzll(a | b); a >>= __builtin_ctzll(a);
    do { b >>= __builtin_ctzll(b); if (a > b) { u64 t = a; a = b; b = t; } b -= a; } while (b);
    return a << sh;
}
static void pr(i128 v) {
    char buf[64]; int i = 63; buf[i] = 0; int neg = v < 0; u128 u = neg ? (u128)(-v) : (u128)v;
    if (!u) buf[--i] = '0';
    while (u) { buf[--i] = '0' + (int)(u % 10); u /= 10; }
    if (neg) buf[--i] = '-';
    fputs(buf + i, stdout);
}
int main(int argc, char **argv) {
    for (int ai = 1; ai < argc; ai++) {
        u64 k = strtoull(argv[ai], 0, 10);
        u64 h0 = (k & 1) ? 2 : 1;
        long long cnt = (long long)((k - 1 - h0) / 2 + 1);
        i128 total = 0;
        #pragma omp parallel
        {
            i128 loc = 0;
            #pragma omp for schedule(static) nowait
            for (long long i = 0; i < cnt; i++) {
                u64 h = h0 + 2 * (u64)i;
                u64 g = gcd64(h, k);
                u128 F1 = (u128)k * (k - 1) / 2 + (((u128)(h - 1)) * (k - 1) + g - 1) / 2;
                u128 F2 = floor_sum(k, 2 * k, h + k, 0);
                loc += -(i128)(k - 1) + 2 * (i128)F1 - 4 * (i128)F2;
            }
            #pragma omp critical
            total += loc;
        }
        printf("%llu ", (unsigned long long)k); pr(total); printf("\n"); fflush(stdout);
    }
    return 0;
}
