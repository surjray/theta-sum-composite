/*
 * fscreen2.c: approximate the normalized fluctuation of the theta sum at primes,
 *   F(p) = S(p)/p - (1/2) log p - c0,   c0 = 0.239934103632069,
 * by the tangent expansion of the note "theta-sum-composite" (Proposition decomp, Theorem 22):
 *   S(p) = A(p) = Psi(p) + T(p),  |Psi(p) - p log(p)/2 - c0 p| <= 3/2,
 *   T(p) = 2 sum_{3 <= nu < p, nu odd} cot(pi nu/2p) F_nu(p)/nu,
 *   F_nu(m) = sum_{j=1}^{(nu-1)/2} tan(pi m j/nu)   (period nu in m).
 * Ft_V(p) = (2/p) sum_{3 <= nu <= V, nu odd} cot(pi nu/2p) F_nu(p mod nu)/nu  drops the tail nu > V.
 * cot(x) is evaluated as 1/x - x/3 - x^3/45 (relative error below 1e-9 for x <= 0.02).
 *
 * Modes:
 *   ./fscreen2 screen LO HI V K   all primes in [LO, HI]; per dyadic block the K smallest Ft_V
 *   ./fscreen2 list V < primes    Ft_V for each prime read from standard input
 * Build: gcc -O3 -march=native -fopenmp -o fscreen2 fscreen2.c -lm
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static const long double PI_L = 3.14159265358979323846264338327950288L;

typedef struct { double f; long long p; } cand_t;
static int cmp_cand(const void *x, const void *y) {
    double a = ((const cand_t *)x)->f, b = ((const cand_t *)y)->f;
    return (a > b) - (a < b);
}

/* table[i][r] = F_nu(r) for nu = 2i+3, r in [0, nu) */
static double **build_tables(int V) {
    int n = (V - 1) / 2;
    double **tab = malloc(sizeof(double *) * (n + 1));
    #pragma omp parallel for schedule(dynamic, 4)
    for (int i = 0; i < n; i++) {
        int nu = 2 * i + 3;
        double *tn = malloc(sizeof(double) * nu), *t = malloc(sizeof(double) * nu);
        for (int u = 0; u < nu; u++) tn[u] = (double)tanl(PI_L * u / nu);
        for (int r = 0; r < nu; r++) {
            double s = 0; int idx = 0;
            for (int j = 1; j <= (nu - 1) / 2; j++) { idx += r; if (idx >= nu) idx -= nu; s += tn[idx]; }
            t[r] = s;
        }
        free(tn); tab[i] = t;
    }
    return tab;
}

static inline double ft(long long p, int V, double **tab) {
    double s = 0, pp = (double)p;
    for (int nu = 3, i = 0; nu <= V && nu < p; nu += 2, i++) {
        double x = M_PI * nu / (2.0 * pp);
        double c = 1.0 / x - x / 3.0 - x * x * x / 45.0;
        s += c * tab[i][p % nu] / nu;
    }
    return 2.0 * s / pp;
}

int main(int argc, char **argv) {
    if (argc >= 3 && !strcmp(argv[1], "list")) {
        int V = atoi(argv[2]);
        double **tab = build_tables(V);
        long long q;
        while (scanf("%lld", &q) == 1) printf("%lld %.5f\n", q, ft(q, V, tab));
        return 0;
    }
    if (argc < 6 || strcmp(argv[1], "screen")) { fprintf(stderr, "usage: %s screen LO HI V K | list V < primes\n", argv[0]); return 1; }
    long long LO = atoll(argv[2]), HI = atoll(argv[3]);
    int V = atoi(argv[4]), K = atoi(argv[5]);
    if (LO < V + 2) LO = V + 2;
    long long nb = HI / 2 + 1;
    uint8_t *comp = calloc((size_t)(nb / 8 + 1), 1);
    for (long long i = 1; (2 * i + 1) * (2 * i + 1) <= HI; i++) {
        if (comp[i >> 3] & (1 << (i & 7))) continue;
        long long q = 2 * i + 1;
        for (long long m = q * q; m <= HI; m += 2 * q) { long long b = m / 2; comp[b >> 3] |= (uint8_t)(1 << (b & 7)); }
    }
    double **tab = build_tables(V);
    int nth = 1;
    #ifdef _OPENMP
    nth = omp_get_max_threads();
    #endif
    int e0 = 0; while ((1LL << (e0 + 1)) <= LO) e0++;
    int e1 = 0; while ((1LL << (e1 + 1)) <= HI) e1++;
    for (int e = e0; e <= e1; e++) {
        long long lo = (1LL << e) > LO ? (1LL << e) : LO;
        long long hi = (1LL << (e + 1)) - 1 < HI ? (1LL << (e + 1)) - 1 : HI;
        if (lo > hi) continue;
        cand_t *best = malloc(sizeof(cand_t) * (size_t)K * nth);
        int *nbest = calloc(nth, sizeof(int));
        double *sum = calloc(nth, sizeof(double)), *sum2 = calloc(nth, sizeof(double));
        long long *cnt = calloc(nth, sizeof(long long));
        #pragma omp parallel
        {
            int tid = 0;
            #ifdef _OPENMP
            tid = omp_get_thread_num();
            #endif
            cand_t *b = best + (size_t)tid * K;
            #pragma omp for schedule(dynamic, 65536)
            for (long long p = (lo | 1); p <= hi; p += 2) {
                long long bi = p / 2;
                if (comp[bi >> 3] & (1 << (bi & 7))) continue;
                double f = ft(p, V, tab);
                sum[tid] += f; sum2[tid] += f * f; cnt[tid]++;
                if (nbest[tid] < K) {
                    b[nbest[tid]].f = f; b[nbest[tid]].p = p; nbest[tid]++;
                    if (nbest[tid] == K) qsort(b, K, sizeof(cand_t), cmp_cand);
                } else if (f < b[K - 1].f) {
                    int k = K - 1;
                    while (k > 0 && b[k - 1].f > f) { b[k] = b[k - 1]; k--; }
                    b[k].f = f; b[k].p = p;
                }
            }
        }
        int tot = 0; for (int t = 0; t < nth; t++) tot += nbest[t];
        cand_t *all = malloc(sizeof(cand_t) * (size_t)(tot + 1)); int w = 0;
        double S = 0, S2 = 0; long long C = 0;
        for (int t = 0; t < nth; t++) {
            for (int k = 0; k < nbest[t]; k++) all[w++] = best[(size_t)t * K + k];
            S += sum[t]; S2 += sum2[t]; C += cnt[t];
        }
        qsort(all, w, sizeof(cand_t), cmp_cand);
        double mean = C ? S / C : 0, sd = C ? sqrt(S2 / C - mean * mean) : 0;
        printf("# block 2^%d [%lld, %lld]: primes %lld, mean %.4f, sd %.4f, min %.4f\n", e, lo, hi, C, mean, sd, w ? all[0].f : 0);
        for (int k = 0; k < w && k < K; k++) printf("%lld %.4f\n", all[k].p, all[k].f);
        fflush(stdout);
        free(all); free(best); free(nbest); free(sum); free(sum2); free(cnt);
    }
    return 0;
}
