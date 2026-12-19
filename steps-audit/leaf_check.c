/*
 * leaf_check.c: evaluate the open steps (leaves) of the Left to Solve reduction trees for
 * Arxiv.2501.03234 (Berndt, Bhat, Meyer, Xie, Zaharescu), conjectures 1.1, 4.2 and 4.3, exactly,
 * for every prime in a range or for primes listed on standard input.
 *
 * For an odd prime p and an integer a, write r(a) = sum_{j=1}^{p-1} (-1)^floor(a j / p) (a "row").
 * Then S(p) = sum over odd a < p of r(a), and every row is a signed floor sum, computed exactly in
 * O(log p) steps:  G(a, m) = sum_{j=1}^{m-1} (-1)^floor(a j/m) = (m-1) - 2 [FS(m,m,a) - 2 FS(m,2m,a)],
 * with FS(n, m, a) = sum_{j=0}^{n-1} floor(a j / m).
 *
 * Leaves evaluated (names as in reductions/Arxiv.2501.03234.*.lean of lefttosolve2/open-math-agents):
 *   M(p) = sum over odd a < p of p/a (real).
 *   L_11_R1_H2       : 2 S(p) - M(p) >= 0                         (conjecture_1_1.R1.H2)
 *   L_11_R1_H2_R1_H2 : sum_{k=s+1}^{n-1} r(2k+1) - (s+1)^2 >= 0,  n=(p-1)/2, s=isqrt(n)
 *   L_11_R2_H1       : 5 sum_{a odd in [3,p), 2a>p} G(a, p mod a) + 2 sum_{a odd<p} floor(p/a) >= 0
 *   L_11_R2_H2       : the same with 2a < p
 *   L_43_R2_H2       : 10 sum_{i=96}^{floor(p/2)-1} r(2i+1) + p >= 0
 *   L_42_R2          : c * sum_{a in reps} r(a) - (p + e) > 0, reps = odd a with odd inverse, 3<a<inv(a),
 *                      (c,e) = (6,5) for p = 1 mod 3 (H1) and (2,1) for p = 2 mod 3 (H2)
 *   P_42_R3          : premise 5 sum_{k=224}^{p/2-1} r(2k+1) < -7p of conjecture_4_2.R1.H2.R3 (printed as
 *                      5 sum + 7p; the leaves are vacuous where this is >= 0)
 *   P_2S_lt_M        : premise 2 S(p) < M(p) of conjecture_4_1.R1.H2, 4_2.R1.H2, 4_3.R1.H2 (vacuous where false)
 *
 * Output: one line per prime with S(p), F(p) = S/p - log(p)/2 - c0 and the margins, and a summary of the
 * minimum margin of each leaf over all primes processed.
 *
 * Build: gcc -O3 -march=native -fopenmp -o leaf_check leaf_check.c -lm
 * Usage: ./leaf_check range LO HI [every]   (all primes in [LO, HI], printing every `every`-th line)
 *        ./leaf_check list < primes.txt
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef long long ll;

static const double C0 = 0.239934103632069;

/* sum_{j=0}^{n-1} floor((a j + b) / m) for n, m > 0, a, b >= 0 (AtCoder floor_sum), exact in 128 bits */
static i128 floor_sum(i128 n, i128 m, i128 a, i128 b) {
    i128 ans = 0;
    while (1) {
        if (a >= m) { ans += (n - 1) * n / 2 * (a / m); a %= m; }
        if (b >= m) { ans += n * (b / m); b %= m; }
        i128 y_max = a * n + b;
        if (y_max < m) break;
        n = y_max / m;
        b = y_max % m;
        i128 t = m; m = a; a = t;
    }
    return ans;
}

/* G(a, m) = sum_{j=1}^{m-1} (-1)^floor(a j / m) */
static ll G(ll a, ll m) {
    if (m <= 1) return 0;
    i128 odd = floor_sum(m, m, a, 0) - 2 * floor_sum(m, 2 * m, a, 0);
    return (ll)(m - 1) - 2 * (ll)odd;
}

static int is_prime(ll n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (ll d = 3; d * d <= n; d += 2) if (n % d == 0) return 0;
    return 1;
}

static ll inv_mod(ll a, ll p) { /* a^{-1} mod p, p prime, by extended Euclid */
    ll t = 0, nt = 1, r = p, nr = a % p;
    while (nr) { ll q = r / nr, x; x = t - q * nt; t = nt; nt = x; x = r - q * nr; r = nr; nr = x; }
    return t < 0 ? t + p : t;
}

typedef struct {
    ll p, S;
    double F, m_r1h2, m_l1, m_r2h1, m_r2h2, m_43, m_42r2, p_42r3, p_2sltm;
} res_t;

static void eval_prime(ll p, res_t *o) {
    ll n = (p - 1) / 2, s = (ll)floor(sqrt((double)n));
    while (s * s > n) s--;
    while ((s + 1) * (s + 1) <= n) s++;
    ll S = 0, small = 0, tail96 = 0, tail224 = 0, reps = 0;
    long double M = 0;
    ll sumfloor = 0, b1 = 0, b2 = 0;
    for (ll a = 1; a < p; a += 2) {
        ll ra = G(a, p);
        ll k = (a - 1) / 2;
        S += ra;
        if (k <= s) small += ra;
        if (k >= 96 && k <= p / 2 - 1) tail96 += ra;
        if (k >= 224 && k <= p / 2 - 1) tail224 += ra;
        M += (long double)p / (long double)a;
        sumfloor += p / a;
        if (a >= 3) {
            ll g = G(a, p % a);
            if (2 * a > p) b1 += g; else b2 += g;
        }
        if (a > 3) {
            ll ia = inv_mod(a, p);
            if ((ia & 1) && a < ia) reps += ra;
        }
    }
    o->p = p; o->S = S;
    o->F = (double)S / (double)p - 0.5 * log((double)p) - C0;
    o->m_r1h2 = (double)(2.0L * S - M);
    o->m_l1 = (double)((S - small) - (s + 1) * (s + 1));
    o->m_r2h1 = (double)(5 * b1 + 2 * sumfloor);
    o->m_r2h2 = (double)(5 * b2 + 2 * sumfloor);
    o->m_43 = (double)(10 * tail96 + p);
    if (p % 3 == 1) o->m_42r2 = (double)(6 * reps - (p + 5)); else o->m_42r2 = (double)(2 * reps - (p + 1));
    o->p_42r3 = (double)(5 * tail224 + 7 * p);
    o->p_2sltm = o->m_r1h2; /* the premise 2S < M holds exactly where this margin is negative */
}

static const char *NAMES[] = {"L_11_R1_H2 (2S-M)", "L_11_R1_H2_R1_H2", "L_11_R2_H1", "L_11_R2_H2", "L_43_R2_H2",
                              "L_42_R2 (H1/H2)", "P_42_R3 (5sum+7p)"};

int main(int argc, char **argv) {
    ll *ps = NULL; size_t np = 0, cap = 0; ll every = 1;
    if (argc >= 4 && !strcmp(argv[1], "range")) {
        ll lo = atoll(argv[2]), hi = atoll(argv[3]);
        if (argc >= 5) every = atoll(argv[4]);
        for (ll q = lo | 1; q <= hi; q += 2) if (is_prime(q)) {
            if (np == cap) { cap = cap ? 2 * cap : 1024; ps = realloc(ps, cap * sizeof(ll)); }
            ps[np++] = q;
        }
    } else if (argc >= 2 && !strcmp(argv[1], "list")) {
        ll q;
        while (scanf("%lld", &q) == 1) if (is_prime(q) && q > 2) {
            if (np == cap) { cap = cap ? 2 * cap : 1024; ps = realloc(ps, cap * sizeof(ll)); }
            ps[np++] = q;
        }
    } else { fprintf(stderr, "usage: %s range LO HI [every] | list < primes\n", argv[0]); return 1; }
    res_t *R = calloc(np, sizeof(res_t));
    #pragma omp parallel for schedule(dynamic, 4)
    for (size_t i = 0; i < np; i++) eval_prime(ps[i], &R[i]);
    double mins[7]; ll argm[7]; double minF = 1e9; ll argF = 0; size_t neg2s = 0;
    for (int t = 0; t < 7; t++) { mins[t] = 1e300; argm[t] = 0; }
    printf("p S(p) F(p) 2S-M L1 R2H1 R2H2 L43 L42R2 P42R3\n");
    for (size_t i = 0; i < np; i++) {
        res_t *o = &R[i];
        double v[7] = {o->m_r1h2, o->m_l1, o->m_r2h1, o->m_r2h2, o->m_43, o->m_42r2, o->p_42r3};
        for (int t = 0; t < 7; t++) if (v[t] < mins[t]) { mins[t] = v[t]; argm[t] = o->p; }
        if (o->F < minF) { minF = o->F; argF = o->p; }
        if (o->p_2sltm < 0) neg2s++;
        if (i % every == 0 || o->m_l1 < 0 || o->m_r2h1 < 0 || o->m_r2h2 < 0 || o->m_43 < 0 || o->m_42r2 <= 0 || o->m_r1h2 < 0)
            printf("%lld %lld %.4f %.0f %.0f %.0f %.0f %.0f %.0f %.0f\n", o->p, o->S, o->F, v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
    }
    printf("# primes processed: %zu (from %lld to %lld)\n", np, np ? ps[0] : 0, np ? ps[np - 1] : 0);
    printf("# min F(p) = %.4f at p = %lld; primes with 2S < M: %zu\n", minF, argF, neg2s);
    for (int t = 0; t < 7; t++) printf("# min %-20s = %.0f at p = %lld\n", NAMES[t], mins[t], argm[t]);
    return 0;
}
