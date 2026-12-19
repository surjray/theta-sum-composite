/*
 * steps_exact.c: exact values, for every prime p in a range, of the quantities that the open steps
 * of the Left to Solve reduction trees for Arxiv.2501.03234 (conjectures 1.1, 4.1 to 4.3) bound,
 * on the main branch and in the pending pull requests that state checkable hypotheses.
 *
 * Rows.  For an odd prime p and odd a < p:  r(a) = sum_{j=1}^{p-1} (-1)^floor(a j / p).
 * For a >= 3,  r(a) = floor(p/a) + G(a, p mod a),  G(x, y) = sum_{j=1}^{y-1} (-1)^floor(x j / y)
 * (the Euclid step F_step of the site's reduction conjecture_1_1.R2), and r(1) = p - 1.
 * G is evaluated by the recursion that the Lean evaluator of ../lean/OMADisproof/Core.lean proves
 * correct: Euclid steps for G, periodicity x -> x mod 2y, the shift x -> x - y that turns G into
 * H(h, k) = sum_{j=1}^{k-1} (-1)^(j + floor(h j / k)), H = 0 for odd h, k, and Hardy's reciprocity
 * H(h, k) = -1 - H(k, h) for h + k odd.  This program shares no code with leaf_check.c (floor
 * sums) or rows_direct.c (direct count); the three agree wherever they overlap.
 *
 * Columns (n = (p-1)/2, s = isqrt(n), k is the row index, a = 2k+1; "tail(c)" = sum_{k=c}^{n-1} r(2k+1)):
 *   p, S                      S(p) = sum of all odd rows
 *   m_11_R1_H2                2 S(p) - M(p), M(p) = sum_{a odd < p} p/a           (>= 0 is the step)
 *   m_11_R1_H2_R1_H2          tail(s+1) - (s+1)^2                                 (>= 0; FALSE at two primes)
 *   m_11_R2_H1                5 B1 + 2 D,  B1 = sum_{a odd, p/2 < a < p} G(a, p mod a),
 *                             D = sum_{a odd < p} floor(p/a)                      (>= 0)
 *   m_11_R2_H2                5 B2 + 2 D,  B2 = sum_{a odd, 3 <= a < p/2} G(a, p mod a)   (>= 0)
 *   m_43_R2_H2                10 tail(96) + p                                     (>= 0)
 *   m_42_R1_H2_R2             6 R - (p+5) if p = 1 mod 3, 2 R - (p+1) if p = 2 mod 3, R = sum of r(a)
 *                             over odd a > 3 with odd inverse a' mod p and a < a'  (> 0)
 *   v_42_R1_H2_R3_premise     5 tail(224) + 7 p   (the premise of that reduction holds iff this is < 0)
 *   pr317994_H2               tail(isqrt(n/2))                                    (>= 0)
 *   pr292645_R2H1R1H2R1_H1    p (4 floor(log2 p) + 2) + 29 B1                     (>= 0)
 *   pr196865_H1, pr196865_H2  5 B2' + D with B2' the part of B2 with floor(p/a) = 2, resp. >= 3  (>= 0)
 *   pr270323_H2               sum of r(a) over odd a with odd inverse a', a < a', a^2 > 6p   (>= 0)
 *   pr270323_H1_a             if 2p+1 is prime: the least odd a with a^2 <= 2p+1 whose inverse b is odd
 *                             and a < b < p (0 if there is none: the step would fail); -1 if 2p+1 is composite
 *   alt_tail                  tail(L) - L(L+1)/2 with L = s/2 + 1  (the variant of steps-audit/README.md)
 *
 * Build: gcc -O3 -march=native -fopenmp -o steps_exact steps_exact.c -lm
 * Usage: ./steps_exact LO HI > table.csv      (all primes in [LO, HI], HI < 2^31)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef long long ll;
typedef unsigned long long ull;

/* G(x, y) for gcd(x, y) = 1 */
static inline ll G_eval(ull x, ull y) {
    ll acc = 0, sign = 1;
    int tag = 0; /* 0: G, 1: H */
    for (;;) {
        if (y <= 1) return acc;
        if (tag == 0) {
            if (x == 1) return acc + sign * (ll)(y - 1);
            if (x < y) {
                if ((x & 1) == 0) return acc;
                acc += sign * (ll)(y / x);
                y %= x;
            } else {
                ull xr = x % (2 * y);
                if (xr < y) x = xr; else { x = xr - y; tag = 1; }
            }
        } else {
            if (x < y) {
                if (((x + y) & 1) == 0) return acc;
                acc -= sign; sign = -sign;
                ull t = x; x = y; y = t;
            } else {
                ull xr = x % (2 * y);
                if (xr < y) x = xr; else { x = xr - y; tag = 0; }
            }
        }
    }
}

static int is_prime(ll n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (ll d = 3; d * d <= n; d += 2) if (n % d == 0) return 0;
    return 1;
}

static ll isqrt_ll(ll n) {
    ll s = (ll)floor(sqrt((double)n));
    while (s * s > n) s--;
    while ((s + 1) * (s + 1) <= n) s++;
    return s;
}

typedef struct {
    ll p, S, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, sga, alt;
    double m1;
} res_t;

static void eval_prime(ll p, res_t *o, uint32_t *inv) {
    ll n = (p - 1) / 2, s = isqrt_ll(n), L2 = isqrt_ll(n / 2), La = s / 2 + 1;
    /* inverses mod p of 1..p-1 */
    inv[1] = 1;
    for (ll a = 2; a < p; a++) inv[a] = (uint32_t)(((ull)(p - p / a) * inv[p % a]) % (ull)p);
    ll S = p - 1, D = p, tail_s1 = 0, tail_L2 = 0, tail96 = 0, tail224 = 0, tail_La = 0;
    ll B1 = 0, B2 = 0, B2q2 = 0, B2q3 = 0, reps = 0, long6 = 0, sga = 0;
    long double H = 1.0L;
    if (0 >= L2) tail_L2 += p - 1;      /* row k = 0 (a = 1) */
    /* k = 0 is never >= s+1, 96, 224 or La for the primes of interest; handled generally below */
    if (0 >= s + 1) tail_s1 += p - 1;
    if (0 >= La) tail_La += p - 1;
    int sg = is_prime(2 * p + 1);
    for (ll a = 3; a < p; a += 2) {
        ll k = (a - 1) / 2, q = p / a, rem = p % a;
        ll g = G_eval((ull)a, (ull)rem);
        ll r = q + g;
        S += r; D += q; H += 1.0L / (long double)a;
        if (k >= s + 1) tail_s1 += r;
        if (k >= L2) tail_L2 += r;
        if (k >= La) tail_La += r;
        if (k >= 96 && k < p / 2) tail96 += r;
        if (k >= 224 && k < p / 2) tail224 += r;
        if (2 * a > p) B1 += g; else { B2 += g; if (q == 2) B2q2 += g; else B2q3 += g; }
        ll ia = inv[a];
        if ((ia & 1) && a < ia) {
            if (a > 3) reps += r;
            if (a * a > 6 * p) long6 += r;
            if (sg && sga == 0 && a * a <= 2 * p + 1) sga = a;
        }
    }
    int lg = 0; while ((2LL << lg) <= p) lg++;   /* floor(log2 p) */
    o->p = p; o->S = S;
    o->m1 = (double)(2.0L * (long double)S - (long double)p * H);
    o->m2 = tail_s1 - (s + 1) * (s + 1);
    o->m3 = 5 * B1 + 2 * D;
    o->m4 = 5 * B2 + 2 * D;
    o->m5 = 10 * tail96 + p;
    o->m6 = (p % 3 == 1) ? 6 * reps - (p + 5) : 2 * reps - (p + 1);
    o->m7 = 5 * tail224 + 7 * p;
    o->m8 = tail_L2;
    o->m9 = p * (4 * lg + 2) + 29 * B1;
    o->m10 = 5 * B2q2 + D;
    o->m11 = 5 * B2q3 + D;
    o->m12 = long6;
    o->sga = sg ? sga : -1;
    o->alt = tail_La - La * (La + 1) / 2;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s LO HI\n", argv[0]); return 1; }
    ll lo = atoll(argv[1]), hi = atoll(argv[2]);
    if (lo < 3) lo = 3;
    ll *ps = NULL; size_t np = 0, cap = 0;
    for (ll q = lo | 1; q <= hi; q += 2) if (is_prime(q)) {
        if (np == cap) { cap = cap ? 2 * cap : 4096; ps = realloc(ps, cap * sizeof(ll)); }
        ps[np++] = q;
    }
    res_t *R = calloc(np ? np : 1, sizeof(res_t));
    #pragma omp parallel
    {
        uint32_t *inv = malloc(sizeof(uint32_t) * (size_t)(hi + 2));
        #pragma omp for schedule(dynamic, 8)
        for (size_t i = 0; i < np; i++) eval_prime(ps[i], &R[i], inv);
        free(inv);
    }
    printf("p,S,m_11_R1_H2,m_11_R1_H2_R1_H2,m_11_R2_H1,m_11_R2_H2,m_43_R2_H2,m_42_R1_H2_R2,v_42_R1_H2_R3_premise,"
           "pr317994_H2,pr292645_R2H1R1H2R1_H1,pr196865_H1,pr196865_H2,pr270323_H2,pr270323_H1_a,alt_tail\n");
    for (size_t i = 0; i < np; i++) {
        res_t *o = &R[i];
        printf("%lld,%lld,%.3f,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld,%lld\n",
               o->p, o->S, o->m1, o->m2, o->m3, o->m4, o->m5, o->m6, o->m7, o->m8, o->m9, o->m10, o->m11, o->m12, o->sga, o->alt);
    }
    return 0;
}
