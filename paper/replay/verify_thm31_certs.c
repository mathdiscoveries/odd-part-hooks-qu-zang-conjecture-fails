/*
 * Method C (Qu-Zang Theorem 3.1 Eq. 3.1):
 *   Implements Craig-Dawsey-Han / Qu-Zang Theorem 3.1 verbatim
 *   in exact GMP integer/rational arithmetic.
 *
 * Verifies:
 *   1. Cross-triangulation of Theorem 3.1 * (-q; q)_inf against:
 *        - Methods A1/A2 (diagrams_n35.json): 1 <= k <= 35, 0 <= n <= 35
 *        - Method B (method_b_table.bin):     1 <= k <= 81, 0 <= n <= 365 (29,646 pairs)
 *      and cross-check of pentagonal (-q; q)_inf against direct odd-part Euler product to n = 2000.
 *   2. Full rectangle 1 <= k <= 81, 0 <= n <= 10000:
 *        - Claim (ii) line law for 3 <= k <= 80
 *        - Exact 31 permitted (38 total) violations in Qu-Zang's range (even 8 <= k <= 20, n <= 10000)
 *        - Exact c_max(k) table for all 27 even 8 <= k <= 60 on 0 <= n <= 10000
 *   3. Claim (iv) k = 8 single-period certificate F_8 = A_8 / (1 - q^{5040})^4:
 *        - All 5040 residue lines have Delta^4 = 0, Delta^0..Delta^3 >= 0 past polynomial start
 *        - Sole negative coefficient [q^9]F_8 = -3, and [q^n]F_8 >= 3 for all n >= 16
 *   4. Claim (iv) all-n period-absorption certificates for ALL 27 even k = 8, 10, ..., 60:
 *        - Exact GMP rational cyclic difference solver on S_0 = {1, 3, 5} (K = 15, p = 3)
 *        - Explicit verification of K-periodicity of residual rho_s - D*w_s
 *        - Exact polynomial start bound & Newton forward differences Delta^0..Delta^3 >= 0, Delta^4 = 0
 *        - Stepwise odd-part restoration & tail absorption (min_tail >= neg_mass from e + u onward)
 *        - Explicit audit of tight k = 18 absorption + exact match of restored failure sets
 *   5. Companion IMG02:
 *        - Signs of the exact D(k, n) for odd k = 3, 5, 7, 9, 11, 13 at every 0 <= n <= 30000
 *        - Exact last-crossing starts N*(k) = 82, 587, 2202, 5908, 13009, 25122
 *        - Direct check of Dong-Ji log-concavity q(s)^2 >= q(s-1)q(s+1) for 33 <= s <= 29999 (81999 with --side-15-17; s=32 fails)
 *        - Exact all-n tail certificates via h = 315 periodic-slope + boundary induction for k = 3..13
 *        - Compare D_a, D_e and D_f exactly for 3 <= k <= 30.
 *          Dq is accumulated in 1-q. The quadratic correction -2 in z
 *          is outside these comparisons.
 *        - Optional labelled side check (--side-15-17): odd k = 15 (n <= 50000) and k = 17 (n <= 82000).
 */

#include <assert.h>
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_RECT_K 81
#define MAX_RECT_N 10000
#define METHOD_B_K 181
#define METHOD_B_N 365

static void die(const char *msg) {
    fprintf(stderr, "FAIL: %s\n", msg);
    exit(1);
}

static int gcd_int(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int lcm_int(int a, int b) {
    return (a / gcd_int(a, b)) * b;
}

/* Exact polynomial in mpz_t */
typedef struct {
    int deg; /* -1 for zero */
    int cap;
    mpz_t *c;
} zpoly_t;

static void zpoly_init(zpoly_t *p, int cap) {
    if (cap < 4) cap = 4;
    p->deg = -1;
    p->cap = cap;
    p->c = malloc((size_t)cap * sizeof(mpz_t));
    for (int i = 0; i < cap; i++) mpz_init_set_ui(p->c[i], 0);
}

static void zpoly_clear(zpoly_t *p) {
    for (int i = 0; i < p->cap; i++) mpz_clear(p->c[i]);
    free(p->c);
    p->c = NULL;
    p->deg = -1;
    p->cap = 0;
}

static void zpoly_ensure(zpoly_t *p, int need_deg) {
    if (need_deg < p->cap) return;
    int ncap = p->cap;
    while (ncap <= need_deg) ncap *= 2;
    p->c = realloc(p->c, (size_t)ncap * sizeof(mpz_t));
    for (int i = p->cap; i < ncap; i++) mpz_init_set_ui(p->c[i], 0);
    p->cap = ncap;
}

static void zpoly_trim(zpoly_t *p) {
    int d = p->deg;
    while (d >= 0 && mpz_sgn(p->c[d]) == 0) d--;
    p->deg = d;
}

/* Compute Gaussian binomial [n choose k]_{q^2} in exact mpz_t */
static void gauss_q2(zpoly_t *out, int n, int k) {
    if (k < 0 || k > n) {
        zpoly_init(out, 4);
        return;
    }
    if (k > n - k) k = n - k;
    int deg = 2 * k * (n - k);
    zpoly_init(out, deg + 4);
    mpz_set_ui(out->c[0], 1);
    out->deg = 0;
    /* Multiply by (1 - q^{2(n - k + j)}) / (1 - q^{2j}) for j = 1..k */
    for (int j = 1; j <= k; j++) {
        int num_step = 2 * (n - k + j);
        int den_step = 2 * j;
        /* Multiply by (1 - q^{num_step}) */
        int nd = out->deg + num_step;
        zpoly_ensure(out, nd);
        for (int i = nd; i >= num_step; i--) {
            mpz_sub(out->c[i], out->c[i], out->c[i - num_step]);
        }
        out->deg = nd;
        /* Exact division by (1 - q^{den_step}): c[i] += c[i - den_step] ascending */
        for (int i = den_step; i <= out->deg; i++) {
            mpz_add(out->c[i], out->c[i], out->c[i - den_step]);
        }
        /* Verify tail above expected degree is identically zero */
        zpoly_trim(out);
    }
    assert(out->deg == deg);
}

/* Rational representation R(q) = H(q) + sum_{s=1}^{max_s} rho[s](q) / (1 - q^s), deg(rho[s]) < s */
typedef struct {
    int max_s;
    zpoly_t H;
    zpoly_t *rho; /* 1..max_s */
} rat_series_t;

static void rat_init(rat_series_t *R, int max_s) {
    R->max_s = max_s;
    zpoly_init(&R->H, max_s * 4 + 16);
    R->rho = malloc((size_t)(max_s + 1) * sizeof(zpoly_t));
    for (int s = 0; s <= max_s; s++) zpoly_init(&R->rho[s], s + 4);
}

static void rat_clear(rat_series_t *R) {
    zpoly_clear(&R->H);
    for (int s = 0; s <= R->max_s; s++) zpoly_clear(&R->rho[s]);
    free(R->rho);
}

/* Add sign * poly(q) * q^shift / (1 - q^s) into R using exact Euclidean division:
 * q^m / (1 - q^s) = q^{m % s} / (1 - q^s) - sum_{r = m%s, r < m, step s} q^r
 */
static void rat_add_term(rat_series_t *R, int s, int shift, const zpoly_t *poly, int sign) {
    assert(s >= 1 && s <= R->max_s);
    assert(sign != 0);
    /* |sign| is a multiplier: verify_img02_tail_cert passes +-2K. */
    unsigned long mult = (unsigned long)(sign > 0 ? sign : -sign);
    if (poly->deg < 0) return;
    int max_m = shift + poly->deg;
    zpoly_ensure(&R->H, max_m);
    zpoly_ensure(&R->rho[s], s - 1);
    for (int idx = 0; idx <= poly->deg; idx++) {
        if (mpz_sgn(poly->c[idx]) == 0) continue;
        int m = shift + idx;
        int rem = m % s;
        if (sign > 0) {
            mpz_addmul_ui(R->rho[s].c[rem], poly->c[idx], mult);
        } else {
            mpz_submul_ui(R->rho[s].c[rem], poly->c[idx], mult);
        }
        if (rem > R->rho[s].deg) R->rho[s].deg = rem;
        for (int r = rem; r < m; r += s) {
            if (sign > 0) {
                mpz_submul_ui(R->H.c[r], poly->c[idx], mult);
            } else {
                mpz_addmul_ui(R->H.c[r], poly->c[idx], mult);
            }
            if (r > R->H.deg) R->H.deg = r;
        }
    }
    zpoly_trim(&R->H);
    zpoly_trim(&R->rho[s]);
}

/* Add sign * R_i(q) from Qu-Zang Theorem 3.1 Eq. (3.1) verbatim */
static void rat_add_thm31(rat_series_t *R, int i, int sign) {
    /* First sum: j = 0 .. ceil(i/2) - 1 = (i - 1) / 2 */
    int j1_max = (i - 1) / 2;
    for (int j = 0; j <= j1_max; j++) {
        zpoly_t g_outer;
        gauss_q2(&g_outer, i - j - 1, j);
        for (int k = 0; k <= j; k++) {
            zpoly_t g_inner, prod;
            gauss_q2(&g_inner, j, k);
            int pdeg = g_outer.deg + g_inner.deg;
            zpoly_init(&prod, pdeg + 4);
            for (int a = 0; a <= g_outer.deg; a += 2) {
                if (mpz_sgn(g_outer.c[a]) == 0) continue;
                for (int b = 0; b <= g_inner.deg; b += 2) {
                    if (mpz_sgn(g_inner.c[b]) == 0) continue;
                    mpz_addmul(prod.c[a + b], g_outer.c[a], g_inner.c[b]);
                }
            }
            prod.deg = pdeg;
            zpoly_trim(&prod);
            int s = 2 * i + 2 * k - 4 * j;
            int shift = i + k * k;
            int term_sign = (k % 2 == 0) ? sign : -sign;
            rat_add_term(R, s, shift, &prod, term_sign);
            zpoly_clear(&g_inner);
            zpoly_clear(&prod);
        }
        zpoly_clear(&g_outer);
    }

    /* Second sum: j = 0 .. floor(i/2) - 1 = i / 2 - 1 */
    int j2_max = i / 2 - 1;
    for (int j = 0; j <= j2_max; j++) {
        zpoly_t g_outer;
        gauss_q2(&g_outer, i - j - 2, j);
        for (int k = 0; k <= j; k++) {
            zpoly_t g_inner, prod;
            gauss_q2(&g_inner, j, k);
            int pdeg = g_outer.deg + g_inner.deg;
            zpoly_init(&prod, pdeg + 4);
            for (int a = 0; a <= g_outer.deg; a += 2) {
                if (mpz_sgn(g_outer.c[a]) == 0) continue;
                for (int b = 0; b <= g_inner.deg; b += 2) {
                    if (mpz_sgn(g_inner.c[b]) == 0) continue;
                    mpz_addmul(prod.c[a + b], g_outer.c[a], g_inner.c[b]);
                }
            }
            prod.deg = pdeg;
            zpoly_trim(&prod);
            int s = 2 * i + 2 * k - 4 * j - 2;
            int shift = 3 * i - 4 * j - 3 + k * k + 2 * k;
            int term_sign = (k % 2 == 0) ? sign : -sign;
            rat_add_term(R, s, shift, &prod, term_sign);
            zpoly_clear(&g_inner);
            zpoly_clear(&prod);
        }
        zpoly_clear(&g_outer);
    }
}

/* Expand R(q) into exact integer coefficients coeff[0..N] */
static void rat_expand(const rat_series_t *R, mpz_t *coeff, int N) {
    for (int n = 0; n <= N; n++) {
        if (n <= R->H.deg) {
            mpz_set(coeff[n], R->H.c[n]);
        } else {
            mpz_set_ui(coeff[n], 0);
        }
    }
    for (int s = 1; s <= R->max_s; s++) {
        if (R->rho[s].deg < 0) continue;
        for (int r = 0; r <= R->rho[s].deg; r++) {
            if (mpz_sgn(R->rho[s].c[r]) == 0) continue;
            for (int n = r; n <= N; n += s) {
                mpz_add(coeff[n], coeff[n], R->rho[s].c[r]);
            }
        }
    }
}

/* Multiply series in-place by (-q; q)_inf = prod_{m>=1}(1-q^{2m}) / prod_{m>=1}(1-q^m)
 * using Euler's pentagonal number theorem: O(N * sqrt(N)) GMP ops.
 */
typedef struct {
    int n_pent;
    int *g;
    int *sgn; /* +1 or -1 for prod(1 - q^m) = sum sgn[i] q^{g[i]} */
} pent_table_t;

static void pent_init(pent_table_t *pt, int max_n) {
    int cap = 16;
    pt->g = malloc((size_t)cap * sizeof(int));
    pt->sgn = malloc((size_t)cap * sizeof(int));
    pt->n_pent = 0;
    for (int j = 1;; j++) {
        int g1 = j * (3 * j - 1) / 2;
        int g2 = j * (3 * j + 1) / 2;
        if (g1 > max_n) break;
        if (pt->n_pent + 2 >= cap) {
            cap *= 2;
            pt->g = realloc(pt->g, (size_t)cap * sizeof(int));
            pt->sgn = realloc(pt->sgn, (size_t)cap * sizeof(int));
        }
        int s = (j % 2 == 1) ? -1 : 1;
        pt->g[pt->n_pent] = g1;
        pt->sgn[pt->n_pent] = s;
        pt->n_pent++;
        if (g2 <= max_n) {
            pt->g[pt->n_pent] = g2;
            pt->sgn[pt->n_pent] = s;
            pt->n_pent++;
        }
    }
}

static void pent_clear(pent_table_t *pt) {
    free(pt->g);
    free(pt->sgn);
}

/* out = in * (-q; q)_inf up to degree N */
static void mul_by_odd_part_gf(mpz_t *out, const mpz_t *in, int N, const pent_table_t *pt) {
    /* Step 1: tmp = in * prod(1 - q^{2m}) */
    for (int n = 0; n <= N; n++) {
        mpz_set(out[n], in[n]);
        for (int i = 0; i < pt->n_pent; i++) {
            int sh = 2 * pt->g[i];
            if (sh > n) break;
            if (pt->sgn[i] > 0) {
                mpz_add(out[n], out[n], in[n - sh]);
            } else {
                mpz_sub(out[n], out[n], in[n - sh]);
            }
        }
    }
    /* Step 2: divide out by prod(1 - q^m): out[n] -= sum_{i} sgn[i] * out[n - g[i]] */
    for (int n = 1; n <= N; n++) {
        for (int i = 0; i < pt->n_pent; i++) {
            int sh = pt->g[i];
            if (sh > n) break;
            if (pt->sgn[i] > 0) {
                mpz_sub(out[n], out[n], out[n - sh]);
            } else {
                mpz_add(out[n], out[n], out[n - sh]);
            }
        }
    }
}

/* Check 3: k = 8 single-period certificate F_8 = (R_8 - R_9) / ((1-q)(1-q^3)(1-q^5)) = A_8 / (1 - q^{5040})^4 */
static void verify_k8_single_period(void) {
    rat_series_t R;
    rat_init(&R, 20);
    rat_add_thm31(&R, 8, +1);
    rat_add_thm31(&R, 9, -1);

    /* Check all active periods divide 5040 */
    const int L = 5040;
    for (int s = 1; s <= R.max_s; s++) {
        if (R.rho[s].deg >= 0) {
            if (L % s != 0) die("k=8 period does not divide 5040");
        }
    }

    /* Degree bound for A_8(q) = (1 - q^5040)^4 F_8(q):
     * (1 - q^5040) R(q) has deg <= 5040 + max(deg H, 0).
     * ((1 - q^5040)^3 / ((1-q)(1-q^3)(1-q^5))) has deg = 3*5040 - 9.
     * So deg(A_8) <= 4*5040 - 9 + max(deg H, 0).
     * Along each residue r mod 5040, F_8(r + 5040*m) is an exact polynomial of degree <= 3
     * for all m >= m0 where r + 5040*m0 > deg(A_8) - 4*5040? Even more conservatively,
     * for all m >= m0 with 5040*m0 > deg(A_8) => m0 = deg(A_8)/5040 + 1 <= 5.
     * Compute F_8 up to N = (m0 + 5) * 5040!
     */
    int degH = (R.H.deg > 0) ? R.H.deg : 0;
    int degA_bound = 4 * L - 9 + degH;
    int m0 = degA_bound / L + 1;
    int N = (m0 + 5) * L;
    mpz_t *F = malloc((size_t)(N + 1) * sizeof(mpz_t));
    for (int n = 0; n <= N; n++) mpz_init(F[n]);
    rat_expand(&R, F, N);

    /* Divide by (1-q), (1-q^3), (1-q^5) */
    const int parts[3] = {1, 3, 5};
    for (int p = 0; p < 3; p++) {
        int a = parts[p];
        for (int n = a; n <= N; n++) mpz_add(F[n], F[n], F[n - a]);
    }

    /* Check finite prefix 0 <= n <= m0 * L + L - 1 */
    int neg_count = 0;
    for (int n = 0; n <= N; n++) {
        if (mpz_sgn(F[n]) < 0) {
            if (n != 9 || mpz_cmp_si(F[n], -3) != 0) {
                fprintf(stderr, "FAIL: k=8 single-period unexpected negative at n=%d\n", n);
                exit(1);
            }
            neg_count++;
        }
        if (n >= 16 && mpz_cmp_si(F[n], 3) < 0) {
            fprintf(stderr, "FAIL: k=8 single-period F[%d] < 3\n", n);
            exit(1);
        }
    }
    if (neg_count != 1) die("k=8 single-period expected sole negative at n=9");

    /* Verify all 5040 residue lines have Delta^4 = 0 at m = m0 and Delta^0..Delta^3 >= 0, Delta^0 >= 3 */
    mpz_t d0, d1, d2, d3, d4, y[5];
    mpz_init(d0); mpz_init(d1); mpz_init(d2); mpz_init(d3); mpz_init(d4);
    for (int j = 0; j < 5; j++) mpz_init(y[j]);
    for (int r = 0; r < L; r++) {
        for (int j = 0; j < 5; j++) mpz_set(y[j], F[r + (m0 + j) * L]);
        mpz_set(d0, y[0]);
        mpz_sub(d1, y[1], y[0]);
        /* d2 = y2 - 2 y1 + y0 */
        mpz_sub(d2, y[2], y[1]); mpz_sub(d2, d2, d1);
        /* d3 = y3 - 3 y2 + 3 y1 - y0 */
        mpz_t t1, t2;
        mpz_init(t1); mpz_init(t2);
        mpz_sub(t1, y[3], y[2]);
        mpz_sub(t2, y[2], y[1]);
        mpz_sub(t1, t1, t2);
        mpz_sub(d3, t1, d2);
        /* d4 = (y4 - 4 y3 + 6 y2 - 4 y1 + y0) */
        mpz_sub(t1, y[4], y[3]);
        mpz_sub(t2, y[3], y[2]);
        mpz_sub(t1, t1, t2);
        mpz_t t3;
        mpz_init(t3);
        mpz_sub(t2, y[3], y[2]);
        mpz_sub(t3, y[2], y[1]);
        mpz_sub(t2, t2, t3);
        mpz_sub(t1, t1, t2);
        mpz_sub(d4, t1, d3);
        mpz_clear(t1); mpz_clear(t2); mpz_clear(t3);

        if (mpz_sgn(d4) != 0) {
            fprintf(stderr, "FAIL: k=8 residue %d has Delta^4 != 0\n", r);
            exit(1);
        }
        if (mpz_cmp_si(d0, 3) < 0 || mpz_sgn(d1) < 0 || mpz_sgn(d2) < 0 || mpz_sgn(d3) < 0) {
            fprintf(stderr, "FAIL: k=8 residue %d failed Newton difference nonnegativity\n", r);
            exit(1);
        }
    }
    printf("[PASS] Claim (iv) k = 8 single-period certificate (L=5040, degH=%d, m0=%d): sole negative [q^9]F_8 = -3, [q^n]F_8 >= 3 for all n >= 16, all 5040 residue lines exact degree <= 3 with Delta^0 >= 3, Delta^1..3 >= 0, Delta^4 = 0.\n",
           degH, m0);

    mpz_clear(d0); mpz_clear(d1); mpz_clear(d2); mpz_clear(d3); mpz_clear(d4);
    for (int j = 0; j < 5; j++) mpz_clear(y[j]);
    for (int n = 0; n <= N; n++) mpz_clear(F[n]);
    free(F);
    rat_clear(&R);
}

/* Check 4: All-n period-absorption certificate for a single even k (8 <= k <= 60).
 * Uses S_0 = {1, 3, 5}, K = 15, p = 3, exact mpq_t cyclic difference solver,
 * exact degree bound, Newton differences, stepwise odd-part restoration,
 * and final tail absorption.
 */
static void verify_alln_even_k(int k, int expected_cmax) {
    rat_series_t R;
    rat_init(&R, 2 * (k + 2));
    rat_add_thm31(&R, k, +1);
    rat_add_thm31(&R, k + 1, -1);

    const int S0[3] = {1, 3, 5};
    const int p = 3;
    const int K = 15;
    const int degD = 1 + 3 + 5;

    /* For each active s, solve cyclic differences for a = 1, 3, 5 sequentially in exact mpq_t */
    mpq_t **w = calloc((size_t)(R.max_s + 1), sizeof(mpq_t *));
    mpq_t sum_min_w;
    mpq_init(sum_min_w);
    mpq_set_ui(sum_min_w, 0, 1);

    for (int s = 1; s <= R.max_s; s++) {
        if (R.rho[s].deg < 0) continue;
        mpq_t *cur = malloc((size_t)s * sizeof(mpq_t));
        mpq_t *nxt = malloc((size_t)s * sizeof(mpq_t));
        for (int i = 0; i < s; i++) {
            mpq_init(cur[i]);
            mpq_init(nxt[i]);
            if (i <= R.rho[s].deg) {
                mpq_set_z(cur[i], R.rho[s].c[i]);
            } else {
                mpq_set_ui(cur[i], 0, 1);
            }
        }
        /* Peel off each a in S0 */
        mpq_t mean, acc, tmp;
        mpq_init(mean); mpq_init(acc); mpq_init(tmp);
        for (int idx = 0; idx < p; idx++) {
            int a = S0[idx];
            int g = gcd_int(s, a);
            int orb = s / g;
            for (int r = 0; r < g; r++) {
                mpq_set_ui(mean, 0, 1);
                for (int t = 0; t < orb; t++) {
                    int pos = (r + t * a) % s;
                    mpq_add(mean, mean, cur[pos]);
                }
                mpq_set_ui(tmp, (unsigned long)orb, 1);
                mpq_div(mean, mean, tmp);
                /* Cumulative sum of (cur[pos] - mean), then subtract its mean */
                mpq_set_ui(acc, 0, 1);
                mpq_t u_mean;
                mpq_init(u_mean);
                mpq_set_ui(u_mean, 0, 1);
                for (int t = 0; t < orb; t++) {
                    int pos = (r + t * a) % s;
                    mpq_sub(tmp, cur[pos], mean);
                    mpq_add(acc, acc, tmp);
                    mpq_set(nxt[pos], acc);
                    mpq_add(u_mean, u_mean, acc);
                }
                mpq_set_ui(tmp, (unsigned long)orb, 1);
                mpq_div(u_mean, u_mean, tmp);
                for (int t = 0; t < orb; t++) {
                    int pos = (r + t * a) % s;
                    mpq_sub(nxt[pos], nxt[pos], u_mean);
                }
                mpq_clear(u_mean);
            }
            for (int i = 0; i < s; i++) mpq_set(cur[i], nxt[i]);
        }

        /* EXPLICIT VERIFICATION: apply D = (1-q)(1-q^3)(1-q^5) cyclically to w_s = cur,
         * compute res = rho_s - D*w_s on Z/sZ, and assert res[i] == res[(i + K) % s] for all i!
         */
        mpq_t *dw = malloc((size_t)s * sizeof(mpq_t));
        mpq_t *dw2 = malloc((size_t)s * sizeof(mpq_t));
        for (int i = 0; i < s; i++) {
            mpq_init(dw[i]);
            mpq_init(dw2[i]);
            mpq_set(dw[i], cur[i]);
        }
        for (int idx = 0; idx < p; idx++) {
            int a = S0[idx];
            for (int i = 0; i < s; i++) {
                int prev = (i - a) % s;
                if (prev < 0) prev += s;
                mpq_sub(dw2[i], dw[i], dw[prev]);
            }
            for (int i = 0; i < s; i++) mpq_set(dw[i], dw2[i]);
        }
        for (int i = 0; i < s; i++) {
            if (i <= R.rho[s].deg) {
                mpq_set_z(tmp, R.rho[s].c[i]);
            } else {
                mpq_set_ui(tmp, 0, 1);
            }
            mpq_sub(dw[i], tmp, dw[i]);
        }
        for (int i = 0; i < s; i++) {
            if (!mpq_equal(dw[i], dw[(i + K) % s])) {
                fprintf(stderr, "FAIL: k=%d s=%d residual rho_s - D*w_s not K-periodic!\n", k, s);
                exit(1);
            }
        }
        for (int i = 0; i < s; i++) { mpq_clear(dw[i]); mpq_clear(dw2[i]); }
        free(dw); free(dw2);

        /* Track min(w_s) */
        mpq_t min_ws;
        mpq_init(min_ws);
        mpq_set(min_ws, cur[0]);
        for (int i = 1; i < s; i++) {
            if (mpq_cmp(cur[i], min_ws) < 0) mpq_set(min_ws, cur[i]);
        }
        mpq_add(sum_min_w, sum_min_w, min_ws);
        mpq_clear(min_ws);

        w[s] = cur;
        for (int i = 0; i < s; i++) mpq_clear(nxt[i]);
        free(nxt);
        mpq_clear(mean); mpq_clear(acc); mpq_clear(tmp);
    }

    /* Exact degree bound for (1 - q^K)^{p+1} (F - W):
     * D_max = (p + 1) * K + max(deg(H) - deg(D), 0)
     */
    int degH = (R.H.deg > 0) ? R.H.deg : 0;
    int extra = (degH > degD) ? (degH - degD) : 0;
    int D_max = (p + 1) * K + extra;
    int m_start = D_max / K + 1;

    /* Evaluate F - W along each residue r mod K at m_start .. m_start + 4,
     * verify Delta^4 == 0, then shift m_pos forward until Delta^1..3 >= 0 and
     * Delta^0 + sum_min_w >= 0 on ALL K residue lines!
     */
    int init_N = (m_start + 6) * K + 200;
    mpz_t *F0 = malloc((size_t)(init_N + 1) * sizeof(mpz_t));
    for (int n = 0; n <= init_N; n++) mpz_init(F0[n]);
    rat_expand(&R, F0, init_N);
    for (int idx = 0; idx < p; idx++) {
        int a = S0[idx];
        for (int n = a; n <= init_N; n++) mpz_add(F0[n], F0[n], F0[n - a]);
    }

    int T_base = 0;
    mpq_t y[5], d0, d1, d2, d3, d4, wsum, val, tmp1, tmp2;
    for (int j = 0; j < 5; j++) mpq_init(y[j]);
    mpq_init(d0); mpq_init(d1); mpq_init(d2); mpq_init(d3); mpq_init(d4);
    mpq_init(wsum); mpq_init(val); mpq_init(tmp1); mpq_init(tmp2);

    for (int r = 0; r < K; r++) {
        for (int j = 0; j < 5; j++) {
            int n = r + (m_start + j) * K;
            mpq_set_z(y[j], F0[n]);
            mpq_set_ui(wsum, 0, 1);
            for (int s = 1; s <= R.max_s; s++) {
                if (w[s]) mpq_add(wsum, wsum, w[s][n % s]);
            }
            mpq_sub(y[j], y[j], wsum);
        }
        /* Newton differences at m_start */
        mpq_set(d0, y[0]);
        mpq_sub(d1, y[1], y[0]);
        mpq_sub(tmp1, y[2], y[1]); mpq_sub(d2, tmp1, d1);
        mpq_sub(tmp1, y[3], y[2]); mpq_sub(tmp2, y[2], y[1]); mpq_sub(tmp1, tmp1, tmp2);
        mpq_sub(d3, tmp1, d2);
        mpq_sub(tmp1, y[4], y[3]); mpq_sub(tmp2, y[3], y[2]); mpq_sub(tmp1, tmp1, tmp2);
        mpq_t tA, tB;
        mpq_init(tA); mpq_init(tB);
        mpq_sub(tA, y[3], y[2]); mpq_sub(tB, y[2], y[1]); mpq_sub(tA, tA, tB);
        mpq_sub(tmp1, tmp1, tA);
        mpq_sub(d4, tmp1, d3);
        mpq_clear(tA); mpq_clear(tB);

        if (mpq_sgn(d4) != 0) {
            fprintf(stderr, "FAIL: k=%d residue %d has Delta^4(F-W) != 0 at m_start=%d\n", k, r, m_start);
            exit(1);
        }
        if (mpq_sgn(d3) <= 0) {
            fprintf(stderr, "FAIL: k=%d residue %d has non-positive leading cubic coeff!\n", k, r);
            exit(1);
        }

        /* Advance m by Newton shift: d0 += d1; d1 += d2; d2 += d3 until d1, d2 >= 0 and d0 + sum_min_w >= 0 */
        int m_cur = m_start;
        while (1) {
            mpq_add(val, d0, sum_min_w);
            if (mpq_sgn(val) >= 0 && mpq_sgn(d1) >= 0 && mpq_sgn(d2) >= 0 && mpq_sgn(d3) >= 0) break;
            mpq_add(d0, d0, d1);
            mpq_add(d1, d1, d2);
            mpq_add(d2, d2, d3);
            m_cur++;
            /* Safety cap only: the loop exits only when the conditions hold. */
            if (m_cur > 50000000) die("Newton shift did not turn nonnegative");
        }
        if ((long long)r + (long long)m_cur * K > 2000000000LL) die("n_pos overflows int");
        int n_pos = r + m_cur * K;
        if (n_pos > T_base) T_base = n_pos;
    }

    for (int j = 0; j < 5; j++) mpq_clear(y[j]);
    mpq_clear(d0); mpq_clear(d1); mpq_clear(d2); mpq_clear(d3); mpq_clear(d4);
    mpq_clear(wsum); mpq_clear(val); mpq_clear(tmp1); mpq_clear(tmp2);
    mpq_clear(sum_min_w);
    for (int s = 1; s <= R.max_s; s++) {
        if (w[s]) {
            for (int i = 0; i < s; i++) mpq_clear(w[s][i]);
            free(w[s]);
        }
    }
    free(w);
    for (int n = 0; n <= init_N; n++) mpz_clear(F0[n]);
    free(F0);

    /* Now F(n) >= 0 for ALL n >= T_base (with S_0 = {1, 3, 5}).
     * Step 4 & 5: Iteratively add odd parts a = 7, 9, 11, ...
     * Maintain F_cur on [0 .. N_pref] where N_pref >= T_cur + a_next (actually grow prefix as needed!).
     * At each stage, we know F_cur(n) >= 0 for all n >= T_cur.
     * When we add odd part a: F_new(n) = F_old(n) + F_new(n - a).
     * Along each residue mod a, for n >= T_cur, F_old(n) >= 0, so F_new(n) is NONDECREASING!
     * Therefore, if we compute F_new up to B = T_cur + a (or higher to lift the floor!),
     * the minimum of F_new on the final block [B - a + 1 .. B] is a RIGOROUS LOWER BOUND
     * for F_new(n) for ALL n >= B - a + 1!
     * Wait: to make the floor high enough to absorb neg_mass, we can ALSO shift B upward
     * (keeping F_old >= 0 on [T_cur .. B]) before checking absorption!
     * Let's pick a generous prefix N_pref that covers T_base + needed extra parts.
     */
    int N_pref = T_base + 500;
    if (N_pref < 2000) N_pref = 2000;
    /* For larger k up to 60, allow up to 120000 if needed */
    mpz_t *F = NULL;
    int max_a_included = 5;
    int T_cur = T_base;

    /* Helper: grow prefix if needed and test stepwise restoration */
    int certified = 0;
    int cert_u = 0;
    int cert_e = 0;
    int cert_last_neg = 0;
    mpz_t cert_neg_mass, cert_min_tail;
    mpz_init(cert_neg_mass);
    mpz_init(cert_min_tail);

    /* Pick prefix size scaling cleanly with k */
    int pref_limit = T_base + 400 + 20 * k;
    if (k >= 40) pref_limit = T_base + 3000;
    if (k >= 52) pref_limit = T_base + 6000;

    for (int attempt = 0; attempt < 4 && !certified; attempt++) {
        if (attempt > 0) pref_limit *= 2;
        N_pref = pref_limit;
        F = malloc((size_t)(N_pref + 1) * sizeof(mpz_t));
        for (int n = 0; n <= N_pref; n++) mpz_init(F[n]);
        rat_expand(&R, F, N_pref);
        for (int idx = 0; idx < p; idx++) {
            int a = S0[idx];
            for (int n = a; n <= N_pref; n++) mpz_add(F[n], F[n], F[n - a]);
        }

        /* Verify F[n] >= 0 for all T_base <= n <= N_pref (sanity check on Newton certificate!) */
        for (int n = T_base; n <= N_pref; n++) {
            if (mpz_sgn(F[n]) < 0) {
                fprintf(stderr, "FAIL: k=%d Newton certificate violation at n=%d >= T_base=%d\n", k, n, T_base);
                exit(1);
            }
        }

        T_cur = T_base;
        max_a_included = 5;

        for (int a = 7; a <= 151; a += 2) {
            /* Check absorption BEFORE adding a (so smallest omitted odd part is u = a)! */
            /* Wait: first check if F[n] >= 0 for all n >= T_cur holds, find all negatives in [0..T_cur-1],
             * compute neg_mass = sum_{F[r] < 0} (-F[r]), e = least negative index,
             * and check if min_{n >= e + u} F[n] >= neg_mass!
             * For n >= max(e + u, T_cur) we need a proven lower bound for ALL n >= T_cur:
             *   - At a == 7 (just after S_0): we only know F[n] >= 0 for n >= T_base (floor = 0), unless
             *     we have at least one monotonic block. So do absorption check after adding >= 1 part,
             *     OR check directly after adding a = 7, 9, ...!
             */
            int u = a;
            if (max_a_included >= 7) {
                int last_a = max_a_included;
                /* Since F_old >= 0 for n >= T_prev (here T_cur - last_a <= T_prev <= T_cur),
                 * along each residue mod last_a, F is nondecreasing for n >= T_cur!
                 * Specifically, wait: let's keep exact invariant:
                 * INVARIANT: F_cur is nondecreasing along every residue mod last_a for all n >= T_mono,
                 * where T_mono = T_prev (the nonnegativity cutoff of F_old!).
                 * Wait: at step adding `last_a`, F_old[n] >= 0 for all n >= T_old.
                 * So F_cur[n] = F_old[n] + F_cur[n - last_a] >= F_cur[n - last_a] for ALL n >= T_old!
                 * Hence min_{n >= M} F_cur[n] = min_{M <= n < M + last_a} F_cur[n] for ANY M >= T_old!
                 * Let's double check that!
                 * By induction on m >= 0: if n = n_0 + m * last_a with n_0 >= M >= T_old, then
                 * F_cur[n_0 + (m+1)*last_a] = F_old[n_0 + (m+1)*last_a] + F_cur[n_0 + m*last_a]
                 *                          >= 0 + F_cur[n_0 + m*last_a] (since n_0 + (m+1)*last_a > T_old)!
                 * YES!! That's 100% airtight!
                 */
                int first_neg = -1, last_neg = -1;
                mpz_t neg_mass, min_tail;
                mpz_init_set_ui(neg_mass, 0);
                mpz_init(min_tail);

                /* First verify F_cur[n] >= 0 on the final block [N_pref - last_a + 1 .. N_pref]
                 * (which must start >= T_cur) so F_cur[n] >= 0 for ALL n >= N_pref - last_a + 1,
                 * AND in fact find the exact largest negative index <= N_pref!
                 */
                assert(N_pref - last_a + 1 >= T_cur);
                /* Check min on final block [N_pref - last_a + 1 .. N_pref] */
                mpz_set(min_tail, F[N_pref - last_a + 1]);
                for (int n = N_pref - last_a + 2; n <= N_pref; n++) {
                    if (mpz_cmp(F[n], min_tail) < 0) mpz_set(min_tail, F[n]);
                }
                if (mpz_sgn(min_tail) >= 0) {
                    /* All n > N_pref have F[n] >= min_tail >= 0! So every negative index is <= N_pref! */
                    for (int n = 0; n <= N_pref; n++) {
                        if (mpz_sgn(F[n]) < 0) {
                            if (first_neg < 0) first_neg = n;
                            last_neg = n;
                            mpz_sub(neg_mass, neg_mass, F[n]);
                        }
                    }
                    assert(first_neg >= 0); /* n = k+1 is always negative! */
                    /* Compute rigorous lower bound for ALL n >= first_neg + u:
                     * It is min( min_{first_neg + u <= n <= N_pref} F[n], min_tail )!
                     */
                    int start_abs = first_neg + u;
                    if (start_abs <= N_pref - last_a + 1) {
                        for (int n = start_abs; n <= N_pref - last_a; n++) {
                            if (mpz_cmp(F[n], min_tail) < 0) mpz_set(min_tail, F[n]);
                        }
                        if (mpz_cmp(min_tail, neg_mass) >= 0) {
                            certified = 1;
                            cert_u = u;
                            cert_e = first_neg;
                            cert_last_neg = last_neg;
                            mpz_set(cert_neg_mass, neg_mass);
                            mpz_set(cert_min_tail, min_tail);
                            mpz_clear(neg_mass);
                            mpz_clear(min_tail);
                            break;
                        }
                    }
                }
                mpz_clear(neg_mass);
                mpz_clear(min_tail);
            }

            /* Update T_cur for the NEXT step: we need F_cur[n] >= 0 for ALL n >= T_new.
             * With current F_cur nondecreasing mod max_a_included for n >= T_cur:
             * Actually, for the VERY FIRST step (max_a_included == 5), we already know F[n] >= 0 for all n >= T_base!
             * For later steps (max_a_included >= 7), if F[n] >= 0 on [T_scan .. N_pref] where T_scan >= T_cur and
             * N_pref - max_a_included + 1 >= T_scan, then F[n] >= 0 for ALL n >= T_scan!
             */
            int T_nonneg = T_cur;
            if (max_a_included >= 7) {
                /* Find smallest T_nonneg >= T_cur such that F[n] >= 0 for all T_nonneg <= n <= N_pref */
                int last_neg_in_tail = T_cur - 1;
                for (int n = T_cur; n <= N_pref; n++) {
                    if (mpz_sgn(F[n]) < 0) last_neg_in_tail = n;
                }
                T_nonneg = last_neg_in_tail + 1;
                if (T_nonneg > N_pref - max_a_included + 1) {
                    /* Need larger prefix! */
                    break;
                }
            }
            if (T_nonneg + a > N_pref) {
                /* Need larger prefix! */
                break;
            }
            /* Add odd part a: F_new[n] = F_old[n] + F_new[n - a] */
            for (int n = a; n <= N_pref; n++) {
                mpz_add(F[n], F[n], F[n - a]);
            }
            T_cur = T_nonneg;
            max_a_included = a;
        }

        if (certified) {
            /* Step 5b: Restore ALL omitted odd parts u, u+2, ... up to cert_last_neg and verify exact failure set! */
            int check_lim = cert_last_neg;
            if (check_lim < k + expected_cmax + 10) check_lim = k + expected_cmax + 10;
            if (check_lim > N_pref) die("check_lim exceeds N_pref");
            for (int part = cert_u; part <= check_lim; part += 2) {
                for (int n = part; n <= check_lim; n++) {
                    mpz_add(F[n], F[n], F[n - part]);
                }
            }
            /* Verify exact failure set on 0 <= n <= check_lim matches {k+1} U {k+c : c odd, 3 <= c <= expected_cmax} */
            for (int n = 0; n <= check_lim; n++) {
                int is_neg = (mpz_sgn(F[n]) < 0);
                int want_neg = 0;
                if (n == k + 1) want_neg = 1;
                else if (expected_cmax >= 3 && n >= k + 3 && n <= k + expected_cmax && ((n - k) % 2 == 1)) want_neg = 1;
                if (is_neg != want_neg) {
                    fprintf(stderr, "FAIL: k=%d restored failure mismatch at n=%d (is_neg=%d, want_neg=%d)\n",
                            k, n, is_neg, want_neg);
                    exit(1);
                }
            }
        }

        for (int n = 0; n <= N_pref; n++) mpz_clear(F[n]);
        free(F);
    }

    if (!certified) {
        fprintf(stderr, "FAIL: could not certify even k=%d\n", k);
        exit(1);
    }

    gmp_printf("  [CERT k=%2d] c_max=%3d | T_base=%5d | max_a=%2d (u=%2d) | e=%2d | last_neg=%4d | neg_mass=%Zd <= min_tail=%Zd\n",
               k, expected_cmax, T_base, max_a_included, cert_u, cert_e, cert_last_neg, cert_neg_mass, cert_min_tail);

    mpz_clear(cert_neg_mass);
    mpz_clear(cert_min_tail);
    rat_clear(&R);
}

/* Explicit audit of k = 18 tight absorption boundary (checking exact margins at each u) */
static void audit_k18_tight(void) {
    rat_series_t R;
    rat_init(&R, 40);
    rat_add_thm31(&R, 18, +1);
    rat_add_thm31(&R, 19, -1);
    int N = 6000;
    mpz_t *F = malloc((size_t)(N + 1) * sizeof(mpz_t));
    for (int n = 0; n <= N; n++) mpz_init(F[n]);
    rat_expand(&R, F, N);
    const int parts[6] = {1, 3, 5, 7, 9, 11};
    printf("  [AUDIT k=18] step-by-step odd-part absorption check:\n");
    for (int p = 0; p < 6; p++) {
        int a = parts[p];
        for (int n = a; n <= N; n++) mpz_add(F[n], F[n], F[n - a]);
        int u = a + 2;
        int e = -1, last_neg = -1;
        mpz_t neg_mass, min_t;
        mpz_init_set_ui(neg_mass, 0);
        mpz_init(min_t);
        for (int n = 0; n <= N; n++) {
            if (mpz_sgn(F[n]) < 0) {
                if (e < 0) e = n;
                last_neg = n;
                mpz_sub(neg_mass, neg_mass, F[n]);
            }
        }
        mpz_set(min_t, F[e + u]);
        int min_at = e + u;
        for (int n = e + u + 1; n <= N; n++) {
            if (mpz_cmp(F[n], min_t) < 0) {
                mpz_set(min_t, F[n]);
                min_at = n;
            }
        }
        gmp_printf("    after a=%2d (u=%2d): e=%2d, e+u=%2d, last_neg=%3d, neg_mass=%Zd, min(F[e+u..])=%Zd (at n=%d) [%s]\n",
                   a, u, e, e + u, last_neg, neg_mass, min_t, min_at,
                   (mpz_cmp(min_t, neg_mass) >= 0) ? "ABSORBS" : "needs more parts");
        mpz_clear(neg_mass);
        mpz_clear(min_t);
    }
    for (int n = 0; n <= N; n++) mpz_clear(F[n]);
    free(F);
    rat_clear(&R);
}

/* Check 5: IMG02 odd-k all-n tail certificate via h = 315 periodic-slope + boundary induction:
 * Certifies F = T(q) * (C - 1/(1-q) - 2*K*(R_k - R_{k+1})) >= 0 for ALL n >= 0,
 * where T(q) = prod_{s in {1,3,5,7,9}} (1 - q^s)^{-1}, K = k*(k+1), h = 315.
 */
static void verify_img02_tail_cert(int k, int C_const) {
    const int S[5] = {1, 3, 5, 7, 9};
    const int r_cnt = 5;
    const int h = 315;
    int K = k * (k + 1);

    /* Construct V(q) = C - 1/(1-q) - 2*K*(R_k - R_{k+1}) = H_V(q) + sum_m rho_m(q)/(1-q^m) */
    rat_series_t R;
    rat_init(&R, 2 * (k + 2));
    rat_add_thm31(&R, k, -2 * K);
    rat_add_thm31(&R, k + 1, +2 * K);
    /* Add +C to H[0] and -1 to rho[1][0] */
    zpoly_ensure(&R.H, 0);
    mpz_add_ui(R.H.c[0], R.H.c[0], (unsigned long)C_const);
    if (R.H.deg < 0) R.H.deg = 0;
    zpoly_trim(&R.H);
    zpoly_ensure(&R.rho[1], 0);
    mpz_sub_ui(R.rho[1].c[0], R.rho[1].c[0], 1);
    R.rho[1].deg = 0;
    zpoly_trim(&R.rho[1]);

    /* Compute B(q) = prod_{s in S} (1 - q^h) / (1 - q^s): exact polynomial of degree 5*h - 25 = 1550 */
    int degB = r_cnt * h - (1 + 3 + 5 + 7 + 9);
    zpoly_t B;
    zpoly_init(&B, degB + 10);
    mpz_set_ui(B.c[0], 1);
    B.deg = 0;
    for (int idx = 0; idx < r_cnt; idx++) {
        int s = S[idx];
        int nd = B.deg + h;
        zpoly_ensure(&B, nd);
        for (int i = nd; i >= h; i--) mpz_sub(B.c[i], B.c[i], B.c[i - h]);
        B.deg = nd;
        for (int i = s; i <= B.deg; i++) mpz_add(B.c[i], B.c[i], B.c[i - s]);
        zpoly_trim(&B);
    }
    assert(B.deg == degB);

    /* Compute max degree of B * H_V and B * rho_m; pick b = multiple of h exceeding max deg + h */
    int max_deg = B.deg + ((R.H.deg > 0) ? R.H.deg : 0);
    for (int m = 1; m <= R.max_s; m++) {
        if (R.rho[m].deg >= 0) {
            int dm = B.deg + R.rho[m].deg;
            if (dm > max_deg) max_deg = dm;
        }
    }
    /* For the (r_cnt - 1)-fold h-step backward difference of F = T * V:
     * (1 - q^h)^{r_cnt - 1} F = (1 - q^h)^{r_cnt - 1} (B / (1 - q^h)^{r_cnt}) V
     *                         = B * V / (1 - q^h)
     *                         = B * H_V / (1 - q^h) + sum_m (B * rho_m) / ((1 - q^m)(1 - q^h)).
     * Notice for n > deg(B * H_V), [q^n] (B * H_V / (1 - q^h)) is PURELY h-periodic (slope 0, constant in j)!
     * And for each m, let p_m = m / gcd(h, m). Since (1 - q^{p_m * h}) / (1 - q^m) has degree p_m*h - m,
     * for n >= b with b > deg(B * rho_m) + p_m * h - m (wait: we can compute g_m directly up to b + 2*p_m*h
     * and verify slope constancy!), let's use exact b = ((max_deg / h) + 2) * h.
     * Wait: let's check the EXACT condition for g_m(b + i + (j+p_m)*h) - g_m(b + i + j*h) to be constant for all j >= 0:
     * (1 - q^{p_m * h}) * g_m = (B * rho_m) * [(1 - q^{p_m * h})/(1 - q^m)] / (1 - q^h).
     * The numerator polynomial has degree deg(B * rho_m) + p_m * h - m.
     * Dividing by (1 - q^h) makes the coefficients h-periodic for all n > deg(B * rho_m) + p_m * h - m!
     * That is, for n = b + i + (j + p_m)*h > deg(B * rho_m) + p_m*h - m, i.e.,
     * b + i + j*h > deg(B * rho_m) - m!
     * Since b > deg(B * rho_m) already implies b + i + j*h > deg(B * rho_m) - m for ALL i >= 0, j >= 0,
     * the increment delta_m(i) = g_m(b + i + (j + p_m)*h) - g_m(b + i + j*h) IS EXACTLY CONSTANT for ALL j >= 0!!
     */
    int b = ((max_deg / h) + 2) * h;

    /* Common integer scale P_lcm = lcm of all active p_m = m / gcd(h, m) */
    int P_lcm = 1;
    for (int m = 1; m <= R.max_s; m++) {
        if (R.rho[m].deg >= 0) {
            int pm = m / gcd_int(h, m);
            P_lcm = lcm_int(P_lcm, pm);
        }
    }

    /* Accumulate per-residue total slope (scaled by P_lcm) and sum of periodic minima (scaled by P_lcm)! */
    mpz_t *tot_slope = malloc((size_t)h * sizeof(mpz_t));
    mpz_t *tot_min = malloc((size_t)h * sizeof(mpz_t));
    for (int i = 0; i < h; i++) {
        mpz_init_set_ui(tot_slope[i], 0);
        mpz_init_set_ui(tot_min[i], 0);
    }

    /* Contribution from B * H_V / (1 - q^h): purely h-periodic for n >= b (slope 0!) */
    int hlim = b + 2 * h;  /* gh[b + i + h] is read for i < h */
    mpz_t *gh = malloc((size_t)(hlim + 1) * sizeof(mpz_t));
    for (int n = 0; n <= hlim; n++) mpz_init_set_ui(gh[n], 0);
    for (int a = 0; a <= B.deg; a++) {
        if (mpz_sgn(B.c[a]) == 0) continue;
        for (int c = 0; c <= R.H.deg; c++) {
            if (mpz_sgn(R.H.c[c]) == 0) continue;
            mpz_addmul(gh[a + c], B.c[a], R.H.c[c]);
        }
    }
    for (int n = h; n <= hlim; n++) mpz_add(gh[n], gh[n], gh[n - h]);
    mpz_t scaled;
    mpz_init(scaled);
    for (int i = 0; i < h; i++) {
        assert(mpz_cmp(gh[b + i], gh[b + i + h]) == 0);
        mpz_mul_ui(scaled, gh[b + i], (unsigned long)P_lcm);
        mpz_add(tot_min[i], tot_min[i], scaled);
    }
    for (int n = 0; n <= hlim; n++) mpz_clear(gh[n]);
    free(gh);

    /* Contribution from each active m: g_m = B * rho_m / ((1 - q^m)(1 - q^h)) */
    mpz_t delta, delta2, term_min, term_val;
    mpz_init(delta); mpz_init(delta2); mpz_init(term_min); mpz_init(term_val);
    for (int m = 1; m <= R.max_s; m++) {
        if (R.rho[m].deg < 0) continue;
        int pm = m / gcd_int(h, m);
        int scale = P_lcm / pm;
        int lim = b + (2 * pm + 1) * h;
        mpz_t *gm = malloc((size_t)(lim + 1) * sizeof(mpz_t));
        for (int n = 0; n <= lim; n++) mpz_init_set_ui(gm[n], 0);
        for (int a = 0; a <= B.deg; a++) {
            if (mpz_sgn(B.c[a]) == 0) continue;
            for (int c = 0; c <= R.rho[m].deg; c++) {
                if (mpz_sgn(R.rho[m].c[c]) == 0) continue;
                mpz_addmul(gm[a + c], B.c[a], R.rho[m].c[c]);
            }
        }
        for (int n = m; n <= lim; n++) mpz_add(gm[n], gm[n], gm[n - m]);
        for (int n = h; n <= lim; n++) mpz_add(gm[n], gm[n], gm[n - h]);

        for (int i = 0; i < h; i++) {
            /* Slope increment over pm steps */
            mpz_sub(delta, gm[b + i + pm * h], gm[b + i]);
            /* Sanity check exact constancy at j = 1 */
            mpz_sub(delta2, gm[b + i + (pm + 1) * h], gm[b + i + h]);
            if (mpz_cmp(delta, delta2) != 0) {
                fprintf(stderr, "FAIL: IMG02 k=%d m=%d residue=%d slope not constant!\n", k, m, i);
                exit(1);
            }
            /* Scaled slope = delta * scale */
            mpz_mul_ui(scaled, delta, (unsigned long)scale);
            mpz_add(tot_slope[i], tot_slope[i], scaled);

            /* Periodic component (scaled by P_lcm) at j = 0 .. pm - 1:
             * P_lcm * g_m(b + i + j*h) - j * (delta * scale)
             */
            for (int j = 0; j < pm; j++) {
                mpz_mul_ui(term_val, gm[b + i + j * h], (unsigned long)P_lcm);
                mpz_submul_ui(term_val, scaled, (unsigned long)j);
                if (j == 0 || mpz_cmp(term_val, term_min) < 0) {
                    mpz_set(term_min, term_val);
                }
            }
            mpz_add(tot_min[i], tot_min[i], term_min);
        }
        for (int n = 0; n <= lim; n++) mpz_clear(gm[n]);
        free(gm);
    }
    mpz_clear(delta); mpz_clear(delta2); mpz_clear(term_min); mpz_clear(term_val); mpz_clear(scaled);

    /* Verify for every residue i mod h: total slope >= 0 (actually == 0!) and total min >= 0! */
    mpz_t global_min;
    mpz_init(global_min);
    mpz_set(global_min, tot_min[0]);
    for (int i = 0; i < h; i++) {
        if (mpz_sgn(tot_slope[i]) != 0) {
            fprintf(stderr, "FAIL: IMG02 k=%d residue %d has nonzero total slope!\n", k, i);
            exit(1);
        }
        if (mpz_sgn(tot_min[i]) < 0) {
            fprintf(stderr, "FAIL: IMG02 k=%d residue %d has negative periodic minimum!\n", k, i);
            exit(1);
        }
        if (mpz_cmp(tot_min[i], global_min) < 0) mpz_set(global_min, tot_min[i]);
    }
    for (int i = 0; i < h; i++) { mpz_clear(tot_slope[i]); mpz_clear(tot_min[i]); }
    free(tot_slope); free(tot_min);

    /* Now verify F = T * V >= 0 on [0 .. b - 1], AND backward h-differences of orders 1 .. r_cnt - 2
     * are >= 0 on [b - h .. b - 1]!
     */
    mpz_t *F = malloc((size_t)(b + 1) * sizeof(mpz_t));
    for (int n = 0; n <= b; n++) mpz_init(F[n]);
    rat_expand(&R, F, b);
    for (int idx = 0; idx < r_cnt; idx++) {
        int s = S[idx];
        for (int n = s; n <= b; n++) mpz_add(F[n], F[n], F[n - s]);
    }
    for (int n = 0; n < b; n++) {
        if (mpz_sgn(F[n]) < 0) {
            fprintf(stderr, "FAIL: IMG02 k=%d F[%d] < 0!\n", k, n);
            exit(1);
        }
    }
    for (int ord = 1; ord <= r_cnt - 2; ord++) {
        for (int n = b; n >= h; n--) mpz_sub(F[n], F[n], F[n - h]);
        for (int n = b - h; n < b; n++) {
            if (mpz_sgn(F[n]) < 0) {
                fprintf(stderr, "FAIL: IMG02 k=%d order-%d backward h-diff < 0 at n=%d!\n", k, ord, n);
                exit(1);
            }
        }
    }
    gmp_printf("  [IMG02 TAIL CERT k=%2d] C=%3d, h=%d, b=%d, P_lcm=%d | slopes=0, min_scaled_diff=%Zd >= 0, prefix & orders 1..3 >= 0\n",
               k, C_const, h, b, P_lcm, global_min);

    mpz_clear(global_min);
    for (int n = 0; n <= b; n++) mpz_clear(F[n]);
    free(F);
    zpoly_clear(&B);
    rat_clear(&R);
}

/* Check 5b: Exact rational Laurent expansion of R_k - R_{k+1} around u = 1 - q for 3 <= k <= 30 */
static void verify_img02_laurent(void) {
    /* For a term P(q)/(1 - q^m), write q = 1 - u.
     * P(1 - u) = p0 + p1*u + p2*u^2 + p3*u^3 + O(u^4), where
     *   p0 = sum c_n
     *   p1 = -sum n c_n
     *   p2 = sum C(n, 2) c_n
     *   p3 = -sum C(n, 3) c_n
     * And 1/(1 - (1-u)^m) = 1 / (m*u * (1 - (m-1)/2 u + (m-1)(m-2)/6 u^2 - (m-1)(m-2)(m-3)/24 u^3 + ...))
     * Let a1 = -(m-1)/2, a2 = (m-1)(m-2)/6, a3 = -(m-1)(m-2)(m-3)/24.
     * 1/(1 + a1 u + a2 u^2 + a3 u^3) = 1 + b1 u + b2 u^2 + b3 u^3 + ...
     *   b1 = -a1 = (m-1)/2
     *   b2 = a1^2 - a2 = (m^2 - 1) / 12
     *   b3 = -a1^3 + 2 a1 a2 - a3 = (m^2 - 1) / 24
     * Check m=1: b1=0, b2=0, b3=0.
     * Check m=2: 1/(1-(1-u)^2) = 1/(2u - u^2) = (1/(2u)) * 1/(1 - u/2) = (1/(2u))*(1 + u/2 + u^2/4 + u^3/8)
     *   formula: b1=1/2, b2=3/12=1/4, b3=3/24=1/8! EXACT!
     * Check m=3: 1/(3u - 3u^2 + u^3) = (1/(3u))*(1 + u + (1 - 1/3)u^2 + (1 - 2/3)u^3) = (1/(3u))*(1 + u + 2/3 u^2 + 1/3 u^3)
     *   formula: b1=1, b2=8/12=2/3, b3=8/24=1/3! EXACT!
     */
    mpq_t Da, De, Df, Dq, exp_Da, exp_De, exp_Df, tmp, p0, p1, p2, p3, b1, b2, b3, inv_m;
    mpq_inits(Da, De, Df, Dq, exp_Da, exp_De, exp_Df, tmp, p0, p1, p2, p3, b1, b2, b3, inv_m, NULL);

    for (int k = 3; k <= 30; k++) {
        rat_series_t R;
        rat_init(&R, 2 * (k + 2));
        rat_add_thm31(&R, k, +1);
        rat_add_thm31(&R, k + 1, -1);

        mpq_set_ui(Da, 0, 1);
        mpq_set_ui(De, 0, 1);
        mpq_set_ui(Df, 0, 1);
        mpq_set_ui(Dq, 0, 1);

        /* Polynomial part H(1-u) contributes to De, Df, Dq */
        for (int n = 0; n <= R.H.deg; n++) {
            if (mpz_sgn(R.H.c[n]) == 0) continue;
            mpq_set_z(tmp, R.H.c[n]);
            mpq_add(De, De, tmp);
            mpq_set_si(p1, -n, 1); mpq_mul(p1, p1, tmp); mpq_add(Df, Df, p1);
            mpq_set_si(p2, (long)n * (n - 1) / 2, 1); mpq_mul(p2, p2, tmp); mpq_add(Dq, Dq, p2);
        }

        /* Rational parts rho[m](1-u) / (1 - (1-u)^m) */
        for (int m = 1; m <= R.max_s; m++) {
            if (R.rho[m].deg < 0) continue;
            mpq_set_ui(p0, 0, 1); mpq_set_ui(p1, 0, 1); mpq_set_ui(p2, 0, 1); mpq_set_ui(p3, 0, 1);
            for (int n = 0; n <= R.rho[m].deg; n++) {
                if (mpz_sgn(R.rho[m].c[n]) == 0) continue;
                mpq_set_z(tmp, R.rho[m].c[n]);
                mpq_add(p0, p0, tmp);
                mpq_t c; mpq_init(c);
                mpq_set_si(c, -n, 1); mpq_mul(c, c, tmp); mpq_add(p1, p1, c);
                mpq_set_si(c, (long)n * (n - 1) / 2, 1); mpq_mul(c, c, tmp); mpq_add(p2, p2, c);
                mpq_set_si(c, -(long)n * (n - 1) * (n - 2) / 6, 1); mpq_mul(c, c, tmp); mpq_add(p3, p3, c);
                mpq_clear(c);
            }
            mpq_set_si(inv_m, 1, m);
            mpq_set_si(b1, m - 1, 2); mpq_canonicalize(b1);
            mpq_set_si(b2, (long)m * m - 1, 12); mpq_canonicalize(b2);
            mpq_set_si(b3, (long)m * m - 1, 24); mpq_canonicalize(b3);

            /* u^{-1}: p0 / m */
            mpq_mul(tmp, p0, inv_m); mpq_add(Da, Da, tmp);
            /* u^0: (p1 + p0*b1) / m */
            mpq_mul(tmp, p0, b1); mpq_add(tmp, tmp, p1); mpq_mul(tmp, tmp, inv_m); mpq_add(De, De, tmp);
            /* u^1: (p2 + p1*b1 + p0*b2) / m */
            mpq_t t1, t2; mpq_inits(t1, t2, NULL);
            mpq_mul(t1, p1, b1); mpq_mul(t2, p0, b2);
            mpq_add(tmp, p2, t1); mpq_add(tmp, tmp, t2); mpq_mul(tmp, tmp, inv_m); mpq_add(Df, Df, tmp);
            /* u^2: (p3 + p2*b1 + p1*b2 + p0*b3) / m */
            mpq_mul(t1, p2, b1); mpq_mul(t2, p1, b2);
            mpq_add(tmp, p3, t1); mpq_add(tmp, tmp, t2);
            mpq_mul(t1, p0, b3); mpq_add(tmp, tmp, t1);
            mpq_mul(tmp, tmp, inv_m); mpq_add(Dq, Dq, tmp);
            mpq_clears(t1, t2, NULL);
        }

        /* Expected formulas:
         * D_a = (-1)^k / (2 k (k+1))
         * D_e = 1/2 - D_a / 2
         * D_f = -k/4 - (3 + (-1)^k)/24 - D_a / 12
         */
        int sgn = (k % 2 == 0) ? 1 : -1;
        mpq_set_si(exp_Da, sgn, 2L * k * (k + 1)); mpq_canonicalize(exp_Da);
        mpq_set_si(exp_De, 1, 2);
        mpq_set_si(tmp, 1, 2); mpq_mul(tmp, tmp, exp_Da); mpq_sub(exp_De, exp_De, tmp);
        mpq_set_si(exp_Df, -k, 4); mpq_canonicalize(exp_Df);
        mpq_set_si(tmp, 3 + sgn, 24); mpq_canonicalize(tmp); mpq_sub(exp_Df, exp_Df, tmp);
        mpq_set_si(tmp, 1, 12); mpq_mul(tmp, tmp, exp_Da); mpq_sub(exp_Df, exp_Df, tmp);

        if (!mpq_equal(Da, exp_Da) || !mpq_equal(De, exp_De) || !mpq_equal(Df, exp_Df)) {
            fprintf(stderr, "FAIL: IMG02 Laurent mismatch at k=%d\n", k);
            exit(1);
        }
        rat_clear(&R);
    }
    printf("[PASS] IMG02 Laurent coefficients D_a, D_e, D_f verified in exact rational arithmetic for all 3 <= k <= 30.\n");
    mpq_clears(Da, De, Df, Dq, exp_Da, exp_De, exp_Df, tmp, p0, p1, p2, p3, b1, b2, b3, inv_m, NULL);
}

int main(int argc, char **argv) {
    int run_side_15_17 = 0;
    const char *method_b_bin =
        "method_b_table.bin";
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--side-15-17") == 0 || strcmp(argv[i], "-s") == 0) run_side_15_17 = 1;
        else if ((strcmp(argv[i], "--method-b-bin") == 0 || strcmp(argv[i], "-b") == 0) && i + 1 < argc) method_b_bin = argv[++i];
    }

    /* Load Method B binary table for 3-way cross-triangulation */
    static uint64_t b_method_b[METHOD_B_K + 1][METHOD_B_N + 1];
    FILE *fb = fopen(method_b_bin, "rb");
    if (!fb) die("Cannot open method_b_table.bin (run verify_marked_positive first)");
    if (fread(b_method_b, sizeof(b_method_b), 1, fb) != 1) die("Failed reading method_b_table.bin");
    fclose(fb);

    /* Cross-check pentagonal (-q; q)_inf against direct odd-part Euler product up to n = 2000 */
    pent_table_t pt;
    pent_init(&pt, 82000);
    {
        const int chkN = 2000;
        mpz_t *one = malloc((size_t)(chkN + 1) * sizeof(mpz_t));
        mpz_t *q_pent = malloc((size_t)(chkN + 1) * sizeof(mpz_t));
        mpz_t *q_euler = malloc((size_t)(chkN + 1) * sizeof(mpz_t));
        for (int n = 0; n <= chkN; n++) {
            mpz_init_set_ui(one[n], (n == 0) ? 1 : 0);
            mpz_init(q_pent[n]);
            mpz_init_set_ui(q_euler[n], (n == 0) ? 1 : 0);
        }
        mul_by_odd_part_gf(q_pent, one, chkN, &pt);
        for (int m = 1; m <= chkN; m += 2) {
            for (int n = m; n <= chkN; n++) mpz_add(q_euler[n], q_euler[n], q_euler[n - m]);
        }
        for (int n = 0; n <= chkN; n++) {
            if (mpz_cmp(q_pent[n], q_euler[n]) != 0) die("Pentagonal vs odd-part Euler mismatch");
        }
        for (int n = 0; n <= chkN; n++) {
            mpz_clear(one[n]); mpz_clear(q_pent[n]); mpz_clear(q_euler[n]);
        }
        free(one); free(q_pent); free(q_euler);
        printf("[PASS] Pentagonal (-q; q)_inf matches direct odd-part Euler product for all 0 <= n <= %d.\n", chkN);
    }

    /* 1. Full rectangle 1 <= k <= 81, 0 <= n <= 10000 via Qu-Zang Theorem 3.1 */
    const int expected_cmax[27] = {
        0, 5, 7, 9, 13, 15, 19, 21, 25, 29, 33, 39, 43, 47, 53, 57, 63, 69, 75, 81, 87, 93, 99, 107, 113, 121, 129
    };

    mpz_t *r_cur = malloc((size_t)(MAX_RECT_N + 1) * sizeof(mpz_t));
    mpz_t *b_prev = malloc((size_t)(MAX_RECT_N + 1) * sizeof(mpz_t));
    mpz_t *b_cur = malloc((size_t)(MAX_RECT_N + 1) * sizeof(mpz_t));
    for (int n = 0; n <= MAX_RECT_N; n++) {
        mpz_init(r_cur[n]);
        mpz_init(b_prev[n]);
        mpz_init(b_cur[n]);
    }

    int qz_permitted_viol = 0;
    int qz_total_viol = 0;
    int cross_checked = 0;

    for (int k = 1; k <= MAX_RECT_K; k++) {
        rat_series_t R;
        rat_init(&R, 2 * (k + 1));
        rat_add_thm31(&R, k, +1);
        rat_expand(&R, r_cur, MAX_RECT_N);
        mul_by_odd_part_gf(b_cur, r_cur, MAX_RECT_N, &pt);
        rat_clear(&R);

        /* Cross-triangulate against Method B on 0 <= n <= 365 */
        for (int n = 0; n <= METHOD_B_N; n++) {
            if (mpz_cmp_ui(b_cur[n], (unsigned long)b_method_b[k][n]) != 0) {
                fprintf(stderr, "FAIL: Method C (Thm 3.1) vs Method B mismatch at k=%d, n=%d\n", k, n);
                exit(1);
            }
            cross_checked++;
        }

        /* Compare previous k-1 against current k (so pair is (k_lo, k_lo + 1) with k_lo = k - 1) */
        if (k >= 2) {
            int klo = k - 1;
            /* Claim (ii) line law for 3 <= klo <= 80 */
            if (klo >= 3) {
                if (mpz_cmp_ui(b_prev[klo + 3], 5) != 0 ||
                    mpz_cmp_ui(b_cur[klo + 3], (unsigned long)((klo + 3) / 2)) != 0) {
                    fprintf(stderr, "FAIL: Claim (ii) Method C mismatch at k=%d\n", klo);
                    exit(1);
                }
            }
            /* Even klo in 8..60: verify exact failure set on 0 <= n <= 10000 */
            if (klo >= 8 && klo <= 60 && (klo % 2 == 0)) {
                int idx = (klo - 8) / 2;
                int cmax = expected_cmax[idx];
                for (int n = 0; n <= MAX_RECT_N; n++) {
                    int is_neg = (mpz_cmp(b_prev[n], b_cur[n]) < 0);
                    int want_neg = 0;
                    if (n == klo + 1) want_neg = 1;
                    else if (cmax >= 3 && n >= klo + 3 && n <= klo + cmax && ((n - klo) % 2 == 1)) want_neg = 1;
                    if (is_neg != want_neg) {
                        fprintf(stderr, "FAIL: Rect failure mismatch at k=%d, n=%d (is_neg=%d, want_neg=%d)\n",
                                klo, n, is_neg, want_neg);
                        exit(1);
                    }
                    if (klo <= 20 && is_neg) {
                        qz_total_viol++;
                        if (n != klo + 1) qz_permitted_viol++;
                    }
                }
            }
        }

        mpz_t *tmp = b_prev;
        b_prev = b_cur;
        b_cur = tmp;
    }

    assert(cross_checked == MAX_RECT_K * (METHOD_B_N + 1));
    assert(qz_permitted_viol == 31 && qz_total_viol == 38);
    printf("[PASS] Method C (Qu-Zang Thm 3.1) matches Method B on all %d entries (1 <= k <= 81, 0 <= n <= 365).\n",
           cross_checked);
    printf("[PASS] Full rectangle 1 <= k <= 81, 0 <= n <= 10000: Claim (ii) holds for 3 <= k <= 80; Qu-Zang range has exactly %d permitted (%d total) violations; all 27 even k = 8..60 match c_max table.\n",
           qz_permitted_viol, qz_total_viol);

    for (int n = 0; n <= MAX_RECT_N; n++) {
        mpz_clear(r_cur[n]); mpz_clear(b_prev[n]); mpz_clear(b_cur[n]);
    }
    free(r_cur); free(b_prev); free(b_cur);

    /* 2. k = 8 single-period certificate */
    verify_k8_single_period();

    /* 3. Tight k = 18 audit + All 27 even k = 8..60 all-n period-absorption certificates */
    audit_k18_tight();
    printf("[INFO] Running all-n period-absorption certificates for all 27 even k = 8..60...\n");
    for (int idx = 0; idx < 27; idx++) {
        int k = 8 + 2 * idx;
        verify_alln_even_k(k, expected_cmax[idx]);
    }
    printf("[PASS] All 27 even k = 8..60 certified for ALL n >= 0 with exact c_max match.\n");

    /* 4. IMG02: odd k = 3..13 through n = 30000 + Dong-Ji log-concavity + ratio sum + tail certs + Laurent */
    verify_img02_laurent();
    {
        const int N30 = 30000;
        const int odd_ks[6] = {3, 5, 7, 9, 11, 13};
        const int exp_nstar[6] = {82, 587, 2202, 5908, 13009, 25122};

        /* Compute q(n) = [x^n] (-x; x)_inf through N = 30000 (or 82000 if side check) */
        int max_q_n = run_side_15_17 ? 82000 : N30;
        mpz_t *one = malloc((size_t)(max_q_n + 1) * sizeof(mpz_t));
        mpz_t *q_arr = malloc((size_t)(max_q_n + 1) * sizeof(mpz_t));
        for (int n = 0; n <= max_q_n; n++) {
            mpz_init_set_ui(one[n], (n == 0) ? 1 : 0);
            mpz_init(q_arr[n]);
        }
        mul_by_odd_part_gf(q_arr, one, max_q_n, &pt);
        for (int n = 0; n <= max_q_n; n++) mpz_clear(one[n]);
        free(one);

        /* Verify Dong-Ji log-concavity q(s)^2 >= q(s-1)q(s+1) for 33 <= s <= max_q_n - 1, and s = 32 fails! */
        mpz_t lhs, rhs;
        mpz_init(lhs); mpz_init(rhs);
        mpz_mul(lhs, q_arr[32], q_arr[32]);
        mpz_mul(rhs, q_arr[31], q_arr[33]);
        if (mpz_cmp(lhs, rhs) >= 0) die("Expected q(32) to fail log-concavity");
        for (int s = 33; s < max_q_n; s++) {
            mpz_mul(lhs, q_arr[s], q_arr[s]);
            mpz_mul(rhs, q_arr[s - 1], q_arr[s + 1]);
            if (mpz_cmp(lhs, rhs) < 0) {
                fprintf(stderr, "FAIL: log-concavity failed at s=%d\n", s);
                exit(1);
            }
        }
        mpz_clear(lhs); mpz_clear(rhs);
        printf("[PASS] Dong-Ji log-concavity q(s)^2 >= q(s-1)q(s+1) verified directly for 33 <= s <= %d (sharp: s=32 fails).\n",
               max_q_n - 1);

        /* Check floor(sum_{j=0}^{4000} q(N-j) / q(N)) at N = 30000 (and 50000, 82000 if side check) */
        mpz_t sum_q, quot;
        mpz_init(sum_q); mpz_init(quot);
        mpz_set_ui(sum_q, 0);
        for (int j = 0; j <= 4000; j++) mpz_add(sum_q, sum_q, q_arr[30000 - j]);
        mpz_fdiv_q(quot, sum_q, q_arr[30000]);
        if (mpz_cmp_ui(quot, 191) != 0) die("Expected floor ratio 191 at N=30000");
        printf("[PASS] Truncated ratio floor(sum_{j=0}^{4000} q(30000-j)/q(30000)) = %lu > 190.\n", mpz_get_ui(quot));

        /* Exhaustive scan of D(k, n) for odd k = 3..13 through n = 30000 */
        mpz_t *r_diff = malloc((size_t)(N30 + 1) * sizeof(mpz_t));
        mpz_t *d_arr = malloc((size_t)(N30 + 1) * sizeof(mpz_t));
        for (int n = 0; n <= N30; n++) { mpz_init(r_diff[n]); mpz_init(d_arr[n]); }

        for (int idx = 0; idx < 6; idx++) {
            int k = odd_ks[idx];
            rat_series_t R;
            rat_init(&R, 2 * (k + 2));
            rat_add_thm31(&R, k, +1);
            rat_add_thm31(&R, k + 1, -1);
            rat_expand(&R, r_diff, N30);
            mul_by_odd_part_gf(d_arr, r_diff, N30, &pt);
            rat_clear(&R);

            int last_nonneg = -1;
            for (int n = 0; n <= N30; n++) {
                if (mpz_sgn(d_arr[n]) >= 0) last_nonneg = n;
            }
            int nstar = last_nonneg + 1;
            if (nstar != exp_nstar[idx]) {
                fprintf(stderr, "FAIL: IMG02 odd k=%d N*(k)=%d != expected %d\n", k, nstar, exp_nstar[idx]);
                exit(1);
            }
            printf("  [IMG02 SCAN k=%2d] exhaustive 0..%d: last D>=0 at %d => N*(%d) = %d (low negatives:",
                   k, N30, last_nonneg, k, nstar);
            int low_cnt = 0;
            for (int n = 0; n < nstar; n++) {
                if (mpz_sgn(d_arr[n]) < 0) {
                    printf(" %d", n);
                    low_cnt++;
                }
            }
            printf("; count=%d)\n", low_cnt);
            /* Certify tail for ALL n >= 30000 with C = 190 */
            verify_img02_tail_cert(k, 190);
        }
        for (int n = 0; n <= N30; n++) { mpz_clear(r_diff[n]); mpz_clear(d_arr[n]); }
        free(r_diff); free(d_arr);
        printf("[PASS] IMG02 D1 scope (odd k = 3, 5, 7, 9, 11, 13): all 6 exact thresholds N*(k) and all-n tail certificates verified.\n");

        /* Optional labelled side check for k = 15, 17 */
        if (run_side_15_17) {
            printf("[SIDE CHECK — OUTSIDE D1 CORE] Checking odd k = 15 (n <= 50000) and k = 17 (n <= 82000)...\n");
            const int sk[2] = {15, 17};
            const int sN[2] = {50000, 82000};
            const int sExp[2] = {44182, 72440};
            const int sC[2] = {246, 315};
            for (int idx = 0; idx < 2; idx++) {
                int k = sk[idx], NN = sN[idx];
                mpz_set_ui(sum_q, 0);
                for (int j = 0; j <= 4000; j++) mpz_add(sum_q, sum_q, q_arr[NN - j]);
                mpz_fdiv_q(quot, sum_q, q_arr[NN]);
                assert(mpz_cmp_ui(quot, (unsigned long)(sC[idx] + 1)) == 0);

                mpz_t *rd = malloc((size_t)(NN + 1) * sizeof(mpz_t));
                mpz_t *da = malloc((size_t)(NN + 1) * sizeof(mpz_t));
                for (int n = 0; n <= NN; n++) { mpz_init(rd[n]); mpz_init(da[n]); }
                rat_series_t R;
                rat_init(&R, 2 * (k + 2));
                rat_add_thm31(&R, k, +1);
                rat_add_thm31(&R, k + 1, -1);
                rat_expand(&R, rd, NN);
                mul_by_odd_part_gf(da, rd, NN, &pt);
                rat_clear(&R);

                int last_nonneg = -1;
                for (int n = 0; n <= NN; n++) if (mpz_sgn(da[n]) >= 0) last_nonneg = n;
                int nstar = last_nonneg + 1;
                if (nstar != sExp[idx]) {
                    fprintf(stderr, "FAIL: IMG02 side check k=%d N*=%d != %d\n", k, nstar, sExp[idx]);
                    exit(1);
                }
                printf("  [SIDE CHECK k=%2d] exhaustive 0..%d: N*(%d) = %d, floor_ratio=%lu > %d\n",
                       k, NN, k, nstar, mpz_get_ui(quot), sC[idx]);
                verify_img02_tail_cert(k, sC[idx]);
                for (int n = 0; n <= NN; n++) { mpz_clear(rd[n]); mpz_clear(da[n]); }
                free(rd); free(da);
            }
            printf("[PASS] Labelled side check (k = 15, 17) verified.\n");
        }

        mpz_clear(sum_q); mpz_clear(quot);
        for (int n = 0; n <= max_q_n; n++) mpz_clear(q_arr[n]);
        free(q_arr);
    }

    pent_clear(&pt);
    return 0;
}
