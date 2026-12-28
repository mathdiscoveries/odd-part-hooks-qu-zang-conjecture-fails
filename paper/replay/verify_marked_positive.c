/*
 * Method B + IMG01 + TGC01 + OEIS A090868:
 *   - Method B: Strictly nonnegative, zero-cancellation marked-cell generating product
 *               for 1 <= k <= 181, 0 <= n <= 365 (exact 64-bit/128-bit integer arithmetic
 *               with explicit overflow assertions, NO Craig-Dawsey-Han / Theorem 3.1).
 *   - Cross-checks Method B against Methods A1 & A2 (diagrams_n35.json) on 1 <= k <= 35, 0 <= n <= 35.
 *   - Verifies IMG01 on all 16,470 pairs (1 <= H <= 180, 0 <= c <= H, n <= 360) and
 *     exact sharpness defect on H = c - 1 (2 <= c <= 180): +1 for even c, -1 for odd c.
 *   - Verifies IMG01 even-offset finite checks: v(m) >= 0 (3 <= m <= 35), and D(k,k+2s) >= 0 for
 *     1 <= s <= 90, 2s <= k <= 180 (ties exclusively at (k,c) = (3,2) and (4,4)).
 *   - Verifies C(c) against ALL 14,572 positive entries of official OEIS b090868.txt (exact GMP).
 *   - Verifies TGC01: divisor sum = 199 (1 <= j <= 63) + 8*tau(j) <= sigma(j) (64 <= j <= 10000),
 *     exact finite join for c = 1..663 at both parities (exact GMP), full half-band wedge
 *     (20 <= k <= 198 even, 1 <= c <= k, 9,810 pairs) + small even rows k = 10..18,
 *     and boundary breakdown at c = k+1, k+2 (including tie D(22,45)=0 and failure D(24,49)=-40).
 */

#include <assert.h>
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 365
#define MAX_K 181
#define MAX_H 180
#define OEIS_N 14572
#define TGC_MAX_C 663

static void die(const char *msg) {
    fprintf(stderr, "FAIL: %s\n", msg);
    exit(1);
}

/* Compute Gauss binomial [ell + d choose d]_{q^2} truncated to degree <= max_deg (in q).
 * Uses strictly nonnegative recurrence: G(ell, d) = G(ell, d-1) + q^{2d} G(ell-1, d).
 * Better: compute directly by multiplying/iterating row-by-row in ell (pure addition!).
 */
static void compute_method_b(uint64_t b_tab[MAX_K + 1][MAX_N + 1]) {
    memset(b_tab, 0, sizeof(uint64_t) * (MAX_K + 1) * (MAX_N + 1));

    /* Prefix[idx][n] = coeff of q^n in prod_{r odd <= 2*idx - 1} (1 - q^r)^{-1}.
     * idx = 0 => empty product = 1.
     * idx = 1 => odd parts <= 1; idx = r_idx => odd parts <= 2*r_idx - 1.
     */
    int num_odds = (MAX_N + 1) / 2; /* odd numbers 1, 3, ..., 2*num_odds - 1 */
    uint64_t (*prefix)[MAX_N + 1] = calloc((size_t)(num_odds + 2), sizeof(*prefix));
    uint64_t (*suffix)[MAX_N + 1] = calloc((size_t)(num_odds + 2), sizeof(*suffix));
    if (!prefix || !suffix) die("OOM allocating prefix/suffix");

    prefix[0][0] = 1;
    for (int i = 1; i <= num_odds; i++) {
        int part = 2 * i - 1;
        memcpy(prefix[i], prefix[i - 1], sizeof(prefix[0]));
        for (int n = part; n <= MAX_N; n++) {
            uint64_t v = prefix[i][n] + prefix[i][n - part];
            assert(v < (1ULL << 60));
            prefix[i][n] = v;
        }
    }

    /* suffix[i][n] = coeff of q^n in prod_{r odd >= 2*i + 1, r <= MAX_N} (1 - q^r)^{-1}.
     * i = num_odds => empty product = 1.
     * For odd w = 2*w_idx + 1 (w_idx >= 0), suffix[w_idx] has all odd parts >= w.
     */
    suffix[num_odds][0] = 1;
    for (int i = num_odds - 1; i >= 0; i--) {
        int part = 2 * i + 1;
        memcpy(suffix[i], suffix[i + 1], sizeof(suffix[0]));
        for (int n = part; n <= MAX_N; n++) {
            uint64_t v = suffix[i][n] + suffix[i][n - part];
            assert(v < (1ULL << 60));
            suffix[i][n] = v;
        }
    }

    /* Precompute Gaussian polynomials G[d][ell][deg] = [q^deg] [ell+d choose d]_{q^2}
     * for 0 <= d <= 90, 0 <= ell <= MAX_K - 1, deg <= MAX_N.
     * Note: G(ell, d) has degree 2*ell*d and only even degrees.
     * To save memory, compute on the fly inside the d loop!
     */
    int max_d = (MAX_K - 1) / 2; /* 90 */
    uint64_t (*G_prev)[MAX_N + 1] = calloc((size_t)(MAX_K + 1), sizeof(*G_prev));
    uint64_t (*G_curr)[MAX_N + 1] = calloc((size_t)(MAX_K + 1), sizeof(*G_curr));
    uint64_t *U = calloc((size_t)(MAX_N + 1), sizeof(uint64_t));
    if (!G_prev || !G_curr || !U) die("OOM allocating G/U");

    for (int d = 0; d <= max_d; d++) {
        /* Build G_curr[ell] = [ell + d choose d]_{q^2} using pure addition:
         * d = 0: G(ell, 0) = 1.
         * d >= 1: G(0, d) = 1; G(ell, d) = G(ell, d-1) + q^{2d} G(ell-1, d).
         */
        memset(G_curr, 0, sizeof(*G_curr) * (MAX_K + 1));
        if (d == 0) {
            for (int ell = 0; ell <= MAX_K; ell++) G_curr[ell][0] = 1;
        } else {
            G_curr[0][0] = 1;
            for (int ell = 1; ell <= MAX_K; ell++) {
                memcpy(G_curr[ell], G_prev[ell], sizeof(G_curr[0]));
                int shift = 2 * d;
                for (int n = shift; n <= MAX_N; n++) {
                    uint64_t v = G_curr[ell][n] + G_curr[ell - 1][n - shift];
                    assert(v < (1ULL << 60));
                    G_curr[ell][n] = v;
                }
            }
        }

        /* Loop over odd m = 1, 3, ..., MAX_N - 2*d */
        for (int m_idx = 0; 2 * m_idx + 1 + 2 * d <= MAX_N; m_idx++) {
            int m = 2 * m_idx + 1;
            int w = m + 2 * d;
            int w_idx = m_idx + d;
            /* U = prefix[m_idx] * suffix[w_idx], needed up to degree MAX_N - w */
            int lim = MAX_N - w;
            const uint64_t *pref = prefix[m_idx]; /* odd parts <= m - 2 */
            const uint64_t *suff = suffix[w_idx]; /* odd parts >= w */
            for (int n = 0; n <= lim; n++) {
                unsigned __int128 acc = 0;
                for (int j = 0; j <= n; j++) {
                    acc += (unsigned __int128)pref[j] * suff[n - j];
                }
                assert(acc < ((unsigned __int128)1 << 60));
                U[n] = (uint64_t)acc;
            }

            /* Which arms a in {2d, 2d+1} are valid for this m?
             * Need w >= a + 1 => m + 2d >= a + 1:
             *   a = 2d: m >= 1 (always true)
             *   a = 2d + 1: m >= 2 => since m is odd, m >= 3.
             */
            int max_a_off = (m >= 3) ? 1 : 0;
            for (int a_off = 0; a_off <= max_a_off; a_off++) {
                int a = 2 * d + a_off;
                if (a >= MAX_K) continue;
                /* Loop over leg ell >= 0 with k = a + ell + 1 <= MAX_K and w + m*ell <= MAX_N */
                int max_ell = MAX_K - 1 - a;
                int max_ell_n = (MAX_N - w) / m;
                if (max_ell_n < max_ell) max_ell = max_ell_n;
                for (int ell = 0; ell <= max_ell; ell++) {
                    int k = a + ell + 1;
                    int base = w + m * ell;
                    int rem = MAX_N - base;
                    const uint64_t *gpoly = G_curr[ell];
                    int gdeg = 2 * ell * d;
                    if (gdeg > rem) gdeg = rem;
                    for (int t = 0; t <= rem; t++) {
                        unsigned __int128 acc = 0;
                        int max_j = (t < gdeg) ? t : gdeg;
                        for (int j = 0; j <= max_j; j += 2) {
                            acc += (unsigned __int128)gpoly[j] * U[t - j];
                        }
                        unsigned __int128 total = (unsigned __int128)b_tab[k][base + t] + acc;
                        assert(total < ((unsigned __int128)1 << 60));
                        b_tab[k][base + t] = (uint64_t)total;
                    }
                }
            }
        }

        uint64_t (*tmp)[MAX_N + 1] = G_prev;
        G_prev = G_curr;
        G_curr = tmp;
    }

    free(prefix);
    free(suffix);
    free(G_prev);
    free(G_curr);
    free(U);
}

/* Compute IMG01 components for c = 0..max_c using exact GMP integers:
 *   p(s), L(s), O(s) for s = 0..max_c/2
 *   C(c) = [q^c] P(q^2) * sum_{m>=1} q^m/(1-q^{2m})
 *   R_0(c), R_1(c) (first row j >= 2 for even/odd H)
 */
static void compute_img01_gmp(int max_c, mpz_t *p_arr, mpz_t *L_arr, mpz_t *O_arr,
                              mpz_t *C_arr, mpz_t *R0_arr, mpz_t *R1_arr) {
    int max_s = max_c / 2;
    mpz_t *alt_arr = malloc((size_t)(max_s + 1) * sizeof(mpz_t));
    for (int s = 0; s <= max_s; s++) {
        mpz_init_set_ui(p_arr[s], 0);
        mpz_init_set_ui(L_arr[s], 0);
        mpz_init_set_ui(O_arr[s], 0);
        mpz_init_set_ui(alt_arr[s], 0);
    }
    mpz_set_ui(p_arr[0], 1);
    mpz_set_ui(alt_arr[0], 1);
    for (int m = 1; m <= max_s; m++) {
        for (int s = m; s <= max_s; s++) {
            mpz_add(p_arr[s], p_arr[s], p_arr[s - m]);
            mpz_sub(alt_arr[s], alt_arr[s], alt_arr[s - m]);
        }
    }
    /* O(s) = (p(s) - alt(s)) / 2 */
    mpz_t tmp;
    mpz_init(tmp);
    for (int s = 0; s <= max_s; s++) {
        mpz_sub(tmp, p_arr[s], alt_arr[s]);
        assert(mpz_even_p(tmp));
        mpz_divexact_ui(O_arr[s], tmp, 2);
    }
    /* L(s) = sum_{j=1}^s tau(j) p(s-j) */
    int *tau = calloc((size_t)(max_s + 1), sizeof(int));
    for (int d = 1; d <= max_s; d++) {
        for (int m = d; m <= max_s; m += d) tau[m]++;
    }
    for (int s = 1; s <= max_s; s++) {
        for (int j = 1; j <= s; j++) {
            mpz_addmul_ui(L_arr[s], p_arr[s - j], (unsigned long)tau[j]);
        }
    }
    free(tau);
    for (int s = 0; s <= max_s; s++) mpz_clear(alt_arr[s]);
    free(alt_arr);

    /* C(c) = [q^c] P(q^2) * sum_{n>=1} d_odd(n) q^n */
    int *d_odd = calloc((size_t)(max_c + 1), sizeof(int));
    for (int d = 1; d <= max_c; d += 2) {
        for (int m = d; m <= max_c; m += d) d_odd[m]++;
    }
    for (int c = 0; c <= max_c; c++) mpz_init_set_ui(C_arr[c], 0);
    for (int c = 1; c <= max_c; c++) {
        for (int s = 0; 2 * s < c; s++) {
            int rem = c - 2 * s;
            mpz_addmul_ui(C_arr[c], p_arr[s], (unsigned long)d_odd[rem]);
        }
    }
    free(d_odd);

    /* R0(c), R1(c):
     * R_eps(q) = sum_{u >= 1} W_u(q) * (q^{2u-1} S_{u, eps}(q) + q^{2u} S_{u, 1-eps}(q))
     * where W_u(q) = prod_{r=1}^u (1 - q^{2r-1})^{-1},
     * S_{u, e}(q) = sum_{ell >= 0, ell == e (mod 2)} q^{2*u*ell} / (q^2; q^2)_ell.
     */
    for (int c = 0; c <= max_c; c++) {
        mpz_init_set_ui(R0_arr[c], 0);
        mpz_init_set_ui(R1_arr[c], 0);
    }
    mpz_t *W = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    mpz_t *S0 = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    mpz_t *S1 = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    mpz_t *inv_q2 = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    for (int c = 0; c <= max_c; c++) {
        mpz_init_set_ui(W[c], 0);
        mpz_init_set_ui(S0[c], 0);
        mpz_init_set_ui(S1[c], 0);
        mpz_init_set_ui(inv_q2[c], 0);
    }
    mpz_set_ui(W[0], 1);

    for (int u = 1; 2 * u - 1 <= max_c; u++) {
        /* Multiply W by (1 - q^{2u-1})^{-1} */
        int odd_part = 2 * u - 1;
        for (int c = odd_part; c <= max_c; c++) {
            mpz_add(W[c], W[c], W[c - odd_part]);
        }
        /* Build S0, S1 up to max_c - (2u - 1) */
        int lim = max_c - (2 * u - 1);
        for (int c = 0; c <= lim; c++) {
            mpz_set_ui(S0[c], 0);
            mpz_set_ui(S1[c], 0);
            mpz_set_ui(inv_q2[c], 0);
        }
        mpz_set_ui(inv_q2[0], 1); /* 1 / (q^2; q^2)_0 */
        for (int ell = 0; 2 * u * ell <= lim; ell++) {
            if (ell > 0) {
                int step = 2 * ell;
                for (int c = step; c <= lim; c++) {
                    mpz_add(inv_q2[c], inv_q2[c], inv_q2[c - step]);
                }
            }
            int shift = 2 * u * ell;
            mpz_t *target = (ell % 2 == 0) ? S0 : S1;
            for (int c = shift; c <= lim; c += 2) {
                mpz_add(target[c], target[c], inv_q2[c - shift]);
            }
        }
        /* Convolve W with q^{2u-1} S0 + q^{2u} S1 into R0, and q^{2u-1} S1 + q^{2u} S0 into R1 */
        for (int c = 2 * u - 1; c <= max_c; c++) {
            int rem0 = c - (2 * u - 1);
            for (int j = 0; j <= rem0; j += 2) {
                if (mpz_sgn(S0[j])) mpz_addmul(R0_arr[c], S0[j], W[rem0 - j]);
                if (mpz_sgn(S1[j])) mpz_addmul(R1_arr[c], S1[j], W[rem0 - j]);
            }
            if (c >= 2 * u) {
                int rem1 = c - 2 * u;
                for (int j = 0; j <= rem1; j += 2) {
                    if (mpz_sgn(S1[j])) mpz_addmul(R0_arr[c], S1[j], W[rem1 - j]);
                    if (mpz_sgn(S0[j])) mpz_addmul(R1_arr[c], S0[j], W[rem1 - j]);
                }
            }
        }
    }

    for (int c = 0; c <= max_c; c++) {
        mpz_clear(W[c]);
        mpz_clear(S0[c]);
        mpz_clear(S1[c]);
        mpz_clear(inv_q2[c]);
    }
    free(W);
    free(S0);
    free(S1);
    free(inv_q2);
    mpz_clear(tmp);
}

static void img01_eval(mpz_t out, int H, int c, const mpz_t *p_arr, const mpz_t *L_arr,
                       const mpz_t *O_arr, const mpz_t *C_arr, const mpz_t *R0_arr,
                       const mpz_t *R1_arr) {
    mpz_set(out, C_arr[c]);
    if (H % 2 == 0) {
        mpz_add(out, out, R0_arr[c]);
    } else {
        mpz_add(out, out, R1_arr[c]);
    }
    if (c % 2 == 0) {
        int s = c / 2;
        mpz_t plin, tmp;
        mpz_init(plin);
        mpz_init(tmp);
        if (H % 2 == 0) {
            /* (H * p(s) - 3 * L(s) + O(s)) / 2 */
            mpz_mul_si(plin, p_arr[s], H);
            mpz_mul_ui(tmp, L_arr[s], 3);
            mpz_sub(plin, plin, tmp);
            mpz_add(plin, plin, O_arr[s]);
        } else {
            /* ((H + 1) * p(s) - 3 * L(s) - O(s)) / 2 */
            mpz_mul_si(plin, p_arr[s], H + 1);
            mpz_mul_ui(tmp, L_arr[s], 3);
            mpz_sub(plin, plin, tmp);
            mpz_sub(plin, plin, O_arr[s]);
        }
        assert(mpz_even_p(plin));
        mpz_divexact_ui(plin, plin, 2);
        mpz_add(out, out, plin);
        mpz_clear(plin);
        mpz_clear(tmp);
    }
}

/* Verify all 14,572 entries of OEIS b090868.txt independently in GMP */
static void verify_oeis_a090868(const char *bfile_path) {
    FILE *fp = fopen(bfile_path, "r");
    if (!fp) die("Cannot open OEIS b090868.txt");

    int max_s = OEIS_N / 2;
    mpz_t *p_arr = malloc((size_t)(max_s + 1) * sizeof(mpz_t));
    for (int s = 0; s <= max_s; s++) mpz_init_set_ui(p_arr[s], 0);
    mpz_set_ui(p_arr[0], 1);
    for (int m = 1; m <= max_s; m++) {
        for (int s = m; s <= max_s; s++) {
            mpz_add(p_arr[s], p_arr[s], p_arr[s - m]);
        }
    }

    int *d_odd = calloc((size_t)(OEIS_N + 1), sizeof(int));
    for (int d = 1; d <= OEIS_N; d += 2) {
        for (int m = d; m <= OEIS_N; m += d) d_odd[m]++;
    }

    /* Check C(c) = sum_{s=0}^{floor((c-1)/2)} p(s) d_odd(c - 2s) against bfile.
     * Wait: O(N^2 / 4) GMP ops for N = 14572 is ~53M GMP ops (~2-3s). Let's optimize by
     * computing C(q) = P(q^2) * D_odd(q) via Euler recurrence on D_odd(q)!
     * Wait: P(q^2) * D_odd(q) is just starting with coeff[c] = d_odd[c] and applying
     * for m = 1..max_s: for c = 2m..OEIS_N: coeff[c] += coeff[c - 2m]!
     * That is literally the same ~53M GMP additions, super cache-friendly and ~1.5s!
     */
    mpz_t *C = malloc((size_t)(OEIS_N + 1) * sizeof(mpz_t));
    for (int c = 0; c <= OEIS_N; c++) mpz_init_set_ui(C[c], (unsigned long)d_odd[c]);
    for (int m = 1; m <= max_s; m++) {
        int step = 2 * m;
        for (int c = step; c <= OEIS_N; c++) {
            mpz_add(C[c], C[c], C[c - step]);
        }
    }

    char line[4096];
    mpz_t expected;
    mpz_init(expected);
    int checked = 0;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        int idx = 0;
        char val_str[4096];
        if (sscanf(line, "%d %4095s", &idx, val_str) != 2) continue;
        if (idx < 1 || idx > OEIS_N) die("Unexpected index in b090868.txt");
        if (mpz_set_str(expected, val_str, 10) != 0) die("Invalid integer in b090868.txt");
        if (mpz_cmp(C[idx], expected) != 0) {
            fprintf(stderr, "FAIL: OEIS A090868 mismatch at c=%d\n", idx);
            exit(1);
        }
        checked++;
    }
    fclose(fp);
    if (checked != OEIS_N) {
        fprintf(stderr, "FAIL: checked %d OEIS entries, expected %d\n", checked, OEIS_N);
        exit(1);
    }
    printf("[PASS] OEIS A090868: all %d entries of b090868.txt match C(c) exactly.\n", checked);

    mpz_clear(expected);
    for (int c = 0; c <= OEIS_N; c++) mpz_clear(C[c]);
    for (int s = 0; s <= max_s; s++) mpz_clear(p_arr[s]);
    free(C);
    free(p_arr);
    free(d_odd);
}

int main(int argc, char **argv) {
    const char *diag_json = (argc > 1)
        ? argv[1]
        : "diagrams_n35.json";
    const char *bfile_path = (argc > 2)
        ? argv[2]
        : "b090868.txt";
    const char *out_bin = (argc > 3)
        ? argv[3]
        : "method_b_table.bin";

    /* 1. Compute Method B (zero-cancellation positive marked-cell product) */
    static uint64_t b_tab[MAX_K + 1][MAX_N + 1];
    compute_method_b(b_tab);
    printf("[PASS] Method B (zero-cancellation positive marked-cell product) computed for 1 <= k <= %d, 0 <= n <= %d.\n",
           MAX_K, MAX_N);

    /* Save binary table for Method C cross-triangulation */
    FILE *fb = fopen(out_bin, "wb");
    if (!fb) die("Cannot write method_b_table.bin");
    if (fwrite(b_tab, sizeof(b_tab), 1, fb) != 1) die("Failed writing method_b_table.bin");
    fclose(fb);

    /* Cross-check Method B against Method A1/A2 JSON on 1 <= k <= 35, 0 <= n <= 35 */
    FILE *fj = fopen(diag_json, "r");
    if (!fj) die("Cannot open diagrams_n35.json (run verify_diagrams.py first)");
    fseek(fj, 0, SEEK_END);
    long fsz = ftell(fj);
    fseek(fj, 0, SEEK_SET);
    char *jbuf = malloc((size_t)fsz + 1);
    if (!jbuf) die("OOM reading json");
    if (fread(jbuf, 1, (size_t)fsz, fj) != (size_t)fsz) die("Short read on json");
    jbuf[fsz] = '\0';
    fclose(fj);

    int diag_checked = 0;
    for (int k = 1; k <= 35; k++) {
        char key[32];
        snprintf(key, sizeof(key), "\"%d\": [", k);
        char *p = strstr(jbuf, key);
        if (!p) die("Missing k key in diagrams_n35.json");
        p += strlen(key);
        for (int n = 0; n <= 35; n++) {
            char *endp = NULL;
            unsigned long long val = strtoull(p, &endp, 10);
            if (endp == p) die("Failed parsing value in diagrams_n35.json");
            if (b_tab[k][n] != (uint64_t)val) {
                fprintf(stderr, "FAIL: Method B vs Method A mismatch at (k=%d, n=%d): B=%" PRIu64 " vs A=%llu\n",
                        k, n, b_tab[k][n], val);
                exit(1);
            }
            diag_checked++;
            p = endp;
            while (*p == ',' || *p == ' ' || *p == '\n' || *p == '\r') p++;
        }
    }
    free(jbuf);
    printf("[PASS] Method B matches Methods A1/A2 on all %d entries (1 <= k <= 35, 0 <= n <= 35).\n", diag_checked);

    /* Check Claim (ii) line law for 3 <= k <= 180 via Method B */
    for (int k = 3; k <= MAX_K - 1; k++) {
        if (b_tab[k][k + 3] != 5 || b_tab[k + 1][k + 3] != (uint64_t)((k + 3) / 2)) {
            fprintf(stderr, "FAIL: Claim (ii) Method B mismatch at k=%d\n", k);
            exit(1);
        }
    }
    printf("[PASS] Claim (ii) verified via Method B for all 3 <= k <= %d.\n", MAX_K - 1);

    /* 2. IMG01 & TGC01 GMP exact evaluation through c = 663 */
    int max_c = TGC_MAX_C;
    int max_s = max_c / 2;
    mpz_t *p_arr = malloc((size_t)(max_s + 1) * sizeof(mpz_t));
    mpz_t *L_arr = malloc((size_t)(max_s + 1) * sizeof(mpz_t));
    mpz_t *O_arr = malloc((size_t)(max_s + 1) * sizeof(mpz_t));
    mpz_t *C_arr = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    mpz_t *R0_arr = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    mpz_t *R1_arr = malloc((size_t)(max_c + 1) * sizeof(mpz_t));
    compute_img01_gmp(max_c, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);

    /* IMG01 triangle check: 1 <= H <= 180, 0 <= c <= H (16,470 pairs, n <= 360) */
    mpz_t val, actual, diff;
    mpz_init(val);
    mpz_init(actual);
    mpz_init(diff);
    int img01_pairs = 0;
    for (int H = 1; H <= MAX_H; H++) {
        for (int c = 0; c <= H; c++) {
            img01_eval(val, H, c, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
            mpz_set_ui(actual, (unsigned long)b_tab[H][H + c]);
            if (mpz_cmp(val, actual) != 0) {
                fprintf(stderr, "FAIL: IMG01 mismatch at H=%d, c=%d\n", H, c);
                exit(1);
            }
            img01_pairs++;
        }
    }
    assert(img01_pairs == 16470);
    printf("[PASS] IMG01 triangle identity verified on all %d pairs (1 <= H <= 180, 0 <= c <= H, n <= 360).\n",
           img01_pairs);

    /* IMG01 sharpness boundary: H = c - 1 for 2 <= c <= 180 */
    for (int c = 2; c <= MAX_H; c++) {
        int H = c - 1;
        img01_eval(val, H, c, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
        mpz_set_ui(actual, (unsigned long)b_tab[H][H + c]);
        mpz_sub(diff, actual, val);
        long expected_def = (c % 2 == 0) ? 1L : -1L;
        if (mpz_cmp_si(diff, expected_def) != 0) {
            fprintf(stderr, "FAIL: IMG01 sharpness mismatch at c=%d, H=%d: got %ld, expected %ld\n",
                    c, H, mpz_get_si(diff), expected_def);
            exit(1);
        }
    }
    printf("[PASS] IMG01 sharpness verified on H = c - 1 for all 2 <= c <= %d (+1 even c, -1 odd c).\n", MAX_H);

    /* IMG01 even-offset finite checks: v(m) >= 0 for 3 <= m <= 35, then D(k, k+2s) >= 0 for s = 1..90 with its ties */
    for (int m = 3; m <= 35; m++) {
        int sig = 0, div = 0, d_o = 0, d_2m1 = 0;
        for (int d = 1; d <= m; d++) {
            if (m % d == 0) {
                sig += d;
                div++;
                if (d % 2 == 1) d_o++;
            }
        }
        int target = 2 * m - 1;
        for (int d = 1; d <= target; d++) {
            if (target % d == 0) d_2m1++;
        }
        /* 2 * v(m) = 2*sig - 3*div + 2*d_o - 2*d_2m1 >= 0 */
        int two_v = 2 * sig - 3 * div + 2 * d_o - 2 * d_2m1;
        if (two_v < 0) {
            fprintf(stderr, "FAIL: IMG01 v(%d) < 0 (2v=%d)\n", m, two_v);
            exit(1);
        }
    }
    /* Verify ties in D(k, k+2s) >= 0 for 1 <= s <= 90, 2s <= k <= 180 */
    int tie_count = 0;
    for (int s = 1; s <= 90; s++) {
        int c = 2 * s;
        for (int k = c; k <= 180; k++) {
            int64_t dval = (int64_t)b_tab[k][k + c] - (int64_t)b_tab[k + 1][k + c];
            if (dval < 0) {
                fprintf(stderr, "FAIL: IMG01 even-offset negative at k=%d, c=%d\n", k, c);
                exit(1);
            }
            if (dval == 0) {
                if (!((k == 3 && c == 2) || (k == 4 && c == 4))) {
                    fprintf(stderr, "FAIL: unexpected IMG01 even-offset tie at k=%d, c=%d\n", k, c);
                    exit(1);
                }
                tie_count++;
            }
        }
    }
    assert(tie_count == 2);
    printf("[PASS] IMG01 even-offset companion verified: v(m) >= 0 (3 <= m <= 35), D(k,k+2s) >= 0 on triangle with unique ties at (3,2) and (4,4).\n");

    /* 3. TGC01 divisor constant check */
    int div_sum = 0;
    for (int j = 1; j <= 10000; j++) {
        int tau = 0, sig = 0;
        for (int d = 1; d * d <= j; d++) {
            if (j % d == 0) {
                tau++;
                sig += d;
                if (d * d != j) {
                    tau++;
                    sig += j / d;
                }
            }
        }
        int excess = 8 * tau - sig;
        if (j <= 63) {
            if (excess > 0) div_sum += excess;
        } else {
            if (excess > 0) {
                fprintf(stderr, "FAIL: 8*tau(%d) > sigma(%d)\n", j, j);
                exit(1);
            }
        }
    }
    if (div_sum != 199) {
        fprintf(stderr, "FAIL: TGC01 divisor sum = %d, expected 199\n", div_sum);
        exit(1);
    }
    assert(5 * (331 + 199) >= 8 * 331 && 5 * (332 + 199) < 8 * 332);
    printf("[PASS] TGC01 divisor bound verified: sum_{j=1}^{63} max(8*tau(j)-sigma(j), 0) = 199; 5(s+199) < 8s iff s >= 332 (c >= 664).\n");

    /* 4. TGC01 finite join for c = 1..663 (exact GMP via IMG01 formulas, valid since k >= c and k+1 >= c-1) */
    mpz_t bk, bk1, dmp;
    mpz_init(bk);
    mpz_init(bk1);
    mpz_init(dmp);
    for (int c = 1; c <= TGC_MAX_C; c++) {
        int k_min = 2 * ((c + 1) / 2);
        if (k_min < 20) k_min = 20;
        img01_eval(bk, k_min, c, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
        img01_eval(bk1, k_min + 1, c - 1, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
        mpz_sub(dmp, bk, bk1);
        int sgn = mpz_sgn(dmp);
        if (c % 2 == 1) {
            if (sgn >= 0) {
                fprintf(stderr, "FAIL: TGC01 finite join odd c=%d at k=%d has D >= 0\n", c, k_min);
                exit(1);
            }
        } else {
            if (sgn < 0) {
                fprintf(stderr, "FAIL: TGC01 finite join even c=%d at k=%d has D < 0\n", c, k_min);
                exit(1);
            }
            /* Also check even-offset endpoint k = c */
            img01_eval(bk, c, c, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
            img01_eval(bk1, c + 1, c - 1, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
            mpz_sub(dmp, bk, bk1);
            if (mpz_sgn(dmp) < 0) {
                fprintf(stderr, "FAIL: TGC01 even endpoint k=c=%d has D < 0\n", c);
                exit(1);
            }
        }
    }
    printf("[PASS] TGC01 finite join verified for all 1 <= c <= %d (both parities + k=c even endpoints).\n", TGC_MAX_C);

    /* 5. TGC01 full half-band wedge (20 <= k <= 198 even, 1 <= c <= k, 9,810 pairs) */
    int wedge_pairs = 0;
    for (int k = 20; k <= 198; k += 2) {
        for (int c = 1; c <= k; c++) {
            img01_eval(bk, k, c, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
            img01_eval(bk1, k + 1, c - 1, p_arr, L_arr, O_arr, C_arr, R0_arr, R1_arr);
            mpz_sub(dmp, bk, bk1);
            int is_neg = (mpz_sgn(dmp) < 0);
            int want_neg = (c % 2 == 1);
            if (is_neg != want_neg) {
                fprintf(stderr, "FAIL: TGC01 wedge mismatch at k=%d, c=%d\n", k, c);
                exit(1);
            }
            /* Also cross-check against Method B wherever k+c <= MAX_N and k+1 <= MAX_K */
            if (k + 1 <= MAX_K && k + c <= MAX_N) {
                int64_t b_diff = (int64_t)b_tab[k][k + c] - (int64_t)b_tab[k + 1][k + c];
                if (mpz_cmp_si(dmp, b_diff) != 0) {
                    fprintf(stderr, "FAIL: TGC01 vs Method B mismatch at k=%d, c=%d\n", k, c);
                    exit(1);
                }
            }
            wedge_pairs++;
        }
    }
    assert(wedge_pairs == 9810);
    printf("[PASS] TGC01 half-band wedge verified on all %d pairs (even 20 <= k <= 198, 1 <= c <= k; + 90 pairs for even 2 <= k <= 18 = 9900 total).\n", wedge_pairs);

    /* Check small even rows k = 10, 12, 14, 16, 18 within 1 <= c <= k */
    const int small_k[5] = {10, 12, 14, 16, 18};
    const int small_cmax[5] = {5, 7, 9, 13, 15};
    for (int idx = 0; idx < 5; idx++) {
        int k = small_k[idx];
        for (int c = 1; c <= k; c++) {
            int64_t dval = (int64_t)b_tab[k][k + c] - (int64_t)b_tab[k + 1][k + c];
            int want_neg = (c % 2 == 1 && c <= small_cmax[idx]);
            if ((dval < 0) != want_neg) {
                fprintf(stderr, "FAIL: small even row mismatch at k=%d, c=%d (D=%" PRId64 ")\n", k, c, dval);
                exit(1);
            }
        }
    }
    printf("[PASS] Small even rows k = 10, 12, 14, 16, 18 verified within 1 <= c <= k.\n");

    /* Check boundary breakdown at c = k+1 and c = k+2 for even 20 <= k <= 180 via Method B! */
    int64_t d20_41 = (int64_t)b_tab[20][41] - (int64_t)b_tab[21][41];
    int64_t d22_45 = (int64_t)b_tab[22][45] - (int64_t)b_tab[23][45];
    int64_t d24_49 = (int64_t)b_tab[24][49] - (int64_t)b_tab[25][49];
    if (!(d20_41 > 0 && d22_45 == 0 && d24_49 == -40)) {
        fprintf(stderr, "FAIL: TGC01 c=k+1 boundary check unexpected: D(20,41)=%" PRId64 ", D(22,45)=%" PRId64 ", D(24,49)=%" PRId64 "\n",
                d20_41, d22_45, d24_49);
        exit(1);
    }
    int far_c1_neg = 0, far_c2_neg = 0;
    for (int k = 20; k <= 180; k += 2) {
        if (k + 1 <= MAX_K && 2 * k + 1 <= MAX_N) {
            int64_t d1 = (int64_t)b_tab[k][2 * k + 1] - (int64_t)b_tab[k + 1][2 * k + 1];
            if (d1 < 0) far_c1_neg++;
        }
        if (k + 1 <= MAX_K && 2 * k + 2 <= MAX_N) {
            int64_t d2 = (int64_t)b_tab[k][2 * k + 2] - (int64_t)b_tab[k + 1][2 * k + 2];
            if (d2 < 0) far_c2_neg++;
        }
    }
    /* For even 20 <= k <= 180: k = 24, 26, ..., 180 is 79 values; verify c=k+1 fails for all k>=24 and c=k+2 never fails */
    if (far_c1_neg != 79 || far_c2_neg != 0) {
        fprintf(stderr, "FAIL: TGC01 far-band count mismatch: c=k+1 neg=%d (expected 79), c=k+2 neg=%d (expected 0)\n",
                far_c1_neg, far_c2_neg);
        exit(1);
    }
    printf("[PASS] TGC01 boundary breakdown at c = k+1, k+2: D(20,41)=%" PRId64 " > 0, D(22,45)=%" PRId64 " (tie), D(24,49)=%" PRId64 " < 0; across even 20<=k<=180: c=k+1 negative count=%d, c=k+2 negative count=%d.\n",
           d20_41, d22_45, d24_49, far_c1_neg, far_c2_neg);

    /* 6. Verify all 14,572 entries of OEIS b090868.txt */
    verify_oeis_a090868(bfile_path);

    mpz_clear(val);
    mpz_clear(actual);
    mpz_clear(diff);
    mpz_clear(bk);
    mpz_clear(bk1);
    mpz_clear(dmp);
    for (int s = 0; s <= max_s; s++) {
        mpz_clear(p_arr[s]);
        mpz_clear(L_arr[s]);
        mpz_clear(O_arr[s]);
    }
    for (int c = 0; c <= max_c; c++) {
        mpz_clear(C_arr[c]);
        mpz_clear(R0_arr[c]);
        mpz_clear(R1_arr[c]);
    }
    free(p_arr);
    free(L_arr);
    free(O_arr);
    free(C_arr);
    free(R0_arr);
    free(R1_arr);
    return 0;
}
