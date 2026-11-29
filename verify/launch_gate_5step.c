/*
 * Multi-Threaded 5-Step 2-Adic Inverse Launch-Gate Engine (G_5).
 *
 * Uses the exact 4-step congruence (verified in LaunchGate.lean: launch_gate_5step_identity):
 *   h_0 == (1 - 2^{s_0}) 3^{-t_0}
 *        + (1 - 2^{s_1}) 2^{t_1 + s_0} 3^{-(t_0 + t_1)}
 *        + (1 - 2^{s_2}) 2^{t_2 + s_1 + t_1 + s_0} 3^{-(t_0 + t_1 + t_2)}
 *        + (1 - 2^{s_3}) 2^{t_3 + s_2 + t_2 + s_1 + t_1 + s_0} 3^{-(t_0 + t_1 + t_2 + t_3)}
 *        (mod 2^{t_4 + s_3 + t_3 + s_2 + t_2 + s_1 + t_1 + s_0})
 * with h_0 < 2^B, B = floor(L_cap - t_0) + 1.
 *
 * Cuts 5-step growth down to ~beta (per-step base ~beta^{1/5} = 1.0965)!
 *
 * Usage: ./launch_gate_5step <L_cap> [num_threads]
 */

#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>

#define WMAX 16 /* 1024 bits: covers L_cap up to ~120 */
static const uint64_t INV3_64 = 0xaaaaaaaaaaaaaaabULL;

typedef struct { uint64_t d[WMAX]; } ubig;

static inline double now_sec(void) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return (double)tv.tv_sec + (double)tv.tv_usec * 1e-6;
}

static inline void ubig_div3(const ubig *a, ubig *out, int W) {
    uint64_t borrow = 0;
    for (int i = 0; i < W; i++) {
        uint64_t y = (a->d[i] - borrow) * INV3_64;
        out->d[i] = y;
        __uint128_t prod = (__uint128_t)3 * (__uint128_t)y + (__uint128_t)borrow;
        borrow = (uint64_t)(prod >> 64);
    }
}

static inline void ubig_shl(const ubig *a, int shift, ubig *out, int W) {
    memset(out->d, 0, (size_t)W * sizeof(uint64_t));
    if (shift >= W * 64) return;
    int ws = shift >> 6;
    int bs = shift & 63;
    for (int i = ws; i < W; i++) {
        int j = i - ws;
        uint64_t v = a->d[j] << bs;
        if (bs != 0 && j > 0) v |= a->d[j - 1] >> (64 - bs);
        out->d[i] = v;
    }
}

static inline void ubig_sub(const ubig *a, const ubig *b, ubig *out, int W) {
    uint64_t borrow = 0;
    for (int i = 0; i < W; i++) {
        __uint128_t s = (__uint128_t)b->d[i] + (__uint128_t)borrow;
        out->d[i] = (uint64_t)((__uint128_t)a->d[i] - s);
        borrow = ((__uint128_t)a->d[i] < s) ? 1ULL : 0ULL;
    }
}

static inline void ubig_add(const ubig *a, const ubig *b, ubig *out, int W) {
    uint64_t carry = 0;
    for (int i = 0; i < W; i++) {
        __uint128_t s = (__uint128_t)a->d[i] + (__uint128_t)b->d[i] + (__uint128_t)carry;
        out->d[i] = (uint64_t)s;
        carry = (uint64_t)(s >> 64);
    }
}

static inline int first_one_bit_ubig(const ubig *a, int start_bit, int max_bit, int W) {
    if (start_bit >= max_bit) return max_bit;
    int w = start_bit >> 6;
    int b = start_bit & 63;
    int max_w = (max_bit + 63) >> 6;
    if (max_w > W) max_w = W;

    uint64_t word = a->d[w] >> b;
    if (word != 0) {
        int pos = start_bit + __builtin_ctzll(word);
        return (pos < max_bit) ? pos : max_bit;
    }
    for (w = w + 1; w < max_w; w++) {
        if (a->d[w] != 0) {
            int pos = (w << 6) + __builtin_ctzll(a->d[w]);
            return (pos < max_bit) ? pos : max_bit;
        }
    }
    return max_bit;
}

typedef struct {
    double L_cap;
    double beta;
    double bm1_ub;
    int t0_max;
    int S0_cap, S1_cap, S2_cap, S3_cap;
    int W;
    const ubig *inv3_pows;
    atomic_int next_t0;
    double init_best;
    double local_best[32];
    int wt[32][9]; /* t0, s0, t1, s1, t2, s2, t3, s3, t4 */
} Ctx5;

typedef struct { Ctx5 *ctx; int tid; } WArg5;

static void *worker5(void *arg) {
    WArg5 *wa = (WArg5 *)arg;
    Ctx5 *c = wa->ctx;
    int tid = wa->tid;
    int W = c->W;
    double L_cap = c->L_cap;
    double beta = c->beta;
    double bm1_ub = c->bm1_ub;
    double beta2 = beta * beta;
    double beta3 = beta2 * beta;
    double beta4 = beta3 * beta;

    double best_L5 = c->init_best;
    int bw[9] = {0};

    ubig tmp_sh, term1, base_t2, tmp_sh2, term2, h0_3;
    ubig base_t3, tmp_sh3, term3, h0_4, base_t4, tmp_sh4, term4, h0_5;

    while (1) {
        int t0 = atomic_fetch_add(&c->next_t0, 1);
        if (t0 > c->t0_max) break;

        int B = (int)floor(L_cap - (double)t0) + 1;
        const ubig *inv3_t0 = &c->inv3_pows[t0];

        int s0_lim = (int)floor(L_cap + bm1_ub * (double)t0 - best_L5 / beta4) + 1;
        if (s0_lim < 1) continue;
        if (s0_lim >= c->S0_cap) s0_lim = c->S0_cap - 1;

        for (int s0 = 1; s0 <= s0_lim; s0++) {
            int t1_arch_max = (int)floor(L_cap + bm1_ub * (double)t0 - (double)s0 + 0.01);
            if (t1_arch_max < 1) break;

            ubig_shl(inv3_t0, s0, &tmp_sh, W);
            ubig_sub(inv3_t0, &tmp_sh, &term1, W);
            int first1_2 = first_one_bit_ubig(&term1, B, t1_arch_max + s0, W);
            int t1_max = first1_2 - s0;
            if (t1_max < 1) continue;
            if (t1_max > t1_arch_max) t1_max = t1_arch_max;

            for (int t1 = 1; t1 <= t1_max; t1++) {
                double L2_no_s1 = L_cap + bm1_ub * (double)(t0 + t1) - (double)s0;
                int s1_lim = (int)floor(L2_no_s1 - best_L5 / beta3) + 1;
                if (s1_lim < 1) continue;
                if (s1_lim > c->S1_cap) s1_lim = c->S1_cap;

                const ubig *inv3_01 = &c->inv3_pows[t0 + t1];
                int shift_1 = t1 + s0;
                ubig_shl(inv3_01, shift_1, &base_t2, W);

                for (int s1 = 1; s1 <= s1_lim; s1++) {
                    int t2_arch_max = (int)floor(L2_no_s1 - (double)s1 + 0.01);
                    if (t2_arch_max < 1) break;

                    ubig_shl(&base_t2, s1, &tmp_sh2, W);
                    ubig_sub(&base_t2, &tmp_sh2, &term2, W);
                    ubig_add(&term1, &term2, &h0_3, W);

                    int max_bit_3 = t2_arch_max + shift_1 + s1;
                    if (max_bit_3 > W * 64) max_bit_3 = W * 64;
                    int first1_3 = first_one_bit_ubig(&h0_3, B, max_bit_3, W);
                    int t2_max = first1_3 - shift_1 - s1;
                    if (t2_max < 1) continue;
                    if (t2_max > t2_arch_max) t2_max = t2_arch_max;

                    for (int t2 = 1; t2 <= t2_max; t2++) {
                        double L3_no_s2 = L2_no_s1 - (double)s1 + bm1_ub * (double)t2;
                        int s2_lim = (int)floor(L3_no_s2 - best_L5 / beta2) + 1;
                        if (s2_lim < 1) continue;
                        if (s2_lim > c->S2_cap) s2_lim = c->S2_cap;

                        const ubig *inv3_012 = &c->inv3_pows[t0 + t1 + t2];
                        int shift_2 = shift_1 + s1 + t2;
                        ubig_shl(inv3_012, shift_2, &base_t3, W);

                        for (int s2 = 1; s2 <= s2_lim; s2++) {
                            int t3_arch_max = (int)floor(L3_no_s2 - (double)s2 + 0.01);
                            if (t3_arch_max < 1) break;

                            ubig_shl(&base_t3, s2, &tmp_sh3, W);
                            ubig_sub(&base_t3, &tmp_sh3, &term3, W);
                            ubig_add(&h0_3, &term3, &h0_4, W);

                            int max_bit_4 = t3_arch_max + shift_2 + s2;
                            if (max_bit_4 > W * 64) max_bit_4 = W * 64;
                            int first1_4 = first_one_bit_ubig(&h0_4, B, max_bit_4, W);
                            int t3_max = first1_4 - shift_2 - s2;
                            if (t3_max < 1) continue;
                            if (t3_max > t3_arch_max) t3_max = t3_arch_max;

                            for (int t3 = 1; t3 <= t3_max; t3++) {
                                double L4_no_s3 = L3_no_s2 - (double)s2 + bm1_ub * (double)t3;
                                int s3_lim = (int)floor(L4_no_s3 - (best_L5 + 0.999999) / beta) + 1;
                                if (s3_lim < 1) continue;
                                if (s3_lim > c->S3_cap) s3_lim = c->S3_cap;

                                const ubig *inv3_0123 = &c->inv3_pows[t0 + t1 + t2 + t3];
                                int shift_3 = shift_2 + s2 + t3;
                                ubig_shl(inv3_0123, shift_3, &base_t4, W);

                                for (int s3 = 1; s3 <= s3_lim; s3++) {
                                    int t4_arch_max = (int)floor(L4_no_s3 - (double)s3 + 0.01);
                                    if (t4_arch_max < 1) break;

                                    double arch_L5 = L4_no_s3 - (double)s3 + bm1_ub * (double)t4_arch_max - 0.999999;
                                    if (arch_L5 <= best_L5) break;

                                    ubig_shl(&base_t4, s3, &tmp_sh4, W);
                                    ubig_sub(&base_t4, &tmp_sh4, &term4, W);
                                    ubig_add(&h0_4, &term4, &h0_5, W);

                                    int max_bit_5 = t4_arch_max + shift_3 + s3;
                                    if (max_bit_5 > W * 64) max_bit_5 = W * 64;
                                    int first1_5 = first_one_bit_ubig(&h0_5, B, max_bit_5, W);
                                    int t4_max = first1_5 - shift_3 - s3;
                                    if (t4_max < 1) continue;
                                    if (t4_max > t4_arch_max) t4_max = t4_arch_max;

                                    double L5_val = L4_no_s3 - (double)s3 + bm1_ub * (double)t4_max - 0.999999;
                                    if (L5_val > best_L5) {
                                        best_L5 = L5_val;
                                        bw[0] = t0; bw[1] = s0; bw[2] = t1; bw[3] = s1;
                                        bw[4] = t2; bw[5] = s2; bw[6] = t3; bw[7] = s3;
                                        bw[8] = t4_max;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    c->local_best[tid] = best_L5;
    memcpy(c->wt[tid], bw, sizeof(bw));
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <L_cap> [threads]\n", argv[0]);
        return 1;
    }
    double L_cap = atof(argv[1]);
    int num_threads = (argc >= 3) ? atoi(argv[2]) : 8;
    double t0_w = now_sec();

    const double beta = log2(3.0);
    const double bm1_ub = (beta - 1.0) + 1e-12;
    const double beta2 = beta * beta;
    const double beta3 = beta2 * beta;
    const double beta4 = beta3 * beta;

    int t0_max = (int)floor(L_cap);
    int S0_cap = (int)ceil((beta - 1.0 / beta3) * L_cap) + 16;
    int S1_cap = (int)ceil((beta - 1.0 / beta2) * beta * L_cap) + 16;
    int S2_cap = (int)ceil((beta - 1.0 / beta) * beta2 * L_cap) + 16;
    int S3_cap = (int)ceil(bm1_ub * beta3 * L_cap) + 16;
    double L5_large_s0 = beta4 * (beta * L_cap - (double)S0_cap);

    int max_bits = (int)ceil(beta4 * L_cap) + 48;
    int W = (max_bits + 63) / 64 + 1;
    if (W > WMAX) { fprintf(stderr, "W=%d > WMAX=%d for L_cap=%.2f\n", W, WMAX, L_cap); exit(1); }

    int max_t = (int)ceil(beta3 * L_cap) + 48;
    ubig *inv3_pows = (ubig *)calloc((size_t)(max_t + 1), sizeof(ubig));
    inv3_pows[0].d[0] = 1ULL;
    for (int k = 1; k <= max_t; k++) ubig_div3(&inv3_pows[k - 1], &inv3_pows[k], W);

    Ctx5 ctx;
    ctx.L_cap = L_cap; ctx.beta = beta; ctx.bm1_ub = bm1_ub;
    ctx.t0_max = t0_max; ctx.S0_cap = S0_cap; ctx.S1_cap = S1_cap;
    ctx.S2_cap = S2_cap; ctx.S3_cap = S3_cap;
    ctx.W = W; ctx.inv3_pows = inv3_pows;
    ctx.init_best = L5_large_s0;
    atomic_init(&ctx.next_t0, 1);

    if (num_threads > 32) num_threads = 32;
    pthread_t th[32];
    WArg5 args[32];
    for (int i = 0; i < num_threads; i++) {
        args[i].ctx = &ctx; args[i].tid = i;
        pthread_create(&th[i], NULL, worker5, &args[i]);
    }

    double best_L5 = L5_large_s0;
    int bw[9] = {0};
    for (int i = 0; i < num_threads; i++) {
        pthread_join(th[i], NULL);
        if (ctx.local_best[i] > best_L5) {
            best_L5 = ctx.local_best[i];
            memcpy(bw, ctx.wt[i], sizeof(bw));
        }
    }

    free(inv3_pows);
    if (best_L5 <= L5_large_s0) {
        fprintf(stderr, "ERROR: S0_cap=%d too small for L_cap=%.3f\n", S0_cap, L_cap);
        exit(2);
    }
    double L5_cert = ceil(best_L5 * 1e6) / 1e6;
    double dt = now_sec() - t0_w;
    printf("5-Step Gate (%6.2fs): %10.6f -> %10.6f (ratio=%.4f, per-step=%.4f, wit=%d,%d,%d,%d,%d,%d,%d,%d,%d)\n",
           dt, L_cap, L5_cert, L5_cert / L_cap, pow(L5_cert / L_cap, 0.2),
           bw[0], bw[1], bw[2], bw[3], bw[4], bw[5], bw[6], bw[7], bw[8]);
    return 0;
}
