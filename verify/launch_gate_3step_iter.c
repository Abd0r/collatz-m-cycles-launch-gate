/*
 * Multi-Threaded Iterated 3-Step 2-Adic Inverse Launch-Gate Engine (up to L_cap <= 550).
 *
 * Uses exact 1408-bit (22 x uint64_t) arithmetic + 8 pthreads to iterate:
 *     L_0 -> L_3 -> L_6 -> L_9 -> L_12
 * cutting per-step growth down to ~1.17 (beta^{1/3}) before handing off into
 * our L1-streaming 2-step Launch-Gate engine (`launch_gate_l1`).
 *
 * Usage: ./launch_gate_3step_iter <L_cap> <num_3step_gates> [num_threads]
 */

#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>

#define WMAX 64 /* 4096 bits: covers L_cap up to ~1600 */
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
    int S0_cap;
    int S1_cap;
    int W;
    const ubig *inv3_pows;
    atomic_int next_t0;
    double init_best;
    double local_best[32];
    int lt0[32], ls0[32], lt1[32], ls1[32], lt2[32];
} Ctx3;

typedef struct { Ctx3 *ctx; int tid; } WArg3;

static void *worker3(void *arg) {
    WArg3 *wa = (WArg3 *)arg;
    Ctx3 *c = wa->ctx;
    int tid = wa->tid;
    int W = c->W;
    double L_cap = c->L_cap;
    double beta = c->beta;
    double bm1_ub = c->bm1_ub;

    double best_L3 = c->init_best;
    int bt0 = 0, bs0 = 0, bt1 = 0, bs1 = 0, bt2 = 0;

    ubig tmp_sh, term1, base_t2, tmp_sh2, term2, h0_full_3;

    while (1) {
        int t0 = atomic_fetch_add(&c->next_t0, 1);
        if (t0 > c->t0_max) break;

        int B = (int)floor(L_cap - (double)t0) + 1;
        const ubig *inv3_t0 = &c->inv3_pows[t0];

        for (int s0 = 1; s0 < c->S0_cap; s0++) {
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
                int s1_limit = (int)floor(L2_no_s1 - (best_L3 + 1.999999) / beta) + 1;
                if (s1_limit < 1) continue;
                if (s1_limit > c->S1_cap) s1_limit = c->S1_cap;

                const ubig *inv3_t0t1 = &c->inv3_pows[t0 + t1];
                int shift_t1s0 = t1 + s0;
                ubig_shl(inv3_t0t1, shift_t1s0, &base_t2, W);

                for (int s1 = 1; s1 <= s1_limit; s1++) {
                    int t2_arch_max = (int)floor(L2_no_s1 - (double)s1 + 0.01);
                    if (t2_arch_max < 1) break;

                    double arch_L3 = L2_no_s1 - (double)s1 + bm1_ub * (double)t2_arch_max - 0.999999;
                    if (arch_L3 <= best_L3) break;

                    ubig_shl(&base_t2, s1, &tmp_sh2, W);
                    ubig_sub(&base_t2, &tmp_sh2, &term2, W);
                    ubig_add(&term1, &term2, &h0_full_3, W);

                    int max_bit_3 = t2_arch_max + shift_t1s0 + s1;
                    if (max_bit_3 > W * 64) max_bit_3 = W * 64;
                    int first1_3 = first_one_bit_ubig(&h0_full_3, B, max_bit_3, W);
                    int t2_max = first1_3 - shift_t1s0 - s1;
                    if (t2_max < 1) continue;
                    if (t2_max > t2_arch_max) t2_max = t2_arch_max;

                    double L3_val = L2_no_s1 - (double)s1 + bm1_ub * (double)t2_max - 0.999999;
                    if (L3_val > best_L3) {
                        best_L3 = L3_val;
                        bt0 = t0; bs0 = s0; bt1 = t1; bs1 = s1; bt2 = t2_max;
                    }
                }
            }
        }
    }

    c->local_best[tid] = best_L3;
    c->lt0[tid] = bt0; c->ls0[tid] = bs0; c->lt1[tid] = bt1; c->ls1[tid] = bs1; c->lt2[tid] = bt2;
    return NULL;
}

static double run_3step_gate(double L_cap, int num_threads) {
    double t0_w = now_sec();
    const double beta = log2(3.0);
    const double bm1_ub = (beta - 1.0) + 1e-12;

    int t0_max = (int)floor(L_cap);
    int S0_cap = (int)ceil((beta - 1.0 / beta) * L_cap) + 14;
    int S1_cap = (int)ceil(bm1_ub * beta * L_cap) + 16;
    double L3_large_s0 = (beta * beta) * (beta * L_cap - (double)S0_cap) - 2.0 * beta - 2.0;

    int max_bits = (int)ceil((beta * beta) * L_cap) + 32;
    int W = (max_bits + 63) / 64 + 1;
    if (W > WMAX) { fprintf(stderr, "W=%d > WMAX=%d for L_cap=%.2f\n", W, WMAX, L_cap); exit(1); }

    int max_t0t1 = (int)ceil(beta * L_cap) + 32;
    ubig *inv3_pows = (ubig *)calloc((size_t)(max_t0t1 + 1), sizeof(ubig));
    inv3_pows[0].d[0] = 1ULL;
    for (int k = 1; k <= max_t0t1; k++) ubig_div3(&inv3_pows[k - 1], &inv3_pows[k], W);

    Ctx3 ctx;
    ctx.L_cap = L_cap; ctx.beta = beta; ctx.bm1_ub = bm1_ub;
    ctx.t0_max = t0_max; ctx.S0_cap = S0_cap; ctx.S1_cap = S1_cap;
    ctx.W = W; ctx.inv3_pows = inv3_pows;
    ctx.init_best = L3_large_s0;
    atomic_init(&ctx.next_t0, 1);

    if (num_threads > 32) num_threads = 32;
    pthread_t th[32];
    WArg3 args[32];
    for (int i = 0; i < num_threads; i++) {
        args[i].ctx = &ctx; args[i].tid = i;
        pthread_create(&th[i], NULL, worker3, &args[i]);
    }

    double best_L3 = L3_large_s0;
    int bt0 = 0, bs0 = 0, bt1 = 0, bs1 = 0, bt2 = 0;
    for (int i = 0; i < num_threads; i++) {
        pthread_join(th[i], NULL);
        if (ctx.local_best[i] > best_L3) {
            best_L3 = ctx.local_best[i];
            bt0 = ctx.lt0[i]; bs0 = ctx.ls0[i]; bt1 = ctx.lt1[i]; bs1 = ctx.ls1[i]; bt2 = ctx.lt2[i];
        }
    }

    free(inv3_pows);
    double L3_cert = ceil(best_L3 * 1e6) / 1e6;
    double dt = now_sec() - t0_w;
    printf("3-Step Gate (%6.2fs): %10.6f -> %10.6f (ratio=%.4f, per-step=%.4f, wit=%d,%d,%d,%d,%d)\n",
           dt, L_cap, L3_cert, L3_cert / L_cap, cbrt(L3_cert / L_cap), bt0, bs0, bt1, bs1, bt2);
    fflush(stdout);
    return L3_cert;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <L_cap> <num_gates> [threads]\n", argv[0]);
        return 1;
    }
    double L = atof(argv[1]);
    int n = atoi(argv[2]);
    int th = (argc >= 4) ? atoi(argv[3]) : 8;
    printf("L_0 = %.6f (3-step iter, threads=%d)\n", L, th);
    for (int g = 0; g < n; g++) L = run_3step_gate(L, th);
    return 0;
}
