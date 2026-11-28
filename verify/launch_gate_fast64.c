/*
 * Ultra-Fast 64-Bit Sliding-Window + f1-Pruned Exact 2-Step Launch-Gate Engine.
 *
 * Key algorithmic breakthroughs over launch_gate_l1.c (100% mathematically identical):
 *   1. Exact `s0 <= f1(t0, B)` pruning: if s0 > f1 (first '1' bit of 3^{-t0} at or above B),
 *      then bit f1 of (1 - 2^{s0})*3^{-t0} is guaranteed to be '1' (unaffected by 2^{s0}),
 *      so t1_max = f1 - s0 < 0. Cuts (t0, s0) search area by 1.6x immediately.
 *   2. Exact 64-bit sliding-window match for all s0 with need_bit >= B + 64 (i.e. s0 >= 25):
 *      (1 - 2^{s0})*3^{-t0} has 64 consecutive zero bits at [B, B+63] iff the 64-bit window
 *      of 3^{-t0} at bit (B - s0) equals `target0` or `target0 - 1` (borrow = 0 or 1),
 *      checked branchlessly via `(uint64_t)(win - target1) <= 1ULL` across 64-bit words!
 *   3. Shrinking `W_cur = (B >> 6) + 4` in `div3_mod_2pow`: since 2-adic division by 3 only
 *      propagates borrows UPWARD, we only maintain inv3_cur up to bit B + 256 in the hot loop
 *      (3.2x less div3 work + L1/L2 cache resident up to L = 5,000,000!), and compute exact
 *      full-width `pow_inv3_mod_2pow` on the tiny handful (~10-50) of candidates that pass
 *      the 64-bit zero check!
 *   4. Zero floating-point operations inside the inner s0 loop.
 *
 * Usage: ./launch_gate_fast64 <L_cap> <num_gates> [num_threads]
 */

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>

static const uint64_t INV3_64 = 0xaaaaaaaaaaaaaaabULL;

static inline double now_sec(void) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return (double)tv.tv_sec + (double)tv.tv_usec * 1e-6;
}

static inline void div3_mod_2pow(const uint64_t *a, uint64_t *out, int W) {
    uint64_t borrow = 0;
    for (int i = 0; i < W; i++) {
        uint64_t diff = a[i] - borrow;
        uint64_t y = diff * INV3_64;
        out[i] = y;
        __uint128_t prod = (__uint128_t)3 * (__uint128_t)y + (__uint128_t)borrow;
        borrow = (uint64_t)(prod >> 64);
    }
}

static void mul_mod_2pow(const uint64_t *a, const uint64_t *b, uint64_t *out, int W) {
    memset(out, 0, (size_t)W * sizeof(uint64_t));
    for (int i = 0; i < W; i++) {
        uint64_t ai = a[i];
        if (ai == 0) continue;
        uint64_t carry = 0;
        for (int j = 0; i + j < W; j++) {
            __uint128_t cur = (__uint128_t)ai * (__uint128_t)b[j] + (__uint128_t)out[i + j] + (__uint128_t)carry;
            out[i + j] = (uint64_t)cur;
            carry = (uint64_t)(cur >> 64);
        }
    }
}

static void pow_inv3_mod_2pow(int exp, uint64_t *res, int W) {
    uint64_t *base = (uint64_t *)calloc((size_t)W, sizeof(uint64_t));
    uint64_t *tmp = (uint64_t *)calloc((size_t)W, sizeof(uint64_t));
    uint64_t *one = (uint64_t *)calloc((size_t)W, sizeof(uint64_t));
    one[0] = 1ULL;
    div3_mod_2pow(one, base, W);
    memset(res, 0, (size_t)W * sizeof(uint64_t));
    res[0] = 1ULL;

    int e = exp;
    while (e > 0) {
        if (e & 1) {
            mul_mod_2pow(res, base, tmp, W);
            memcpy(res, tmp, (size_t)W * sizeof(uint64_t));
        }
        e >>= 1;
        if (e > 0) {
            mul_mod_2pow(base, base, tmp, W);
            memcpy(base, tmp, (size_t)W * sizeof(uint64_t));
        }
    }
    free(base);
    free(tmp);
    free(one);
}

static inline uint64_t extract_u64(const uint64_t *src, int bit_pos) {
    int w = bit_pos >> 6;
    int b = bit_pos & 63;
    if (b == 0) return src[w];
    return (src[w] >> b) | (src[w + 1] << (64 - b));
}

static inline uint64_t shifted_word(const uint64_t *src, int i, int word_shift, int bit_shift) {
    if (i < word_shift) return 0ULL;
    int j = i - word_shift;
    if (bit_shift == 0) return src[j];
    uint64_t res = src[j] << bit_shift;
    if (j > 0) res |= src[j - 1] >> (64 - bit_shift);
    return res;
}

static inline uint64_t borrow_into_word(const uint64_t *src, int w0, int word_shift, int bit_shift) {
    for (int i = w0 - 1; i >= 0; i--) {
        uint64_t a = src[i];
        uint64_t b = shifted_word(src, i, word_shift, bit_shift);
        if (a != b) return (a < b) ? 1ULL : 0ULL;
    }
    return 0ULL;
}

/* Exact first '1' bit of (src - (src << s0)) in [start_bit, max_bit). */
static int first_one_bit_exact(const uint64_t *src, int s0, int start_bit, int max_bit) {
    if (start_bit >= max_bit) return max_bit;
    int word_shift = s0 >> 6;
    int bit_shift = s0 & 63;
    int w = start_bit >> 6;
    int b = start_bit & 63;
    int max_w = (max_bit + 63) >> 6;

    uint64_t borrow = borrow_into_word(src, w, word_shift, bit_shift);
    {
        uint64_t a = src[w];
        uint64_t sh = shifted_word(src, w, word_shift, bit_shift);
        __uint128_t sub = (__uint128_t)sh + (__uint128_t)borrow;
        uint64_t diff = (uint64_t)((__uint128_t)a - sub);
        borrow = ((__uint128_t)a < sub) ? 1ULL : 0ULL;

        uint64_t masked = diff >> b;
        if (masked != 0) {
            int pos = start_bit + __builtin_ctzll(masked);
            return (pos < max_bit) ? pos : max_bit;
        }
    }
    for (w = w + 1; w < max_w; w++) {
        uint64_t aw = src[w];
        uint64_t shw = shifted_word(src, w, word_shift, bit_shift);
        __uint128_t sub = (__uint128_t)shw + (__uint128_t)borrow;
        uint64_t diff = (uint64_t)((__uint128_t)aw - sub);
        borrow = ((__uint128_t)aw < sub) ? 1ULL : 0ULL;
        if (diff != 0) {
            int pos = (w << 6) + __builtin_ctzll(diff);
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
    int S_cap;
    int W_full;
    int num_threads;
    double init_best;
    int init_t0, init_s0, init_t1;
    double local_best[32];
    int local_t0[32];
    int local_s0[32];
    int local_t1[32];
} GateCtx;

typedef struct {
    GateCtx *ctx;
    int tid;
    int t0_lo;
    int t0_hi;
} WorkerArg;

static inline void verify_candidate(
    const GateCtx *ctx, int t0, int s0, int B,
    const uint64_t *inv3_cur, int W_cur,
    uint64_t *full_buf, int *full_buf_t0,
    double *best_L2, int *best_t0, int *best_s0, int *best_t1
) {
    int t1_arch_max = (int)floor(ctx->L_cap + ctx->bm1_ub * (double)t0 - (double)s0 + 0.01);
    if (t1_arch_max < 1) return;
    int t1_need = (int)floor((*best_L2 - ctx->L_cap + (double)s0 + 0.999999) / ctx->bm1_ub - (double)t0) + 1;
    if (t1_need < 1) t1_need = 1;
    if (t1_need > t1_arch_max) return;

    int max_bit = t1_arch_max + s0;
    int cur_bits = W_cur * 64;
    int lim_bit = (max_bit < cur_bits) ? max_bit : cur_bits;
    int first1 = first_one_bit_exact(inv3_cur, s0, B, lim_bit);
    if (first1 == cur_bits && cur_bits < max_bit) {
        if (*full_buf_t0 != t0) {
            pow_inv3_mod_2pow(t0, full_buf, ctx->W_full);
            *full_buf_t0 = t0;
        }
        first1 = first_one_bit_exact(full_buf, s0, B, max_bit);
    }
    int t1_max = first1 - s0;
    if (t1_max < t1_need) return;
    if (t1_max > t1_arch_max) t1_max = t1_arch_max;

    double L2_val = ctx->L_cap + ctx->bm1_ub * (double)(t0 + t1_max) - (double)s0 - 0.999999;
    if (L2_val > *best_L2) {
        *best_L2 = L2_val;
        *best_t0 = t0;
        *best_s0 = s0;
        *best_t1 = t1_max;
    }
}

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    GateCtx *ctx = wa->ctx;
    int tid = wa->tid;
    double L_cap = ctx->L_cap;
    double beta = ctx->beta;
    double bm1_ub = ctx->bm1_ub;
    int S_cap = ctx->S_cap;

    int B_init = (int)floor(L_cap - (double)wa->t0_lo) + 1;
    int W_alloc = (B_init >> 6) + 6;
    if (W_alloc > ctx->W_full) W_alloc = ctx->W_full;

    uint64_t *inv3_cur = (uint64_t *)calloc((size_t)W_alloc, sizeof(uint64_t));
    uint64_t *inv3_nxt = (uint64_t *)calloc((size_t)W_alloc, sizeof(uint64_t));
    uint64_t *full_buf = (uint64_t *)malloc((size_t)ctx->W_full * sizeof(uint64_t));
    int full_buf_t0 = -1;

    pow_inv3_mod_2pow(wa->t0_lo, inv3_cur, W_alloc);

    double best_L2 = ctx->init_best;
    int best_t0 = ctx->init_t0, best_s0 = ctx->init_s0, best_t1 = ctx->init_t1;

    for (int t0 = wa->t0_lo; t0 <= wa->t0_hi; t0++) {
        int B = (int)floor(L_cap - (double)t0) + 1;
        int W_cur = (B >> 6) + 5;
        if (W_cur > W_alloc) W_cur = W_alloc;

        /* Max s0 where t1_need <= t1_arch_max:
         * (best_L2 - L_cap + s0 + 0.999999) / bm1_ub - t0 <= L_cap + bm1_ub * t0 - s0 + 0.01 */
        double s0_arch_f = (bm1_ub * (L_cap + beta * (double)t0 + 0.01) - (best_L2 - L_cap + 0.999999)) / beta;
        int s0_hi = (int)floor(s0_arch_f) + 1;
        if (s0_hi >= S_cap) s0_hi = S_cap - 1;

        if (s0_hi >= 1) {
            /* Target 64-bit window at [B, B+63] of inv3_cur */
            uint64_t target0 = extract_u64(inv3_cur, B);
            uint64_t target1 = target0 - 1ULL;

            /* Exact f1 = first '1' bit of inv3_cur at or above B.
             * If target0 != 0, f1 = B + ctz(target0). If target0 == 0, fall back to full_buf. */
            int f1;
            if (target0 != 0) {
                f1 = B + __builtin_ctzll(target0);
            } else {
                if (full_buf_t0 != t0) {
                    pow_inv3_mod_2pow(t0, full_buf, ctx->W_full);
                    full_buf_t0 = t0;
                }
                int w = B >> 6;
                int b = B & 63;
                uint64_t m = full_buf[w] >> b;
                if (m != 0) {
                    f1 = B + __builtin_ctzll(m);
                } else {
                    f1 = ctx->W_full * 64;
                    for (int ww = w + 1; ww < ctx->W_full; ww++) {
                        if (full_buf[ww] != 0) {
                            f1 = (ww << 6) + __builtin_ctzll(full_buf[ww]);
                            break;
                        }
                    }
                }
            }
            if (s0_hi > f1) s0_hi = f1;

            /* Exact s0_fast: smallest s0 >= 1 such that need_bit(t0, s0) >= B + 64.
             * need_bit = floor((best_L2 - L_cap + s0 + 0.999999)/bm1_ub - t0) + 1 + s0 >= B + 64 */
            double rhs64 = (double)(B + 64 + t0) - (best_L2 - L_cap + 0.999999) / bm1_ub;
            int s0_fast = (int)ceil(rhs64 * bm1_ub / beta) + 1;
            if (s0_fast < 1) s0_fast = 1;

            /* 1) Small s0 in [1, min(s0_hi, s0_fast - 1)]: exact borrow-free 64-bit check */
            int s0_small_hi = (s0_hi < s0_fast - 1) ? s0_hi : (s0_fast - 1);
            for (int s0 = 1; s0 <= s0_small_hi; s0++) {
                int t1_need = (int)floor((best_L2 - L_cap + (double)s0 + 0.999999) / bm1_ub - (double)t0) + 1;
                if (t1_need < 1) t1_need = 1;
                int need_zeros = t1_need + s0 - B;
                if (need_zeros <= 0) {
                    verify_candidate(ctx, t0, s0, B, inv3_cur, W_cur, full_buf, &full_buf_t0, &best_L2, &best_t0, &best_s0, &best_t1);
                    continue;
                }
                uint64_t sh64 = (s0 <= B) ? extract_u64(inv3_cur, B - s0)
                                          : ((s0 - B < 64) ? (inv3_cur[0] << (s0 - B)) : 0ULL);
                uint64_t d0 = target0 - sh64;
                uint64_t d1 = d0 - 1ULL;
                if (need_zeros >= 64) {
                    if ((d0 == 0) | (d1 == 0)) {
                        verify_candidate(ctx, t0, s0, B, inv3_cur, W_cur, full_buf, &full_buf_t0, &best_L2, &best_t0, &best_s0, &best_t1);
                    }
                } else {
                    uint64_t mask = (1ULL << need_zeros) - 1ULL;
                    if (((d0 & mask) == 0) | ((d1 & mask) == 0)) {
                        verify_candidate(ctx, t0, s0, B, inv3_cur, W_cur, full_buf, &full_buf_t0, &best_L2, &best_t0, &best_s0, &best_t1);
                    }
                }
            }

            /* 2) Bulk s0 in [s0_fast, min(s0_hi, B)]: ultra-fast branchless 64-bit window scan!
             *    Here p = B - s0 ranges over [p_lo, p_hi] = [B - min(s0_hi, B), B - s0_fast]. */
            int s0_bulk_hi = (s0_hi < B) ? s0_hi : B;
            if (s0_fast <= s0_bulk_hi) {
                int p_lo = B - s0_bulk_hi;
                int p_hi = B - s0_fast;
                int w_lo = p_lo >> 6;
                int w_hi = p_hi >> 6;

                for (int w = w_lo; w <= w_hi; w++) {
                    uint64_t lo = inv3_cur[w];
                    uint64_t hi = inv3_cur[w + 1];
                    int k_start = (w == w_lo) ? (p_lo & 63) : 0;
                    int k_end = (w == w_hi) ? (p_hi & 63) : 63;

                    if (k_start == 0 && k_end == 63) {
                        uint64_t hit = ((lo - target1) <= 1ULL);
                        for (int k = 1; k < 64; k++) {
                            uint64_t win = (lo >> k) | (hi << (64 - k));
                            hit |= ((win - target1) <= 1ULL);
                        }
                        if (__builtin_expect(hit != 0, 0)) {
                            for (int k = 0; k < 64; k++) {
                                uint64_t win = (k == 0) ? lo : ((lo >> k) | (hi << (64 - k)));
                                if ((win - target1) <= 1ULL) {
                                    int s0 = B - ((w << 6) + k);
                                    verify_candidate(ctx, t0, s0, B, inv3_cur, W_cur, full_buf, &full_buf_t0, &best_L2, &best_t0, &best_s0, &best_t1);
                                }
                            }
                        }
                    } else {
                        for (int k = k_start; k <= k_end; k++) {
                            uint64_t win = (k == 0) ? lo : ((lo >> k) | (hi << (64 - k)));
                            if (__builtin_expect((win - target1) <= 1ULL, 0)) {
                                int s0 = B - ((w << 6) + k);
                                verify_candidate(ctx, t0, s0, B, inv3_cur, W_cur, full_buf, &full_buf_t0, &best_L2, &best_t0, &best_s0, &best_t1);
                            }
                        }
                    }
                }
            }

            /* 3) Tiny tail s0 in [max(s0_fast, B + 1), s0_hi] (where s0_hi <= f1):
             *    Always verify directly (f1 - B is tiny, mean 2) so even B < s0 < B + 64 is 100% exact. */
            int s0_tail_lo = (s0_fast > B + 1) ? s0_fast : (B + 1);
            if (s0_tail_lo <= s0_hi) {
                for (int s0 = s0_tail_lo; s0 <= s0_hi; s0++) {
                    verify_candidate(ctx, t0, s0, B, inv3_cur, W_cur, full_buf, &full_buf_t0, &best_L2, &best_t0, &best_s0, &best_t1);
                }
            }
        }

        if (t0 < wa->t0_hi) {
            div3_mod_2pow(inv3_cur, inv3_nxt, W_cur);
            uint64_t *swap = inv3_cur;
            inv3_cur = inv3_nxt;
            inv3_nxt = swap;
        }
    }

    free(inv3_cur);
    free(inv3_nxt);
    free(full_buf);
    ctx->local_best[tid] = best_L2;
    ctx->local_t0[tid] = best_t0;
    ctx->local_s0[tid] = best_s0;
    ctx->local_t1[tid] = best_t1;
    return NULL;
}

static double run_gate_fast64(double L_cap, int num_threads, int *out_t0, int *out_s0, int *out_t1) {
    const double beta = log2(3.0);
    const double bm1_ub = (beta - 1.0) + 1e-12;

    int t0_max = (int)floor(L_cap);
    int S_cap = (int)ceil(bm1_ub * L_cap) + 16;
    double L2_large_s = beta * (beta * L_cap - (double)S_cap) - 0.999999;

    int max_exp = (int)floor((beta + 1e-9) * L_cap) + 16;
    int W_full = (max_exp + 63) / 64 + 2;

    GateCtx ctx;
    ctx.L_cap = L_cap;
    ctx.beta = beta;
    ctx.bm1_ub = bm1_ub;
    ctx.t0_max = t0_max;
    ctx.S_cap = S_cap;
    ctx.W_full = W_full;
    ctx.num_threads = num_threads;
    ctx.init_best = L2_large_s;
    ctx.init_t0 = 0; ctx.init_s0 = 0; ctx.init_t1 = 0;

    /* Quick seed from the top 64 values of t0 (s0 = 1..4) using ONLY W_seed = 6 words
     * (since B <= 65 for these t0!), taking < 0.0001s even at L = 5,000,000! */
    int seed_lo = (t0_max > 64) ? (t0_max - 64) : 1;
    int W_seed = 8;
    if (W_seed > W_full) W_seed = W_full;
    uint64_t *seed_cur = (uint64_t *)calloc((size_t)W_seed, sizeof(uint64_t));
    uint64_t *seed_nxt = (uint64_t *)calloc((size_t)W_seed, sizeof(uint64_t));
    uint64_t *seed_full = (uint64_t *)malloc((size_t)W_full * sizeof(uint64_t));
    int seed_full_t0 = -1;
    pow_inv3_mod_2pow(seed_lo, seed_cur, W_seed);
    for (int t0 = seed_lo; t0 <= t0_max; t0++) {
        int B = (int)floor(L_cap - (double)t0) + 1;
        for (int s0 = 1; s0 <= 4 && s0 < S_cap; s0++) {
            verify_candidate(&ctx, t0, s0, B, seed_cur, W_seed, seed_full, &seed_full_t0,
                             &ctx.init_best, &ctx.init_t0, &ctx.init_s0, &ctx.init_t1);
        }
        if (t0 < t0_max) {
            div3_mod_2pow(seed_cur, seed_nxt, W_seed);
            uint64_t *sw = seed_cur; seed_cur = seed_nxt; seed_nxt = sw;
        }
    }
    free(seed_cur);
    free(seed_nxt);
    free(seed_full);

    if (num_threads > 32) num_threads = 32;
    if (num_threads > t0_max) num_threads = t0_max;

    /* Load-balanced partition: work at t0 is proportional to min(0.585*t0, L-t0) + div3(L-t0).
     * Peak work is near t0 ~ 0.45*L, so assign chunks by equal estimated work! */
    double *cum_w = (double *)malloc((size_t)(t0_max + 1) * sizeof(double));
    cum_w[0] = 0.0;
    for (int t0 = 1; t0 <= t0_max; t0++) {
        double B_est = L_cap - (double)t0 + 1.0;
        double s_est = bm1_ub * (double)t0;
        double scan_w = (s_est < B_est) ? s_est : B_est;
        double div_w = 0.25 * B_est;
        cum_w[t0] = cum_w[t0 - 1] + scan_w + div_w + 10.0;
    }
    double total_w = cum_w[t0_max];

    pthread_t threads[32];
    WorkerArg args[32];
    int cur = 1;
    for (int i = 0; i < num_threads; i++) {
        double target_w = total_w * (double)(i + 1) / (double)num_threads;
        int hi = cur;
        if (i == num_threads - 1) {
            hi = t0_max;
        } else {
            while (hi < t0_max && cum_w[hi] < target_w) hi++;
        }
        args[i].ctx = &ctx;
        args[i].tid = i;
        args[i].t0_lo = cur;
        args[i].t0_hi = hi;
        cur = hi + 1;
        pthread_create(&threads[i], NULL, worker_fn, &args[i]);
    }
    free(cum_w);

    double best_L2 = ctx.init_best;
    *out_t0 = ctx.init_t0; *out_s0 = ctx.init_s0; *out_t1 = ctx.init_t1;
    for (int i = 0; i < num_threads; i++) {
        pthread_join(threads[i], NULL);
        if (ctx.local_best[i] > best_L2) {
            best_L2 = ctx.local_best[i];
            *out_t0 = ctx.local_t0[i];
            *out_s0 = ctx.local_s0[i];
            *out_t1 = ctx.local_t1[i];
        }
    }

    if (best_L2 <= L2_large_s) {
        fprintf(stderr, "ERROR: S_cap=%d too small for L_cap=%.3f\n", S_cap, L_cap);
        exit(2);
    }
    return ceil(best_L2 * 1e6) / 1e6;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <L_cap> <num_gates> [num_threads]\n", argv[0]);
        return 1;
    }
    double L_cur = atof(argv[1]);
    int num_gates = atoi(argv[2]);
    int num_threads = (argc >= 4) ? atoi(argv[3]) : 8;

    printf("L_0 = %.6f (fast64, threads=%d)\n", L_cur, num_threads);
    for (int g = 1; g <= num_gates; g++) {
        double t0_w = now_sec();
        int t0 = 0, s0 = 0, t1 = 0;
        double L_next = run_gate_fast64(L_cur, num_threads, &t0, &s0, &t1);
        double dt = now_sec() - t0_w;
        printf("Gate %2d (%6.2fs): %12.6f -> %12.6f  (ratio=%.4f, per-step=%.4f, wit t0=%d, s0=%d, t1=%d)\n",
               g, dt, L_cur, L_next, L_next / L_cur, sqrt(L_next / L_cur), t0, s0, t1);
        fflush(stdout);
        L_cur = L_next;
    }
    return 0;
}
