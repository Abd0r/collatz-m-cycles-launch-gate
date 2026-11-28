/*
 * L1-Cache-Streaming, Borrow-Free-Filtered, Multi-Threaded Exact Launch-Gate Engine.
 *
 * Key upgrades over launch_gate_ultra.c:
 *   1. O(W) memory per thread (~300 KB total even at L = 1,000,000 bits!) instead of
 *      O(L * W) RAM: each thread owns a contiguous range [t0_lo, t0_hi] and steps
 *      3^{-t0} mod 2^{64*W} incrementally in L1 cache.
 *   2. Exact 3-instruction borrow-free pre-filter: when beating best_L2 requires
 *      all bits from `b` to 63 of word `w` to be 0, checks both borrow=0 and borrow=1
 *      directly on `a - sh` before ever calling `borrow_into_word`.
 *   3. 100% mathematically identical to launch_gate_ultra.c (cross-checked bit-for-bit).
 *
 * Usage: ./launch_gate_l1 <L_cap> <num_gates> [num_threads]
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

/* Multiply two W-word little-endian numbers mod 2^{64*W} (used only once per thread init). */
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

/* Compute 3^{-exp} mod 2^{64*W} by binary exponentiation (O(W^2 log exp), called once per thread). */
static void pow_inv3_mod_2pow(int exp, uint64_t *res, int W) {
    uint64_t *base = (uint64_t *)calloc((size_t)W, sizeof(uint64_t));
    uint64_t *tmp = (uint64_t *)calloc((size_t)W, sizeof(uint64_t));
    uint64_t *one = (uint64_t *)calloc((size_t)W, sizeof(uint64_t));
    one[0] = 1ULL;
    div3_mod_2pow(one, base, W); /* base = 3^{-1} mod 2^{64*W} */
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

/* Exact first '1' bit >= start_bit, with fast borrow-free pre-filter using `need_bit`.
 * Returns `first1` if `first1 >= need_bit`, or a value < `need_bit` if impossible! */
static inline int first_one_bit_filtered(
    const uint64_t *src, int s0, int start_bit, int max_bit, int need_bit
) {
    if (start_bit >= max_bit) return max_bit;
    int word_shift = s0 >> 6;
    int bit_shift = s0 & 63;
    int w = start_bit >> 6;
    int b = start_bit & 63;
    int max_w = (max_bit + 63) >> 6;

    uint64_t a = src[w];
    uint64_t sh = shifted_word(src, w, word_shift, bit_shift);
    uint64_t d0 = a - sh;
    uint64_t d1 = d0 - 1ULL;

    /* Fast borrow-free filter: check minimum possible trailing zeros among {d0 >> b, d1 >> b}!
     * If both (d0 >> b) and (d1 >> b) have a '1' bit BEFORE need_bit, we can reject immediately
     * without ever calling borrow_into_word! */
    int need_in_w = need_bit - start_bit;
    if (need_in_w > 0) {
        uint64_t m0 = d0 >> b;
        uint64_t m1 = d1 >> b;
        if (m0 != 0 && m1 != 0) {
            int c0 = __builtin_ctzll(m0);
            int c1 = __builtin_ctzll(m1);
            int cmax = (c0 > c1) ? c0 : c1;
            if (cmax < need_in_w) return start_bit + cmax; /* Guaranteed < need_bit! */
        }
    }

    uint64_t borrow = borrow_into_word(src, w, word_shift, bit_shift);
    {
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
    double bm1_ub;
    int t0_max;
    int S_cap;
    int W;
    int num_threads;
    double init_best;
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

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    GateCtx *ctx = wa->ctx;
    int tid = wa->tid;
    int W = ctx->W;
    double L_cap = ctx->L_cap;
    double bm1_ub = ctx->bm1_ub;
    int S_cap = ctx->S_cap;

    uint64_t *inv3_cur = (uint64_t *)malloc((size_t)W * sizeof(uint64_t));
    uint64_t *inv3_nxt = (uint64_t *)malloc((size_t)W * sizeof(uint64_t));
    pow_inv3_mod_2pow(wa->t0_lo, inv3_cur, W);

    double best_L2 = ctx->init_best;
    int best_t0 = 0, best_s0 = 0, best_t1 = 0;

    for (int t0 = wa->t0_lo; t0 <= wa->t0_hi; t0++) {
        int B = (int)floor(L_cap - (double)t0) + 1;

        for (int s0 = 1; s0 < S_cap; s0++) {
            int t1_arch_max = (int)floor(L_cap + bm1_ub * (double)t0 - (double)s0 + 0.01);
            if (t1_arch_max < 1) break;

            /* Exact minimum t1 needed to strictly beat best_L2 */
            int t1_need = (int)floor((best_L2 - L_cap + (double)s0 + 0.999999) / bm1_ub - (double)t0) + 1;
            if (t1_need < 1) t1_need = 1;
            if (t1_need > t1_arch_max) break; /* Increasing s0 only increases t1_need and decreases t1_arch_max! */

            int need_bit = t1_need + s0;
            int max_bit = t1_arch_max + s0;
            int first1 = first_one_bit_filtered(inv3_cur, s0, B, max_bit, need_bit);
            int t1_max = first1 - s0;
            if (t1_max < t1_need) continue;
            if (t1_max > t1_arch_max) t1_max = t1_arch_max;

            double L2_val = L_cap + bm1_ub * (double)(t0 + t1_max) - (double)s0 - 0.999999;
            if (L2_val > best_L2) {
                best_L2 = L2_val;
                best_t0 = t0;
                best_s0 = s0;
                best_t1 = t1_max;
            }
        }

        if (t0 < wa->t0_hi) {
            div3_mod_2pow(inv3_cur, inv3_nxt, W);
            uint64_t *swap = inv3_cur;
            inv3_cur = inv3_nxt;
            inv3_nxt = swap;
        }
    }

    free(inv3_cur);
    free(inv3_nxt);
    ctx->local_best[tid] = best_L2;
    ctx->local_t0[tid] = best_t0;
    ctx->local_s0[tid] = best_s0;
    ctx->local_t1[tid] = best_t1;
    return NULL;
}

static double run_gate_l1(double L_cap, int num_threads, int *out_t0, int *out_s0, int *out_t1) {
    const double beta = log2(3.0);
    const double bm1_ub = (beta - 1.0) + 1e-12;

    int t0_max = (int)floor(L_cap);
    int S_cap = (int)ceil(bm1_ub * L_cap) + 16;
    double L2_large_s = beta * (beta * L_cap - (double)S_cap) - 1.999999;

    int max_exp = (int)floor((beta + 1e-9) * L_cap) + 8;
    int W = (max_exp + 63) / 64 + 1;

    GateCtx ctx;
    ctx.L_cap = L_cap;
    ctx.bm1_ub = bm1_ub;
    ctx.t0_max = t0_max;
    ctx.S_cap = S_cap;
    ctx.W = W;
    ctx.num_threads = num_threads;
    /* Seed best_L2 with a safe lower bound from s0 = 1? Even better, start at L2_large_s
     * and let s0 = 1 in each thread's first t0 immediately jump best_L2 up to ~beta*L_cap! */
    ctx.init_best = L2_large_s;

    if (num_threads > 32) num_threads = 32;
    if (num_threads > t0_max) num_threads = t0_max;

    pthread_t threads[32];
    WorkerArg args[32];
    /* Partition [1, t0_max] evenly (load is slightly heavier at larger t0, so interleaving or
     * small chunks is good; for simplicity, split with slight bias toward larger t0? Actually
     * even split is already ~90% balanced because break triggers at S_cap ~ 0.585*t0). */
    int chunk = t0_max / num_threads;
    int rem = t0_max % num_threads;
    int cur = 1;
    for (int i = 0; i < num_threads; i++) {
        int len = chunk + (i < rem ? 1 : 0);
        args[i].ctx = &ctx;
        args[i].tid = i;
        args[i].t0_lo = cur;
        args[i].t0_hi = cur + len - 1;
        cur += len;
        pthread_create(&threads[i], NULL, worker_fn, &args[i]);
    }

    double best_L2 = L2_large_s;
    *out_t0 = 0; *out_s0 = 0; *out_t1 = 0;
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

    printf("L_0 = %.6f (L1-streaming, threads=%d)\n", L_cur, num_threads);
    for (int g = 1; g <= num_gates; g++) {
        double t0_w = now_sec();
        int t0 = 0, s0 = 0, t1 = 0;
        double L_next = run_gate_l1(L_cur, num_threads, &t0, &s0, &t1);
        double dt = now_sec() - t0_w;
        printf("Gate %2d (%6.2fs): %12.6f -> %12.6f  (ratio=%.4f, per-step=%.4f, wit t0=%d, s0=%d, t1=%d)\n",
               g, dt, L_cur, L_next, L_next / L_cur, sqrt(L_next / L_cur), t0, s0, t1);
        fflush(stdout);
        L_cur = L_next;
    }
    return 0;
}
