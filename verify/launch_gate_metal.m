/*
 * Apple M2 Metal GPU-Accelerated Exact 2-Step Launch-Gate Engine (`launch_gate_metal.m`).
 *
 * Architecture (100% bit-for-bit identical to launch_gate_fast64.c):
 *   - Uses Apple Silicon Unified Memory (MTLResourceStorageModeShared, zero copy!).
 *   - 8 CPU threads compute `inv3_cur = 3^{-t0} mod 2^{64*W_cur}` in batches of BATCH_T0,
 *     handle the tiny exact ranges s0 in [1, s0_fast-1] and s0 in [B+1, f1], and pack
 *     each t0's words [w_lo .. w_hi+1] into a contiguous shared GPU buffer.
 *   - Metal GPU dispatches 1 GPU thread per 64-bit word (millions of threads in parallel)
 *     to run the exact branchless 64-bit sliding-window check `(win - target1) <= 1UL`.
 *   - Any GPU hit (probability ~2^{-63} per bit!) is appended atomically to a small hit
 *     buffer and verified to full precision on CPU via `verify_candidate`.
 *
 * Compile:
 *   clang -O3 -march=native -fobjc-arc -framework Metal -framework Foundation -pthread \
 *         launch_gate_metal.m -lm -o launch_gate_metal
 * Usage:
 *   ./launch_gate_metal <L_cap> <num_gates> [num_cpu_threads]
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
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
    int32_t t0;
    int32_t B;
    uint32_t word_offset;  /* offset in shared words buffer */
    uint32_t w_lo;         /* starting word index in inv3_cur */
    uint32_t num_words;    /* number of words to scan (w_hi - w_lo + 1) */
    uint32_t k_lo;         /* starting bit in first word */
    uint32_t k_hi;         /* ending bit in last word */
    uint32_t pad;
    uint64_t target1;      /* target0 - 1ULL */
} TaskDesc;

typedef struct {
    int32_t t0;
    int32_t s0;
    int32_t B;
    int32_t pad;
} HitRec;

static NSString *const kMetalSource = @""
"#include <metal_stdlib>\n"
"using namespace metal;\n"
"\n"
"struct TaskDesc {\n"
"    int t0;\n"
"    int B;\n"
"    uint word_offset;\n"
"    uint w_lo;\n"
"    uint num_words;\n"
"    uint k_lo;\n"
"    uint k_hi;\n"
"    uint pad;\n"
"    ulong target1;\n"
"};\n"
"\n"
"struct HitRec {\n"
"    int t0;\n"
"    int s0;\n"
"    int B;\n"
"    int pad;\n"
"};\n"
"\n"
"kernel void scan_windows(\n"
"    device const ulong *words [[buffer(0)]],\n"
"    device const TaskDesc *tasks [[buffer(1)]],\n"
"    device const uint *task_prefix [[buffer(2)]],\n"
"    device atomic_uint *hit_count [[buffer(3)]],\n"
"    device HitRec *hits [[buffer(4)]],\n"
"    constant uint &num_tasks [[buffer(5)]],\n"
"    constant uint &total_words [[buffer(6)]],\n"
"    uint gid [[thread_position_in_grid]]\n"
") {\n"
"    if (gid >= total_words) return;\n"
"    /* Binary search which task owns gid */\n"
"    uint lo_i = 0, hi_i = num_tasks;\n"
"    while (lo_i + 1 < hi_i) {\n"
"        uint mid = (lo_i + hi_i) >> 1;\n"
"        if (task_prefix[mid] <= gid) lo_i = mid;\n"
"        else hi_i = mid;\n"
"    }\n"
"    TaskDesc td = tasks[lo_i];\n"
"    uint local_w = gid - task_prefix[lo_i];\n"
"    uint idx = td.word_offset + local_w;\n"
"    ulong lo = words[idx];\n"
"    ulong hi = words[idx + 1];\n"
"    ulong target1 = td.target1;\n"
"\n"
"    uint ks = (local_w == 0) ? td.k_lo : 0u;\n"
"    uint ke = (local_w + 1 == td.num_words) ? td.k_hi : 63u;\n"
"\n"
"    if (ks == 0u && ke == 63u) {\n"
"        ulong hit = ((lo - target1) <= 1UL) ? 1UL : 0UL;\n"
"        for (uint k = 1u; k < 64u; k++) {\n"
"            ulong win = (lo >> k) | (hi << (64u - k));\n"
"            hit |= ((win - target1) <= 1UL) ? 1UL : 0UL;\n"
"        }\n"
"        if (hit != 0UL) {\n"
"            uint abs_w = td.w_lo + local_w;\n"
"            for (uint k = 0u; k < 64u; k++) {\n"
"                ulong win = (k == 0u) ? lo : ((lo >> k) | (hi << (64u - k)));\n"
"                if ((win - target1) <= 1UL) {\n"
"                    uint slot = atomic_fetch_add_explicit(hit_count, 1u, memory_order_relaxed);\n"
"                    if (slot < 65536u) {\n"
"                        hits[slot].t0 = td.t0;\n"
"                        hits[slot].s0 = td.B - int((abs_w << 6) + k);\n"
"                        hits[slot].B = td.B;\n"
"                    }\n"
"                }\n"
"            }\n"
"        }\n"
"    } else {\n"
"        uint abs_w = td.w_lo + local_w;\n"
"        for (uint k = ks; k <= ke; k++) {\n"
"            ulong win = (k == 0u) ? lo : ((lo >> k) | (hi << (64u - k)));\n"
"            if ((win - target1) <= 1UL) {\n"
"                uint slot = atomic_fetch_add_explicit(hit_count, 1u, memory_order_relaxed);\n"
"                if (slot < 65536u) {\n"
"                    hits[slot].t0 = td.t0;\n"
"                    hits[slot].s0 = td.B - int((abs_w << 6) + k);\n"
"                    hits[slot].B = td.B;\n"
"                }\n"
"            }\n"
"        }\n"
"    }\n"
"}\n";

typedef struct {
    double L_cap;
    double beta;
    double bm1_ub;
    int t0_max;
    int S_cap;
    int W_full;
    double init_best;
    int init_t0, init_s0, init_t1;
} GateCfg;

static inline void verify_candidate(
    const GateCfg *cfg, int t0, int s0, int B,
    const uint64_t *inv3_cur, int W_cur,
    uint64_t *full_buf, int *full_buf_t0,
    double *best_L2, int *best_t0, int *best_s0, int *best_t1
) {
    int t1_arch_max = (int)floor(cfg->L_cap + cfg->bm1_ub * (double)t0 - (double)s0 + 0.01);
    if (t1_arch_max < 1) return;
    int t1_need = (int)floor((*best_L2 - cfg->L_cap + (double)s0 + 0.999999) / cfg->bm1_ub - (double)t0) + 1;
    if (t1_need < 1) t1_need = 1;
    if (t1_need > t1_arch_max) return;

    int max_bit = t1_arch_max + s0;
    int cur_bits = W_cur * 64;
    int lim_bit = (max_bit < cur_bits) ? max_bit : cur_bits;
    int first1 = first_one_bit_exact(inv3_cur, s0, B, lim_bit);
    if (first1 == cur_bits && cur_bits < max_bit) {
        if (*full_buf_t0 != t0) {
            pow_inv3_mod_2pow(t0, full_buf, cfg->W_full);
            *full_buf_t0 = t0;
        }
        first1 = first_one_bit_exact(full_buf, s0, B, max_bit);
    }
    int t1_max = first1 - s0;
    if (t1_max < t1_need) return;
    if (t1_max > t1_arch_max) t1_max = t1_arch_max;

    double L2_val = cfg->L_cap + cfg->bm1_ub * (double)(t0 + t1_max) - (double)s0 - 0.999999;
    if (L2_val > *best_L2) {
        *best_L2 = L2_val;
        *best_t0 = t0;
        *best_s0 = s0;
        *best_t1 = t1_max;
    }
}

/* Per-thread persistent inv3 state so we sweep [t0_lo..t0_hi] across batches with O(1) div3 per t0! */
typedef struct {
    int tid;
    int t0_cur;
    int t0_hi;
    int W_alloc;
    uint64_t *inv3_cur;
    uint64_t *inv3_nxt;
    uint64_t *full_buf;
    int full_buf_t0;
    double best_L2;
    int best_t0, best_s0, best_t1;
} WorkerState;

typedef struct {
    const GateCfg *cfg;
    WorkerState *ts;
    int count;          /* how many t0 to produce in this batch */
    uint64_t *out_words;
    size_t max_words;
    TaskDesc *out_tasks;
    int max_tasks;
    uint32_t produced_tasks;
    uint32_t produced_words;
} BatchArg;

static void *batch_producer(void *arg) {
    BatchArg *ba = (BatchArg *)arg;
    const GateCfg *cfg = ba->cfg;
    WorkerState *ts = ba->ts;
    double L_cap = cfg->L_cap;
    double beta = cfg->beta;
    double bm1_ub = cfg->bm1_ub;
    int S_cap = cfg->S_cap;

    uint32_t n_tasks = 0;
    uint32_t w_off = 0;

    for (int step = 0; step < ba->count && ts->t0_cur <= ts->t0_hi; step++) {
        int t0 = ts->t0_cur;
        int B = (int)floor(L_cap - (double)t0) + 1;
        int W_cur = (B >> 6) + 5;
        if (W_cur > ts->W_alloc) W_cur = ts->W_alloc;

        double best_L2 = ts->best_L2;
        double s0_arch_f = (bm1_ub * (L_cap + beta * (double)t0 + 0.01) - (best_L2 - L_cap + 0.999999)) / beta;
        int s0_hi = (int)floor(s0_arch_f) + 1;
        if (s0_hi >= S_cap) s0_hi = S_cap - 1;

        if (s0_hi >= 1) {
            uint64_t target0 = extract_u64(ts->inv3_cur, B);
            uint64_t target1 = target0 - 1ULL;

            int f1;
            if (target0 != 0) {
                f1 = B + __builtin_ctzll(target0);
            } else {
                if (ts->full_buf_t0 != t0) {
                    pow_inv3_mod_2pow(t0, ts->full_buf, cfg->W_full);
                    ts->full_buf_t0 = t0;
                }
                int w = B >> 6, b = B & 63;
                uint64_t m = ts->full_buf[w] >> b;
                if (m != 0) f1 = B + __builtin_ctzll(m);
                else {
                    f1 = cfg->W_full * 64;
                    for (int ww = w + 1; ww < cfg->W_full; ww++) {
                        if (ts->full_buf[ww] != 0) { f1 = (ww << 6) + __builtin_ctzll(ts->full_buf[ww]); break; }
                    }
                }
            }
            if (s0_hi > f1) s0_hi = f1;

            double rhs64 = (double)(B + 64 + t0) - (best_L2 - L_cap + 0.999999) / bm1_ub;
            int s0_fast = (int)ceil(rhs64 * bm1_ub / beta) + 1;
            if (s0_fast < 1) s0_fast = 1;

            /* 1) Small s0 on CPU */
            int s0_small_hi = (s0_hi < s0_fast - 1) ? s0_hi : (s0_fast - 1);
            for (int s0 = 1; s0 <= s0_small_hi; s0++) {
                int t1_need = (int)floor((ts->best_L2 - L_cap + (double)s0 + 0.999999) / bm1_ub - (double)t0) + 1;
                if (t1_need < 1) t1_need = 1;
                int need_zeros = t1_need + s0 - B;
                if (need_zeros <= 0) {
                    verify_candidate(cfg, t0, s0, B, ts->inv3_cur, W_cur, ts->full_buf, &ts->full_buf_t0,
                                     &ts->best_L2, &ts->best_t0, &ts->best_s0, &ts->best_t1);
                    continue;
                }
                uint64_t sh64 = (s0 <= B) ? extract_u64(ts->inv3_cur, B - s0)
                                          : ((s0 - B < 64) ? (ts->inv3_cur[0] << (s0 - B)) : 0ULL);
                uint64_t d0 = target0 - sh64;
                uint64_t d1 = d0 - 1ULL;
                if (need_zeros >= 64) {
                    if ((d0 == 0) | (d1 == 0))
                        verify_candidate(cfg, t0, s0, B, ts->inv3_cur, W_cur, ts->full_buf, &ts->full_buf_t0,
                                         &ts->best_L2, &ts->best_t0, &ts->best_s0, &ts->best_t1);
                } else {
                    uint64_t mask = (1ULL << need_zeros) - 1ULL;
                    if (((d0 & mask) == 0) | ((d1 & mask) == 0))
                        verify_candidate(cfg, t0, s0, B, ts->inv3_cur, W_cur, ts->full_buf, &ts->full_buf_t0,
                                         &ts->best_L2, &ts->best_t0, &ts->best_s0, &ts->best_t1);
                }
            }

            /* 2) Bulk s0 in [s0_fast, min(s0_hi, B)]: pack words for Metal GPU! */
            int s0_bulk_hi = (s0_hi < B) ? s0_hi : B;
            if (s0_fast <= s0_bulk_hi) {
                int p_lo = B - s0_bulk_hi;
                int p_hi = B - s0_fast;
                int w_lo = p_lo >> 6;
                int w_hi = p_hi >> 6;
                uint32_t nw = (uint32_t)(w_hi - w_lo + 1);
                if (w_off + nw + 1 <= ba->max_words && (int)n_tasks < ba->max_tasks) {
                    memcpy(ba->out_words + w_off, ts->inv3_cur + w_lo, (size_t)(nw + 1) * sizeof(uint64_t));
                    TaskDesc td;
                    td.t0 = t0;
                    td.B = B;
                    td.word_offset = w_off;
                    td.w_lo = (uint32_t)w_lo;
                    td.num_words = nw;
                    td.k_lo = (uint32_t)(p_lo & 63);
                    td.k_hi = (uint32_t)(p_hi & 63);
                    td.pad = 0;
                    td.target1 = target1;
                    ba->out_tasks[n_tasks++] = td;
                    w_off += nw + 1;
                } else {
                    /* Buffer full: stop batch early (will resume at this t0 next batch!) */
                    break;
                }
            }

            /* 3) Tiny tail s0 > B on CPU */
            int s0_tail_lo = (s0_fast > B + 1) ? s0_fast : (B + 1);
            if (s0_tail_lo <= s0_hi) {
                for (int s0 = s0_tail_lo; s0 <= s0_hi; s0++) {
                    verify_candidate(cfg, t0, s0, B, ts->inv3_cur, W_cur, ts->full_buf, &ts->full_buf_t0,
                                     &ts->best_L2, &ts->best_t0, &ts->best_s0, &ts->best_t1);
                }
            }
        }

        if (t0 < ts->t0_hi) {
            div3_mod_2pow(ts->inv3_cur, ts->inv3_nxt, W_cur);
            uint64_t *sw = ts->inv3_cur; ts->inv3_cur = ts->inv3_nxt; ts->inv3_nxt = sw;
        }
        ts->t0_cur++;
    }

    ba->produced_tasks = n_tasks;
    ba->produced_words = w_off;
    return NULL;
}

static double run_gate_metal(
    id<MTLDevice> device, id<MTLCommandQueue> queue, id<MTLComputePipelineState> pso,
    double L_cap, int num_threads, int *out_t0, int *out_s0, int *out_t1
) {
    const double beta = log2(3.0);
    const double bm1_ub = (beta - 1.0) + 1e-12;
    int t0_max = (int)floor(L_cap);
    int S_cap = (int)ceil(bm1_ub * L_cap) + 16;
    double L2_large_s = beta * (beta * L_cap - (double)S_cap) - 0.999999;

    int max_exp = (int)floor((beta + 1e-9) * L_cap) + 16;
    int W_full = (max_exp + 63) / 64 + 2;

    GateCfg cfg = { L_cap, beta, bm1_ub, t0_max, S_cap, W_full, L2_large_s, 0, 0, 0 };

    /* Seed from top 64 values of t0 */
    int seed_lo = (t0_max > 64) ? (t0_max - 64) : 1;
    int W_seed = (W_full < 8) ? W_full : 8;
    uint64_t *sc = (uint64_t *)calloc((size_t)W_seed, sizeof(uint64_t));
    uint64_t *sn = (uint64_t *)calloc((size_t)W_seed, sizeof(uint64_t));
    uint64_t *sf = (uint64_t *)malloc((size_t)W_full * sizeof(uint64_t));
    int sft0 = -1;
    pow_inv3_mod_2pow(seed_lo, sc, W_seed);
    for (int t0 = seed_lo; t0 <= t0_max; t0++) {
        int B = (int)floor(L_cap - (double)t0) + 1;
        for (int s0 = 1; s0 <= 4 && s0 < S_cap; s0++) {
            verify_candidate(&cfg, t0, s0, B, sc, W_seed, sf, &sft0,
                             &cfg.init_best, &cfg.init_t0, &cfg.init_s0, &cfg.init_t1);
        }
        if (t0 < t0_max) { div3_mod_2pow(sc, sn, W_seed); uint64_t *sw = sc; sc = sn; sn = sw; }
    }
    free(sc); free(sn); free(sf);

    if (num_threads > 16) num_threads = 16;
    if (num_threads > t0_max) num_threads = t0_max;

    /* Partition t0 evenly by div3 work */
    WorkerState ts[16];
    int chunk = t0_max / num_threads;
    int rem = t0_max % num_threads;
    int cur = 1;
    for (int i = 0; i < num_threads; i++) {
        int len = chunk + (i < rem ? 1 : 0);
        int lo = cur, hi = cur + len - 1;
        cur += len;
        int B_init = (int)floor(L_cap - (double)lo) + 1;
        int W_alloc = (B_init >> 6) + 6;
        if (W_alloc > W_full) W_alloc = W_full;
        ts[i].tid = i; ts[i].t0_cur = lo; ts[i].t0_hi = hi; ts[i].W_alloc = W_alloc;
        ts[i].inv3_cur = (uint64_t *)calloc((size_t)W_alloc, sizeof(uint64_t));
        ts[i].inv3_nxt = (uint64_t *)calloc((size_t)W_alloc, sizeof(uint64_t));
        ts[i].full_buf = (uint64_t *)malloc((size_t)W_full * sizeof(uint64_t));
        ts[i].full_buf_t0 = -1;
        ts[i].best_L2 = cfg.init_best;
        ts[i].best_t0 = cfg.init_t0; ts[i].best_s0 = cfg.init_s0; ts[i].best_t1 = cfg.init_t1;
        pow_inv3_mod_2pow(lo, ts[i].inv3_cur, W_alloc);
    }

    /* Double-buffered shared GPU memory (~64 MB per buffer for words -> 8M uint64s) */
    const size_t WORDS_PER_THREAD = 2 * 1024 * 1024; /* 16 MB per thread */
    const size_t TOTAL_WORDS_CAP = WORDS_PER_THREAD * (size_t)num_threads;
    const int TASKS_PER_THREAD = 2048;
    const int TOTAL_TASKS_CAP = TASKS_PER_THREAD * num_threads;

    id<MTLBuffer> wordsBuf[2];
    id<MTLBuffer> tasksBuf[2];
    id<MTLBuffer> prefixBuf[2];
    id<MTLBuffer> hitCntBuf[2];
    id<MTLBuffer> hitsBuf[2];
    for (int b = 0; b < 2; b++) {
        wordsBuf[b] = [device newBufferWithLength:TOTAL_WORDS_CAP * sizeof(uint64_t) options:MTLResourceStorageModeShared];
        tasksBuf[b] = [device newBufferWithLength:(size_t)TOTAL_TASKS_CAP * sizeof(TaskDesc) options:MTLResourceStorageModeShared];
        prefixBuf[b] = [device newBufferWithLength:(size_t)(TOTAL_TASKS_CAP + 1) * sizeof(uint32_t) options:MTLResourceStorageModeShared];
        hitCntBuf[b] = [device newBufferWithLength:sizeof(uint32_t) options:MTLResourceStorageModeShared];
        hitsBuf[b] = [device newBufferWithLength:65536 * sizeof(HitRec) options:MTLResourceStorageModeShared];
    }

    id<MTLCommandBuffer> inflightCmd = nil;
    int inflightSlot = -1;
    int curSlot = 0;

    uint64_t *hit_full_buf = (uint64_t *)malloc((size_t)W_full * sizeof(uint64_t));
    int hit_full_t0 = -1;
    double best_L2 = cfg.init_best;
    int best_t0 = cfg.init_t0, best_s0 = cfg.init_s0, best_t1 = cfg.init_t1;

    while (1) {
        int any_left = 0;
        for (int i = 0; i < num_threads; i++) if (ts[i].t0_cur <= ts[i].t0_hi) any_left = 1;
        if (!any_left) break;

        /* Produce batch on CPU into curSlot while GPU runs inflightSlot! */
        uint64_t *wptr = (uint64_t *)wordsBuf[curSlot].contents;
        TaskDesc *tptr = (TaskDesc *)tasksBuf[curSlot].contents;
        pthread_t pth[16];
        BatchArg barg[16];
        for (int i = 0; i < num_threads; i++) {
            barg[i].cfg = &cfg;
            barg[i].ts = &ts[i];
            barg[i].count = TASKS_PER_THREAD;
            barg[i].out_words = wptr + (size_t)i * WORDS_PER_THREAD;
            barg[i].max_words = WORDS_PER_THREAD;
            barg[i].out_tasks = tptr + i * TASKS_PER_THREAD;
            barg[i].max_tasks = TASKS_PER_THREAD;
            barg[i].produced_tasks = 0;
            barg[i].produced_words = 0;
            pthread_create(&pth[i], NULL, batch_producer, &barg[i]);
        }
        for (int i = 0; i < num_threads; i++) pthread_join(pth[i], NULL);

        /* Compact task descriptors and build prefix sums */
        uint32_t *pref = (uint32_t *)prefixBuf[curSlot].contents;
        uint32_t n_total_tasks = 0;
        uint32_t n_total_words = 0;
        for (int i = 0; i < num_threads; i++) {
            uint32_t base_w_off = (uint32_t)((size_t)i * WORDS_PER_THREAD);
            TaskDesc *src_t = tptr + i * TASKS_PER_THREAD;
            for (uint32_t k = 0; k < barg[i].produced_tasks; k++) {
                TaskDesc td = src_t[k];
                td.word_offset += base_w_off;
                tptr[n_total_tasks] = td;
                pref[n_total_tasks] = n_total_words;
                n_total_words += td.num_words;
                n_total_tasks++;
            }
        }
        pref[n_total_tasks] = n_total_words;

        /* Wait for previous GPU batch and verify any hits */
        if (inflightCmd != nil) {
            [inflightCmd waitUntilCompleted];
            uint32_t hc = *(uint32_t *)hitCntBuf[inflightSlot].contents;
            if (hc > 65536u) hc = 65536u;
            HitRec *hr = (HitRec *)hitsBuf[inflightSlot].contents;
            for (uint32_t h = 0; h < hc; h++) {
                verify_candidate(&cfg, hr[h].t0, hr[h].s0, hr[h].B,
                                 hit_full_buf, 0, hit_full_buf, &hit_full_t0,
                                 &best_L2, &best_t0, &best_s0, &best_t1);
            }
            inflightCmd = nil;
        }

        /* Dispatch curSlot to Metal GPU */
        if (n_total_words > 0) {
            *(uint32_t *)hitCntBuf[curSlot].contents = 0u;
            id<MTLCommandBuffer> cmd = [queue commandBuffer];
            id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
            [enc setComputePipelineState:pso];
            [enc setBuffer:wordsBuf[curSlot] offset:0 atIndex:0];
            [enc setBuffer:tasksBuf[curSlot] offset:0 atIndex:1];
            [enc setBuffer:prefixBuf[curSlot] offset:0 atIndex:2];
            [enc setBuffer:hitCntBuf[curSlot] offset:0 atIndex:3];
            [enc setBuffer:hitsBuf[curSlot] offset:0 atIndex:4];
            [enc setBytes:&n_total_tasks length:sizeof(uint32_t) atIndex:5];
            [enc setBytes:&n_total_words length:sizeof(uint32_t) atIndex:6];

            NSUInteger tgSize = pso.maxTotalThreadsPerThreadgroup;
            if (tgSize > 256) tgSize = 256;
            MTLSize gridSize = MTLSizeMake(n_total_words, 1, 1);
            MTLSize groupSize = MTLSizeMake(tgSize, 1, 1);
            [enc dispatchThreads:gridSize threadsPerThreadgroup:groupSize];
            [enc endEncoding];
            [cmd commit];
            inflightCmd = cmd;
            inflightSlot = curSlot;
            curSlot ^= 1;
        }
    }

    if (inflightCmd != nil) {
        [inflightCmd waitUntilCompleted];
        uint32_t hc = *(uint32_t *)hitCntBuf[inflightSlot].contents;
        if (hc > 65536u) hc = 65536u;
        HitRec *hr = (HitRec *)hitsBuf[inflightSlot].contents;
        for (uint32_t h = 0; h < hc; h++) {
            verify_candidate(&cfg, hr[h].t0, hr[h].s0, hr[h].B,
                             hit_full_buf, 0, hit_full_buf, &hit_full_t0,
                             &best_L2, &best_t0, &best_s0, &best_t1);
        }
    }

    for (int i = 0; i < num_threads; i++) {
        if (ts[i].best_L2 > best_L2) {
            best_L2 = ts[i].best_L2;
            best_t0 = ts[i].best_t0; best_s0 = ts[i].best_s0; best_t1 = ts[i].best_t1;
        }
        free(ts[i].inv3_cur);
        free(ts[i].inv3_nxt);
        free(ts[i].full_buf);
    }
    free(hit_full_buf);

    *out_t0 = best_t0; *out_s0 = best_s0; *out_t1 = best_t1;
    if (best_L2 <= L2_large_s) {
        fprintf(stderr, "ERROR: S_cap=%d too small for L_cap=%.3f\n", S_cap, L_cap);
        exit(2);
    }
    return ceil(best_L2 * 1e6) / 1e6;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc < 3) {
            fprintf(stderr, "Usage: %s <L_cap> <num_gates> [num_cpu_threads]\n", argv[0]);
            return 1;
        }
        double L_cur = atof(argv[1]);
        int num_gates = atoi(argv[2]);
        int num_threads = (argc >= 4) ? atoi(argv[3]) : 8;

        id<MTLDevice> device = MTLCreateSystemDefaultDevice();
        if (!device) { fprintf(stderr, "No Metal GPU device found!\n"); return 1; }
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:kMetalSource options:nil error:&err];
        if (!lib) { fprintf(stderr, "Metal shader compile error: %s\n", err.localizedDescription.UTF8String); return 1; }
        id<MTLFunction> fn = [lib newFunctionWithName:@"scan_windows"];
        id<MTLComputePipelineState> pso = [device newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) { fprintf(stderr, "Metal PSO error: %s\n", err.localizedDescription.UTF8String); return 1; }
        id<MTLCommandQueue> queue = [device newCommandQueue];

        printf("L_0 = %.6f (Metal GPU: %s, CPU threads=%d)\n", L_cur, device.name.UTF8String, num_threads);
        for (int g = 1; g <= num_gates; g++) {
            double t0_w = now_sec();
            int t0 = 0, s0 = 0, t1 = 0;
            double L_next = run_gate_metal(device, queue, pso, L_cur, num_threads, &t0, &s0, &t1);
            double dt = now_sec() - t0_w;
            printf("Gate %2d (%6.2fs): %12.6f -> %12.6f  (ratio=%.4f, per-step=%.4f, wit t0=%d, s0=%d, t1=%d)\n",
                   g, dt, L_cur, L_next, L_next / L_cur, sqrt(L_next / L_cur), t0, s0, t1);
            fflush(stdout);
            L_cur = L_next;
        }
    }
    return 0;
}
