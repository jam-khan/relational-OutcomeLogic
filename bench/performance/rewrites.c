// Paired measurements with prefilled words. All procedures use the same Kuno plan.
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "kuno-rewrites.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef uint64_t Word;
typedef KunoResult Call(Word *, const Word *, Word);
enum { N = 256, TICKETS = 4 * N, CALLS = 65536, CAP = 4 * CALLS };
static Word tape[CAP], q[N], p[N], recovery[N], base[N], cdf[N-1], small[N-1], inverse[TICKETS];
static Word seed = 12;

static Word next(void) {
    Word z = (seed += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static Word now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (Word)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void record(unsigned round, const char *task, const char *name, Word start,
                   Word count, Word consumed, Word checksum) {
    Word elapsed = now() - start;
    printf("%u,%s,%s,%.6f,%.6f,%" PRIu64 "\n", round, task, name,
           (double)elapsed / count, (double)consumed / count, checksum);
}

static void bind(Word *frame, unsigned sizes, unsigned ptrs, unsigned i, Word *a, Word n) {
    frame[sizes+i] = n;
    frame[ptrs+i] = (Word)(uintptr_t)a;
}

enum Setup { RECOVERY, RANK, SCALE, DIRECT };

// The compiler barrier forces each complete table build to be observable.
static void prepare(enum Setup kind, Word factor) {
    Word sum = 0;
    switch (kind) {
    case RECOVERY:
        for (int i = 0; i < N; ++i) {
            if (p[i] > q[i]) sum += p[i] - q[i];
            recovery[i] = sum;
        }
        break;
    case RANK:
        for (int i = 0; i < N; ++i) {
            base[i] = sum;
            if (q[i] > p[i]) sum += q[i] - p[i];
        }
        break;
    case SCALE:
        for (int i = 0; i < N-1; ++i) small[i] = cdf[i] / factor;
        break;
    case DIRECT:
        for (int i = 0; i < N-1; ++i) {
            Word end = cdf[i] / factor;
            while (sum < end) inverse[sum++] = i;
        }
        while (sum < TICKETS) inverse[sum++] = N-1;
        break;
    }
    __asm__ volatile("" ::: "memory");
}

static void setup(unsigned r, const char *task, const char *name, enum Setup kind, Word d) {
    Word start = now();
    for (int i = 0; i < 2048; ++i) prepare(kind, d);
    record(r, task, name, start, 2048, 0, 0);
}

enum Algo { SCAN, EAGER, RANKED, DELAYED, PACKED };
#define BIND_SPEC(ID) do { \
    sizes = KUNO_GEN_##ID##_SIZES; ptrs = KUNO_GEN_##ID##_PTRS; out = KUNO_GEN_##ID##_OUTPUT; \
} while (0)

static void spec(unsigned r, const char *task, enum Algo kind, unsigned bits) {
    const char *names[] = {"linear", "cdf_eager", "ranked", "cdf_delayed", "cdf_packed"};
    Word width = UINT64_C(1) << bits;
    Word mask = (N/2) * (width/2) - 1;
    Word f[KUNO_GEN_RANKED_WORDS] = {0};
    unsigned sizes, ptrs, out;
    Call *fn;
    if (kind == SCAN) {
        BIND_SPEC(SPECULATIVE);
        fn = kuno_gen_speculative;
    } else if (kind == RANKED) {
        BIND_SPEC(RANKED);
        fn = kuno_gen_ranked;
    } else {
        BIND_SPEC(SPEC_CDF);
        fn = kuno_gen_spec_cdf;
    }
    bind(f, sizes, ptrs, 0, q, N);
    bind(f, sizes, ptrs, 1, p, N);
    if (kind != SCAN) bind(f, sizes, ptrs, 2, recovery, N);
    if (kind == RANKED) bind(f, sizes, ptrs, 3, base, N);
    Word checksum = 0, count = 0;
    Word start = now();
    for (int i = 0; i < CALLS; ++i) {
        Word w = tape[i];
        f[0] = (w >> bits) & (N/2-1);
        f[1] = w & (width-1);
        Word reject = f[1] >= width/2;
        if (kind == PACKED) f[2] = (w >> 32) & mask;
        else if (kind == DELAYED) f[2] = reject ? tape[i+CALLS] & mask : 0;
        else if (kind != RANKED) f[2] = tape[i+CALLS] & mask;
        KunoResult result = fn(f, tape, 0);
        if (result.status != 5 + reject || result.cursor != 0 || f[out] >= N) abort();
        checksum += f[out];
        count += result.status == 6;
    }
    Word second = kind <= EAGER ? CALLS : kind == DELAYED ? count : 0;
    record(r, task, names[kind], start, CALLS, CALLS + second, checksum + count);
}

static void weighted(unsigned r, const char *name, unsigned kind, Word d) {
    const char *names[] = {"reference", "scaled_cdf", "inverse"};
    Word f[KUNO_GEN_WEIGHTED_WORDS] = {0};
    Call *fn = kind == 2 ? kuno_gen_inverse : kuno_gen_weighted;
    Word total = kind ? TICKETS : TICKETS * d;
    Word cut = -total % total;
    bind(f, KUNO_GEN_WEIGHTED_SIZES, KUNO_GEN_WEIGHTED_PTRS, 0,
         kind == 2 ? inverse : kind ? small : cdf, kind == 2 ? TICKETS : N-1);
    Word cursor = 0, checksum = 0;
    Word start = now();
    for (int i = 0; i < CALLS; ++i) {
        f[0] = total;
        f[1] = cut;
        KunoResult result = fn(f, tape+cursor, CAP-cursor);
        if (result.status != 5 || result.cursor > CAP-cursor || f[KUNO_GEN_WEIGHTED_OUTPUT] >= N) abort();
        cursor += result.cursor;
        checksum += f[KUNO_GEN_WEIGHTED_OUTPUT];
    }
    record(r, name, names[kind], start, CALLS, cursor, checksum);
}

int main(int argc, char **argv) {
    unsigned rounds = argc == 2 ? (unsigned)atoi(argv[1]) : 24;
    _Static_assert(KUNO_GEN_RANKED_WORDS >= KUNO_GEN_SPEC_CDF_WORDS &&
                   KUNO_GEN_RANKED_WORDS >= KUNO_GEN_SPECULATIVE_WORDS, "frame too small");
    _Static_assert(KUNO_GEN_WEIGHTED_WORDS == KUNO_GEN_INVERSE_WORDS &&
                   KUNO_GEN_WEIGHTED_OUTPUT == KUNO_GEN_INVERSE_OUTPUT &&
                   KUNO_GEN_WEIGHTED_PTRS == KUNO_GEN_INVERSE_PTRS &&
                   KUNO_GEN_WEIGHTED_SIZES == KUNO_GEN_INVERSE_SIZES, "different table ABI");
    puts("round,case,variant,ns,words,checksum");
    for (unsigned r = 0; r < rounds; ++r) {
        for (int i = 0; i < CAP; ++i) tape[i] = next();
        // The small independent triple fits in one word. The wide one needs 123 bits.
        for (int wide = 0; wide < 2; ++wide) {
            const char *task = wide ? "spec_wide" : "spec_small";
            unsigned bits = wide ? 55 : 1;
            Word width = UINT64_C(1) << bits;
            for (int i = 0; i < N; ++i) {
                q[i] = i < N/2 ? width : 0;
                p[i] = i < N/2 ? width/2 : (i % 2 ? width-1 : 1);
            }
            setup(r, task, "build_cdf", RECOVERY, 1);
            setup(r, task, "build_rank", RANK, 1);
            unsigned variants = wide ? 4 : 5;
            for (unsigned i = 0; i < variants; ++i)
                spec(r, task, (enum Algo)((i+r) % variants), bits);
        }
        for (int hard = 0; hard < 2; ++hard) {
            Word d = hard ? (UINT64_C(1)<<53)+1 : UINT64_C(1)<<20;
            const char *task = hard ? "weighted_retry" : "weighted_exact";
            const Word weights[] = {0, 2, 5, 9};
            Word sum = 0;
            for (int i = 0; i < N-1; ++i) cdf[i] = (sum += d * weights[i % 4]);
            setup(r, task, "build_scaled", SCALE, d);
            setup(r, task, "build_inverse", DIRECT, d);
            for (unsigned i = 0; i < 3; ++i) weighted(r, task, (i+r) % 3, d);
        }
    }
}
