// Timed loops use the generated entry ABI for both Kuno and C. Build without LTO.
#define _DARWIN_C_SOURCE
#define _GNU_SOURCE
#ifdef KUNO_TRANSFER
#include "../references/transfer.h"
#else
#include "../references/kernels.h"
#endif
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifdef KUNO_TRANSFER
enum Kind { DEBIAS, DISK, RUIN, DROPOUT, ROUNDING, RESERVOIR, URN, WALK, BOOTSTRAP, SYSTEMATIC };
#else
enum Kind { BOUND, PAIR, SHUFFLE, WEIGHTED, SPEC };
#endif
enum Plan { ORIGINAL, TUNED, SEPARATE, REUSE, LAZY };

typedef struct {
    const char *name;
    enum Kind kind;
    Word a, b;
} Work;

#ifndef KUNO_TRANSFER
static const Work workloads[] = {
    {"bound_10", BOUND, 10, 0}, {"bound_hard", BOUND, (UINT64_C(1)<<63)+1, 0},
    {"pair_1000", PAIR, 1000, 999},
    {"pair_hard", PAIR, (UINT64_C(1)<<31)+1, UINT32_MAX},
    {"shuffle_31", SHUFFLE, 31, 0}, {"shuffle_1024", SHUFFLE, 1024, 0},
    {"shuffle_32768", SHUFFLE, 32768, 0},
    {"weighted_8", WEIGHTED, 8, 0}, {"weighted_256", WEIGHTED, 256, 0},
    {"weighted_16384", WEIGHTED, 16384, 0},
    {"spec_8", SPEC, 8, 0}, {"spec_256", SPEC, 256, 0}, {"spec_4096", SPEC, 4096, 0},
};
#endif

typedef struct {
    const char *name;
    Call *call;
    enum Plan plan;
    Word output, sizes, ptrs;
} Variant;

#define VARIANT(name, fn, plan, id) {name, fn, plan, KUNO_GEN_##id##_OUTPUT, \
    KUNO_GEN_##id##_SIZES, KUNO_GEN_##id##_PTRS}
#ifdef KUNO_SEARCH
typedef struct {
    const char *entry;
    enum Kind kind;
    const Variant *variants;
    unsigned count;
} Group;
#include "candidates.h"
#else
#define BOTH(ref, id, opt, oid) \
    VARIANT("kuno", kuno_gen_##ref, ORIGINAL, id), VARIANT("c", c_##ref, ORIGINAL, id), \
    VARIANT("tuned", kuno_gen_##opt, TUNED, oid), VARIANT("hand", c_##opt, TUNED, oid)

#ifdef __aarch64__
extern Call reg_cached_bound, reg_mul_pair, reg_mul_shuffle, reg_inverse;
extern Call reg_spec_cdf, reg_spec_reuse;
#define REG(fn, id) , VARIANT("regs", reg_##fn, TUNED, id)
#define REG_REUSE , VARIANT("regs_reuse", reg_spec_reuse, REUSE, SPEC_REUSE)
#else
#define REG(fn, id)
#define REG_REUSE
#endif

enum { MAX_VARIANTS = 9 };
static const Variant variants[][MAX_VARIANTS] = {
    [BOUND] = {BOTH(gcc_bound, GCC_BOUND, cached_bound, CACHED_BOUND) REG(cached_bound, CACHED_BOUND)},
    [PAIR] = {BOTH(gcc_pair, GCC_PAIR, mul_pair, MUL_PAIR),
              VARIANT("separate", c_separate, SEPARATE, GCC_PAIR) REG(mul_pair, MUL_PAIR)},
    [SHUFFLE] = {BOTH(gcc_shuffle, GCC_SHUFFLE, mul_shuffle, MUL_SHUFFLE),
                 VARIANT("separate", c_single_shuffle, SEPARATE, GCC_SHUFFLE) REG(mul_shuffle, MUL_SHUFFLE)},
    [WEIGHTED] = {BOTH(weighted, WEIGHTED, inverse, INVERSE) REG(inverse, INVERSE)},
    [SPEC] = {BOTH(speculative, SPECULATIVE, spec_cdf, SPEC_CDF),
              VARIANT("reuse", kuno_gen_spec_reuse, REUSE, SPEC_REUSE),
              VARIANT("hand_reuse", c_spec_reuse, REUSE, SPEC_REUSE),
              VARIANT("lazy", c_spec_cdf, LAZY, SPEC_CDF) REG(spec_cdf, SPEC_CDF) REG_REUSE}
};

#endif

enum { CALLS = 131072, MAX_ROWS = 32768, CAP = 4 * CALLS };
static Word tape[CAP], ids[MAX_ROWS], q[MAX_ROWS], table[4 * MAX_ROWS];
#ifndef KUNO_TRANSFER
static Word p[MAX_ROWS];
#endif
static volatile Word sink;

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "measurement aborted: %s\n", message);
        exit(1);
    }
}

static Word nanos(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0, "clock");
    return (Word)t.tv_sec * 1000000000 + (Word)t.tv_nsec;
}

static inline Word mix(Word x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

// Deterministic cost model. A prefilled run uses the one-mix stream.
static void fill(Word seed, Word count, unsigned cost) {
    for (Word i = 0; i < count; ++i) {
        seed += UINT64_C(0x9e3779b97f4a7c15);
        Word x = seed;
        for (unsigned j = 0; j < cost; ++j) x = mix(x);
        tape[i] = x;
    }
}

typedef struct { Word used, hash, elapsed; } Sample;

#ifdef KUNO_TRANSFER
#include "transfer_work.h"
#else
static Word setup(const Work *w, Word rounds) {
    Word n = w->a;
    if (w->kind == WEIGHTED) {
        // Groups of four weights [0, 2, 5, 9], total 4n.
        const Word ends[] = {0, 2, 7, 16};
        for (Word i = 0; i < n; ++i) q[i] = 16 * (i / 4) + ends[i % 4];
    } else if (w->kind == SPEC) {
        // Draft always proposes token zero. Half the decision interval rejects.
        q[0] = 2*n;
        p[0] = n;
        for (Word i = 1; i < n; ++i) {
            q[i] = 0;
            p[i] = 1 + (i == n-1);
        }
    } else if (w->kind != BOUND) {
        return 0;
    }
    Word start = nanos();
    for (Word i = 0; i < rounds; ++i) {
        if (w->kind == WEIGHTED) make_inverse(table, 4*n, q, n-1);
        if (w->kind == SPEC) make_recovery(table, q, p, n);
        if (w->kind == BOUND) table[0] = prepare_threshold(n);
    }
    return nanos() - start;
}

static Sample run(const Work *w, const Variant *v, Word calls, Word limit, Word seed, unsigned cost) {
    Word f[32] = {0}, n = w->a, used = 0, hash = 0;
    if (w->kind == SHUFFLE) {
        for (Word i = 0; i < n; ++i) ids[i] = i;
        f[v->sizes] = n;
        f[v->ptrs] = (uintptr_t)ids;
    } else if (w->kind == WEIGHTED) {
        f[v->sizes] = v->plan == ORIGINAL ? n-1 : 4*n;
        f[v->ptrs] = (uintptr_t)(v->plan == ORIGINAL ? q : table);
        f[0] = 4*n;
        f[1] = -f[0] % f[0];
    } else if (w->kind == SPEC) {
        f[v->sizes] = f[v->sizes + 1] = n;
        f[v->ptrs] = (uintptr_t)q;
        f[v->ptrs + 1] = (uintptr_t)p;
        if (v->plan != ORIGINAL) {
            f[v->sizes + 2] = n;
            f[v->ptrs + 2] = (uintptr_t)table;
        }
    } else {
        f[0] = n;
        f[1] = w->kind == BOUND && v->plan == TUNED ? table[0] : w->b;
    }
#ifdef KUNO_SCRATCH
    // Arguments are caller inputs. Scratch-mode calls can overwrite their
    // frame cells. Refresh the same inputs for every contender, including C.
    const Word arg0 = f[0], arg1 = f[1];
#endif
    Word start = nanos();
    if (cost) fill(seed, limit, cost);
    for (Word k = 0; k < calls; ++k) {
#ifdef KUNO_SCRATCH
        if (w->kind == BOUND || w->kind == PAIR || w->kind == WEIGHTED) {
            f[0] = arg0;
            if (w->kind != BOUND || v->plan == TUNED) f[1] = arg1;
        }
#endif
        if (w->kind == SHUFFLE) f[0] = 1;
        if (w->kind == SPEC) {
            require(used < limit, "decision tape");
            f[0] = 0;
            f[1] = tape[used++] & (2*n - 1);
            if (v->plan != REUSE && (v->plan != LAZY || f[1] >= n)) {
                require(used < limit, "recovery tape");
                f[2] = tape[used++] & (n - 1);
            }
        }
        KunoResult r = v->call(f, tape + used, limit - used);
        require(r.status == 5 || (w->kind == SPEC && r.status == 6), "unexpected exit");
        used += r.cursor;
        Word item = w->kind == SHUFFLE ? ids[0] : f[v->output];
        if (w->kind == PAIR) item += f[v->output + 2] << 32;
        hash = hash * 31 + item + 7*r.status;
    }
    Word elapsed = nanos() - start;
    if (w->kind == SHUFFLE)
        for (Word i = 0; i < n; ++i) hash = hash * 31 + ids[i];
    sink = hash;
    return (Sample){used, hash, elapsed};
}

static Word repetitions(const Work *w) {
    if (w->kind == SHUFFLE) return CALLS / w->a;
    if (w->kind == SPEC && w->a > 64) return (64 * CALLS) / w->a;
    return CALLS;
}

#endif

#ifdef KUNO_SEARCH
// Every variant in a group implements the same entry and uses the same inputs.
static void compare(const Work *w, const Group *g, unsigned rounds, Word start) {
    const Variant *vs = g->variants;
    unsigned count = g->count;
    Word calls = repetitions(w);
    setup(w, 1);
    for (unsigned round = 0; round < rounds; ++round) {
        Word seed = mix(start + round);
        fill(seed, CAP, 1);
        Sample ref = run(w, vs, calls, CAP, seed, 0);
        for (unsigned j = 0; j < count; ++j) {
            unsigned i = (round + ((round / count) % 2 ? count-j : j)) % count;
            Sample s = run(w, vs + i, calls, ref.used, seed, 0);
            require(s.hash == ref.hash && s.used == ref.used, "compiler plan mismatch");
            printf("%s,%s,%s,%u,%u,%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%016" PRIx64 "\n",
                   g->entry, w->name, vs[i].name, round, j, calls, s.used, s.elapsed, s.hash);
        }
    }
}

int main(int argc, char **argv) {
    int rounds = argc == 2 || argc == 3 ? atoi(argv[1]) : 0;
    Word start = argc == 3 ? strtoull(argv[2], NULL, 10) : 80000;
    require(rounds >= 2 && rounds <= 2000, "expected 2 to 2000 rounds");
    puts("entry,workload,plan,round,position,calls,words,elapsed_ns,checksum");
    for (unsigned k = 0; k < sizeof(groups)/sizeof(*groups); ++k)
        for (unsigned i = 0; i < sizeof(workloads)/sizeof(*workloads); ++i)
            if (workloads[i].kind == groups[k].kind)
                compare(workloads + i, groups + k, rounds, start);
    return 0;
}
#else
static void measure(const Work *w, unsigned rounds) {
    const Variant *vs = variants[w->kind];
    unsigned count = 0;
    while (count < MAX_VARIANTS && vs[count].call) ++count;
    Word calls = repetitions(w);
    Word builds = w->kind == BOUND ? CALLS : CALLS / w->a;
    unsigned costs[] = {0, 1, 8};
    for (unsigned round = 0; round < rounds; ++round) {
        Word seed = mix(42000 + round);
        Word setup_ns = setup(w, builds);
        for (unsigned c = 0; c < 3; ++c) {
            unsigned cost = costs[(round + c) % 3];
            // Warm every case on the same prefix. Size the timed refill using
            // the exact word count, including rejected words, for each variant.
            fill(seed, CAP, cost ? cost : 1);
            Sample warm[MAX_VARIANTS];
            for (unsigned i = 0; i < count; ++i) {
                warm[i] = run(w, vs + i, calls, CAP, seed, 0);
                if (vs[i].plan == ORIGINAL || vs[i].plan == TUNED) {
                    require(warm[i].hash == warm[0].hash && warm[i].used == warm[0].used,
                            "per-tape mismatch");
                } else if (vs[i].plan == REUSE) {
                    require(warm[i].hash == warm[4].hash && warm[i].used == calls, "reuse mismatch");
                }
            }
            // Rotate the leading variant, reversing direction every other cycle.
            for (unsigned j = 0; j < count; ++j) {
                unsigned i = (round + ((round / count) % 2 ? count-j : j)) % count;
                Sample s = run(w, vs + i, calls, warm[i].used, seed, cost);
                require(s.used == warm[i].used && s.hash == warm[i].hash, "replay mismatch");
                printf("%s,%u,%u,%u,%s,%" PRIu64 ",%" PRIu64 ",%" PRIu64
                       ",%" PRIu64 ",%" PRIu64 ",%016" PRIx64 "\n",
                       w->name, cost, round, j, vs[i].name, calls, s.used, s.elapsed,
                       setup_ns, builds, s.hash);
            }
        }
    }
}

int main(int argc, char **argv) {
    int rounds = argc == 2 ? atoi(argv[1]) : 16;
    require(rounds >= 1 && rounds <= 1000, "rounds must be between 1 and 1000");
    puts("workload,cost,round,position,variant,calls,words,elapsed_ns,setup_ns,builds,checksum");
    for (unsigned i = 0; i < sizeof(workloads)/sizeof(*workloads); ++i)
        measure(workloads + i, rounds);
    return 0;
}
#endif
