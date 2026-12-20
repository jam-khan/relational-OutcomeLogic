// Independent implementations of the ten transfer workloads. Only the public
// exit record and buffers are observable. The Lean header fixes the ABI.
#include "transfer.h"

#define OUT(id) f[KUNO_GEN_##id##_OUTPUT]
#define FIELD(id, i) f[KUNO_GEN_##id##_OUTPUT + 2 * (i)]
#define SIZE(id, i) f[KUNO_GEN_##id##_SIZES + (i)]
#define DATA(id, i) ((Word *)(uintptr_t)f[KUNO_GEN_##id##_PTRS + (i)])
#define EXIT(id, tag, used) ((KunoResult){KUNO_GEN_##id##_##tag, used})

typedef struct { const Word *words; Word count, used; } Input;

// Unbiased multiply-high reduction. Compute the threshold on the slow path
// for changing bounds, and reuse it across the whole bootstrap sample.
static inline int draw(Input *in, Word n, int prepared, Word cutoff, Word *value) {
    while (in->used < in->count) {
        __uint128_t z = (__uint128_t)in->words[in->used++] * n;
        if (!prepared && (Word)z < n) {
            cutoff = -n % n;
            prepared = 1;
        }
        if ((Word)z >= cutoff) {
            *value = z >> 64;
            return 1;
        }
    }
    return 0;
}

KunoResult c_debias(Word *f, const Word *t, Word count) {
    Word i = 0, threshold = f[0];
    while (count - i >= 2) {
        int a = t[i] < threshold, b = t[i+1] < threshold;
        i += 2;
        if (a != b) {
            OUT(DEBIAS) = a;
            return EXIT(DEBIAS, SAMPLE, i);
        }
    }
    if (i == count) return EXIT(DEBIAS, MORE, i);
    OUT(DEBIAS) = t[i];
    return EXIT(DEBIAS, SECOND, count);
}

KunoResult c_disk(Word *f, const Word *t, Word count) {
    for (Word i = 0; i < count; ++i) {
        Word x = t[i] & INT32_MAX, y = (t[i] >> 32) & INT32_MAX;
        if (x*x + y*y < (UINT64_C(1) << 62)) {
            OUT(DISK) = x;
            FIELD(DISK, 1) = y;
            return EXIT(DISK, POINT, i+1);
        }
    }
    return EXIT(DISK, MORE, count);
}

KunoResult c_ruin(Word *f, const Word *t, Word count) {
    Word x = f[0], ceiling = f[1], steps = f[2], i = 0;
    if (x > ceiling) return EXIT(RUIN, INVALID, 0);
    while (x && x < ceiling && i < steps) {
        if (i == count) {
            OUT(RUIN) = x;
            FIELD(RUIN, 1) = steps - i;
            return EXIT(RUIN, MORE, i);
        }
        x = (t[i++] & 1) ? x+1 : x-1;
    }
    OUT(RUIN) = x;
    return EXIT(RUIN, SAMPLE, i);
}

KunoResult c_dropout(Word *f, const Word *t, Word count) {
    Word n = SIZE(DROPOUT, 0), *ids = DATA(DROPOUT, 0), keep = f[0], j = 0;
    Word used = n < count ? n : count;
    for (Word i = 0; i < used; ++i)
        if (t[i] < keep) ids[j++] = i;
    if (used < n) {
        OUT(DROPOUT) = used;
        FIELD(DROPOUT, 1) = j;
        return EXIT(DROPOUT, MORE, used);
    }
    OUT(DROPOUT) = j;
    return EXIT(DROPOUT, SAMPLE, used);
}

KunoResult c_rounding(Word *f, const Word *t, Word count) {
    Word n = SIZE(ROUNDING, 0), *out = DATA(ROUNDING, 1);
    const Word *in = DATA(ROUNDING, 0);
    if (SIZE(ROUNDING, 1) < n) return EXIT(ROUNDING, INVALID, 0);
    Word used = n < count ? n : count;
    for (Word i = 0; i < used; ++i) {
        Word x = in[i];
        out[i] = (x >> 32) + ((t[i] >> 32) < (uint32_t)x);
    }
    OUT(ROUNDING) = used;
    return used < n ? EXIT(ROUNDING, MORE, used) : EXIT(ROUNDING, SAMPLE, used);
}

KunoResult c_reservoir(Word *f, const Word *t, Word count) {
    Word n = f[0], k = SIZE(RESERVOIR, 0), *ids = DATA(RESERVOIR, 0);
    if (k > n) return EXIT(RESERVOIR, INVALID, 0);
    Input in = {t, count, 0};
    for (Word i = 0; i < k; ++i) ids[i] = i;
    for (Word i = k; i < n; ++i) {
        Word j;
        if (!draw(&in, i+1, 0, 0, &j)) {
            OUT(RESERVOIR) = i;
            return EXIT(RESERVOIR, MORE, in.used);
        }
        if (j < k) ids[j] = i;
    }
    OUT(RESERVOIR) = n;
    return EXIT(RESERVOIR, SAMPLE, in.used);
}

KunoResult c_urn(Word *f, const Word *t, Word count) {
    Word n = f[0], red = f[1], left = f[2], hits = 0;
    if (red > n || left > n) return EXIT(URN, INVALID, 0);
    Input in = {t, count, 0};
    while (left) {
        Word ticket;
        if (!draw(&in, n, 0, 0, &ticket)) {
            OUT(URN) = n;
            FIELD(URN, 1) = red;
            FIELD(URN, 2) = left;
            FIELD(URN, 3) = hits;
            return EXIT(URN, MORE, in.used);
        }
        Word hit = ticket < red;
        hits += hit;
        red -= hit;
        --n;
        --left;
    }
    OUT(URN) = hits;
    return EXIT(URN, SAMPLE, in.used);
}

KunoResult c_walk(Word *f, const Word *t, Word count) {
    Word v = f[0], steps = f[1], rows = SIZE(WALK, 0), m = SIZE(WALK, 1);
    const Word *start = DATA(WALK, 0), *edge = DATA(WALK, 1);
    Input in = {t, count, 0};
    while (steps) {
        if (v >= rows || v+1 >= rows) return (KunoResult){3, in.used};
        Word a = start[v], b = start[v+1], j;
        if (a == b) break;
        if (a > b || b > m) return EXIT(WALK, INVALID, in.used);
        if (!draw(&in, b-a, 0, 0, &j)) {
            OUT(WALK) = v;
            FIELD(WALK, 1) = steps;
            return EXIT(WALK, MORE, in.used);
        }
        v = edge[a+j];
        --steps;
    }
    OUT(WALK) = v;
    return EXIT(WALK, SAMPLE, in.used);
}

KunoResult c_bootstrap(Word *f, const Word *t, Word count) {
    Word left = f[0], n = SIZE(BOOTSTRAP, 0), sum = 0;
    const Word *data = DATA(BOOTSTRAP, 0);
    if (!n) return EXIT(BOOTSTRAP, INVALID, 0);
    Input in = {t, count, 0};
    Word cutoff = -n % n;
    while (left) {
        Word j;
        if (!draw(&in, n, 1, cutoff, &j)) {
            OUT(BOOTSTRAP) = left;
            FIELD(BOOTSTRAP, 1) = sum;
            return EXIT(BOOTSTRAP, MORE, in.used);
        }
        sum += data[j];
        --left;
    }
    OUT(BOOTSTRAP) = sum;
    return EXIT(BOOTSTRAP, SAMPLE, in.used);
}

KunoResult c_systematic(Word *f, const Word *t, Word count) {
    Word step = f[0], n = SIZE(SYSTEMATIC, 0), k = SIZE(SYSTEMATIC, 1), rank;
    const Word *cdf = DATA(SYSTEMATIC, 0);
    Word *parents = DATA(SYSTEMATIC, 1);
    if (!step) return EXIT(SYSTEMATIC, INVALID, 0);
    Input in = {t, count, 0};
    if (!draw(&in, step, 0, 0, &rank)) return EXIT(SYSTEMATIC, MORE, in.used);
    Word j = 0;
    for (Word i = 0; i < n && j < k; ++i) {
        while (j < k && rank < cdf[i]) {
            parents[j++] = i;
            rank += step;
        }
    }
    if (j < k) return EXIT(SYSTEMATIC, INVALID, in.used);
    OUT(SYSTEMATIC) = j;
    return EXIT(SYSTEMATIC, SAMPLE, in.used);
}
