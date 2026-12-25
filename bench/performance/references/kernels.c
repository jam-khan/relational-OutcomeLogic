// Independent C implementations under the generated ABI. Keep them out of
// the timing driver's translation unit so Clang cannot fold repeated calls.
#include "kernels.h"

typedef __uint128_t Wide;
typedef struct { const Word *words; Word count, cursor; } Tape;

Word prepare_threshold(Word n) { return -n % n; }

static inline Word *array(const Word *frame, Word pos) {
    return (Word *)(uintptr_t)frame[pos];
}

static inline int draw(Tape *t, Word n, int cached, Word cutoff, Word *x) {
    while (t->cursor < t->count) {
        Wide z = (Wide)t->words[t->cursor++] * n;
        if (!cached && (Word)z < n) {
            cutoff = -n % n;
            cached = 1;
        }
        if ((Word)z >= cutoff) {
            *x = z >> 64;
            return 1;
        }
    }
    return 0;
}

static inline KunoResult bounded(Word *f, const Word *w, Word len, int cached) {
    if (!f[0]) return (KunoResult){6, 0};
    Tape t = {w, len, 0};
    int ok = draw(&t, f[0], cached, cached ? f[1] : 0, f + KUNO_GEN_GCC_BOUND_OUTPUT);
    return (KunoResult){ok ? 5 : 7, t.cursor};
}

KunoResult c_gcc_bound(Word *f, const Word *w, Word len) { return bounded(f, w, len, 0); }
KunoResult c_cached_bound(Word *f, const Word *w, Word len) { return bounded(f, w, len, 1); }

enum { RANK, PRODUCTS, SINGLE };

static inline int pair(Tape *t, Word a, Word b, int mode, Word *x, Word *y) {
    if (mode == SINGLE)
        return draw(t, a, 0, 0, x) && draw(t, b, 0, 0, y);
    Word n = a * b;
    if (mode == RANK) {
        Word z;
        if (!draw(t, n, 0, 0, &z)) return 0;
        *x = z / b;
        *y = z % b;
        return 1;
    }
    Word cutoff = 0;
    while (t->cursor < t->count) {
        Wide first = (Wide)t->words[t->cursor++] * a;
        Wide second = (Wide)(Word)first * b;
        if ((Word)second < n && !cutoff) cutoff = -n % n;
        if ((Word)second >= cutoff) {
            *x = first >> 64;
            *y = second >> 64;
            return 1;
        }
    }
    return 0;
}

static inline KunoResult paired(Word *f, const Word *w, Word len, int mode) {
    Wide n = (Wide)f[0] * f[1];
    if (!n || n > UINT64_MAX) return (KunoResult){6, 0};
    Tape t = {w, len, 0};
    Word x, y;
    if (!pair(&t, f[0], f[1], mode, &x, &y)) return (KunoResult){7, t.cursor};
    f[KUNO_GEN_GCC_PAIR_OUTPUT] = x;
    f[KUNO_GEN_GCC_PAIR_OUTPUT + 2] = y;
    return (KunoResult){5, t.cursor};
}

KunoResult c_gcc_pair(Word *f, const Word *w, Word n) { return paired(f, w, n, RANK); }
KunoResult c_mul_pair(Word *f, const Word *w, Word n) { return paired(f, w, n, PRODUCTS); }
KunoResult c_separate(Word *f, const Word *w, Word n) { return paired(f, w, n, SINGLE); }

static inline void swap(Word *a, Word i, Word j) {
    Word tmp = a[i];
    a[i] = a[j];
    a[j] = tmp;
}

// Specialize all three paths so symbol sizes include the shuffle body.
static inline __attribute__((always_inline)) KunoResult shuffle(Word *f, const Word *w, Word len, int mode) {
    Word *a = array(f, KUNO_GEN_GCC_SHUFFLE_PTRS);
    Word i = f[0], n = f[KUNO_GEN_GCC_SHUFFLE_SIZES];
    Tape t = {w, len, 0};
    Word x, y;
    while (i < n && (mode == SINGLE || n > UINT32_MAX || ((n - i) & 1))) {
        if (!draw(&t, i + 1, 0, 0, &x)) goto empty;
        swap(a, i++, x);
    }
    while (i < n) {
        if (!pair(&t, i + 1, i + 2, mode, &x, &y)) goto empty;
        swap(a, i++, x);
        swap(a, i++, y);
    }
    return (KunoResult){5, t.cursor};
empty:
    f[KUNO_GEN_GCC_SHUFFLE_OUTPUT] = i;
    return (KunoResult){6, t.cursor};
}

KunoResult c_gcc_shuffle(Word *f, const Word *w, Word n) { return shuffle(f, w, n, RANK); }
KunoResult c_mul_shuffle(Word *f, const Word *w, Word n) { return shuffle(f, w, n, PRODUCTS); }
KunoResult c_single_shuffle(Word *f, const Word *w, Word n) { return shuffle(f, w, n, SINGLE); }

static inline Word upper(const Word *ends, Word n, Word ticket) {
    Word lo = 0;
    while (lo < n) {
        Word mid = lo + ((n - lo) >> 1);
        if (ends[mid] > ticket) n = mid;
        else lo = mid + 1;
    }
    return lo;
}

void make_inverse(Word *out, Word total, const Word *prefix, Word size) {
    for (Word i = 0, x = 0; i < total; ++i) {
        while (x < size && prefix[x] <= i) ++x;
        out[i] = x;
    }
}

static inline KunoResult weighted(Word *f, const Word *w, Word len, int direct) {
    Tape t = {w, len, 0};
    Word x;
    if (!draw(&t, f[0], 1, f[1], &x)) return (KunoResult){6, t.cursor};
    Word *a = array(f, KUNO_GEN_WEIGHTED_PTRS), n = f[KUNO_GEN_WEIGHTED_SIZES];
    if (direct && x >= n) return (KunoResult){3, t.cursor};
    f[KUNO_GEN_WEIGHTED_OUTPUT] = direct ? a[x] : upper(a, n, x);
    return (KunoResult){5, t.cursor};
}

KunoResult c_weighted(Word *f, const Word *w, Word n) { return weighted(f, w, n, 0); }
KunoResult c_inverse(Word *f, const Word *w, Word n) { return weighted(f, w, n, 1); }

void make_recovery(Word *out, const Word *q, const Word *p, Word size) {
    Word total = 0;
    for (Word i = 0; i < size; ++i) {
        if (p[i] > q[i]) total += p[i] - q[i];
        out[i] = total;
    }
}

static inline KunoResult spec(Word *f, int indexed, int reuse) {
    Word ptr = indexed ? KUNO_GEN_SPEC_CDF_PTRS : KUNO_GEN_SPECULATIVE_PTRS;
    Word pos = indexed ? KUNO_GEN_SPEC_CDF_OUTPUT : KUNO_GEN_SPECULATIVE_OUTPUT;
    Word x = f[0], u = f[1], n = f[indexed ? KUNO_GEN_SPEC_CDF_SIZES : KUNO_GEN_SPECULATIVE_SIZES];
    const Word *q = array(f, ptr), *p = array(f, ptr + 1);
    if (x >= n) return (KunoResult){3, 0};
    if (u >= q[x]) return (KunoResult){7, 0};
    if (u < p[x]) {
        f[pos] = x;
        return (KunoResult){5, 0};
    }
    Word v = reuse ? u - p[x] : f[2];
    if (indexed) {
        const Word *r = array(f, ptr + 2);
        if (reuse && q[x] - p[x] != r[n - 1]) return (KunoResult){7, 0};
        Word y = upper(r, n, v);
        if (y == n) return (KunoResult){7, 0};
        f[pos] = y;
        return (KunoResult){6, 0};
    }
    for (Word i = 0; i < n; ++i) {
        if (p[i] <= q[i]) continue;
        Word delta = p[i] - q[i];
        if (v < delta) {
            f[pos] = i;
            return (KunoResult){6, 0};
        }
        v -= delta;
    }
    return (KunoResult){7, 0};
}

KunoResult c_speculative(Word *f, const Word *w, Word n) { return spec(f, 0, 0); }
KunoResult c_spec_cdf(Word *f, const Word *w, Word n) { return spec(f, 1, 0); }
KunoResult c_spec_reuse(Word *f, const Word *w, Word n) { return spec(f, 1, 1); }
