/* No libc is linked. The actual shuffle and choose functions come from GSL. */
#include <gsl/gsl_rng.h>
#include <gsl/gsl_randist.h>
#include <stdint.h>

typedef struct { const uint64_t *base; size_t len, pos; } Tape;

static unsigned long next(void *state) {
    Tape *t = state;
    if (t->pos >= t->len) __builtin_trap();
    return t->base[t->pos++];
}
static double unit(void *state) { return (next(state) >> 11) * 0x1p-53; }
static const gsl_rng_type kind = {"tape", UINT64_MAX, 0, 0, NULL, next, unit};

void c_shuffle(Tape *t, uint64_t *rows, size_t n) {
    gsl_rng r = {&kind, t};
    gsl_ran_shuffle(&r, rows, n, sizeof(*rows));
}

int c_choose(Tape *t, uint64_t *out, size_t n, size_t k, uint64_t *rows) {
    gsl_rng r = {&kind, t};
    return gsl_ran_choose(&r, out, k, rows, n, sizeof(*rows));
}

void gsl_error(const char *reason, const char *file, int line, int code) {
    __builtin_trap();
}

/* Satisfy alloc's fallback paths in the freestanding Rust image. */
void *memmove(void *dst, const void *src, size_t n) {
    unsigned char *d = dst;
    const unsigned char *s = src;
    if ((uintptr_t)d < (uintptr_t)s) {
        for (size_t i = 0; i < n; ++i) d[i] = s[i];
    } else {
        while (n) { --n; d[n] = s[n]; }
    }
    return dst;
}
void *memcpy(void *dst, const void *src, size_t n) {
    return memmove(dst, src, n);
}
