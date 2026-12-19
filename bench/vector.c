/* Fixed-rate probe. One block consumes two 64-bit words and writes four
   uniform 32-bit samples, each zero-extended to one 64-bit cell. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t Word;
typedef void (*Kernel)(const Word *, Word *, size_t);

#if defined(__x86_64__)
extern void kuno_unpack_pairs(const Word *, Word *, size_t);
#define VECTOR "kraken_avx"
#elif defined(__aarch64__)
#include <arm_neon.h>
/* Measurement proxy for the two unpack operations, outside the Lean proof. */
static void kuno_unpack_pairs(const Word *src, Word *dst, size_t blocks) {
    for (size_t i = 0; i < blocks; ++i) {
        uint32x4_t v = vreinterpretq_u32_u64(vld1q_u64(src + 2*i));
        vst1q_u64(dst + 4*i, vmovl_u32(vget_low_u32(v)));
        vst1q_u64(dst + 4*i + 2, vmovl_high_u32(v));
    }
}
#define VECTOR "neon_proxy"
#endif

static void scalar(const Word *restrict src, Word *restrict dst, size_t blocks) {
#pragma clang loop vectorize(disable) interleave(disable)
    for (size_t i = 0; i < 2*blocks; ++i) {
        dst[2*i] = (uint32_t)src[i];
        dst[2*i+1] = src[i] >> 32;
    }
}

static void optimized(const Word *restrict src, Word *restrict dst, size_t blocks) {
    for (size_t i = 0; i < 2*blocks; ++i) {
        dst[2*i] = (uint32_t)src[i];
        dst[2*i+1] = src[i] >> 32;
    }
}

static Word nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (Word)t.tv_sec * 1000000000 + t.tv_nsec;
}

enum { MAX_BLOCKS = 32768 };
static Word input[2*MAX_BLOCKS], out[4*MAX_BLOCKS+2], expected[4*MAX_BLOCKS+2];
static Kernel volatile kernels[] = {scalar, optimized, kuno_unpack_pairs};
static const char *names[] = {"scalar", "clang", VECTOR};

int main(int argc, char **argv) {
    int check = argc == 2 && !strcmp(argv[1], "--check");
    if (argc != 1 && !check) return 2;
#if defined(__x86_64__)
    if (!__builtin_cpu_supports("avx")) {
        fputs("Skipping vector probe on a CPU without AVX\n", stderr);
        return 0;
    }
#endif
    const size_t sizes[] = {0, 1, 3, 32, 1024, MAX_BLOCKS};
    if (!check) puts("blocks,round,implementation,calls,elapsed_ns");
    for (unsigned r = 0; r < (check ? 1 : 32); ++r) {
        Word x = r + 1;
        for (size_t i = 0; i < 2*MAX_BLOCKS; ++i) {
            x = x * UINT64_C(6364136223846793005) + 1;
            input[i] = x;
        }
        for (size_t j = 0; j < sizeof sizes / sizeof *sizes; ++j) {
            size_t n = sizes[j], calls = check || !n ? 1 : (1u << 18) / n;
            memset(expected, 0x5a, sizeof expected);
            scalar(input, expected + 1, n);
            for (unsigned k = 0; k < 3; ++k) {
                unsigned i = (k + r) % 3;
                memset(out, 0x5a, sizeof out);
                Word start = nanos();
                for (size_t rep = 0; rep < calls; ++rep) kernels[i](input, out + 1, n);
                Word elapsed = nanos() - start;
                if (memcmp(expected, out, sizeof out)) {
                    fprintf(stderr, "output mismatch for %s at %zu blocks\n", names[i], n);
                    return 1;
                }
                if (!check && n) printf("%zu,%u,%s,%zu,%" PRIu64 "\n",
                                        n, r, names[i], calls, elapsed);
            }
        }
    }
    return 0;
}
