// CPU row-ID producers. The caller supplies the algorithm and workspace from
// Kuno.Subset.select. Both paths use the same generator and draw in the same order.
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <random>
#include <vector>

extern "C" {
#include "kuno-subsets.h"
}

namespace {
using Word = uint64_t;
using Engine = std::mt19937_64;
enum Method { Reservoir, Scan, Bitmap, Partial };
constexpr auto invalid = UINT64_MAX;
constexpr auto entries = {kuno_gen_reservoir, kuno_gen_floyd, kuno_gen_floyd_bits,
                          kuno_gen_partial_shuffle};

void prepare(Method m, Word *a, Word len, Word k) {
    if (m == Partial) std::iota(a, a + len, Word{0});
    if (m == Bitmap) {
        for (Word i = 0; i < 64; ++i) a[k + i] = Word{1} << i;
        std::fill(a + k + 64, a + len, 0);
    }
}

Word generated(Method m, Word n, Word k, Word *a, Word len, Engine &rng) {
    std::vector<Word> tape;
    Word draws = m == Reservoir ? n - k : k;
    tape.reserve(draws);
    for (Word j = 0; j < draws; ++j) tape.push_back(rng());
    for (;;) {
        // Keep the entire prefix and restore the initial array on retry.
        prepare(m, a, len, k);
        Word frame[14] = {m == Partial ? n - k : n};
        frame[6] = len;
        frame[7] = reinterpret_cast<uintptr_t>(a);
        auto result = entries.begin()[m](frame, tape.data(), tape.size());
        if (result.cursor != tape.size()) return invalid;
        if (result.status == KUNO_GEN_RESERVOIR_SAMPLE) return result.cursor;
        if (result.status != KUNO_GEN_RESERVOIR_MORE) return invalid;
        tape.push_back(rng());
    }
}

// Matched direct C++ implementation. Draw on demand and use native bit shifts.
Word direct(Method m, Word n, Word k, Word *a, Word len, Engine &rng) {
    Word used = 0;
    auto draw = [&](Word bound) {
        for (;;) {
            ++used;
            __uint128_t v = __uint128_t(rng()) * bound;
            Word lo = Word(v);
            if (lo >= bound || lo >= (-bound) % bound) return Word(v >> 64);
        }
    };
    if (m == Reservoir) {
        std::iota(a, a + k, Word{0});
        for (Word i = k; i < n; ++i) {
            Word r = draw(i + 1);
            if (r < k) a[r] = i;
        }
    } else if (m == Partial) {
        std::iota(a, a + n, Word{0});
        for (Word i = n - k; i < n; ++i) std::swap(a[i], a[draw(i + 1)]);
    } else {
        Word *bits = a + k;
        if (m == Bitmap) std::fill(bits, a + len, 0);
        for (Word j = 0; j < k; ++j) {
            Word i = n - k + j, r = draw(i + 1);
            if (m == Scan) {
                if (std::find(a, a + j, r) != a + j) r = i;
            } else {
                if (bits[r >> 6] & (Word{1} << (r & 63))) r = i;
                bits[r >> 6] |= Word{1} << (r & 63);
            }
            a[j] = r;
        }
    }
    return used;
}
} // namespace

extern "C" Word draw_ids(int kuno, int method, Word n, Word k, Word seed, Word *out, Word len) {
    if (method < Reservoir || method > Partial || k > n || n > INT64_MAX) return invalid;
    auto m = Method(method);
    Word extra = m == Bitmap ? 65 + n / 64 : m == Partial ? n - k : 0;
    if (len != k + extra) return invalid;
    Engine rng(seed);
    return (kuno ? generated : direct)(m, n, k, out, len, rng);
}
