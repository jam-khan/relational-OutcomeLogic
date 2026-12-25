// Generate one complete permutation in caller-owned storage. Both paths use
// the same stream and paired Fisher-Yates swaps, including rejected words.
#include <algorithm>
#include <cstdint>
#include <random>

extern "C" {
#include "epoch.h"
}

using Word = uint64_t;
using Wide = __uint128_t;

static Word direct(Word *ids, Word n, std::mt19937_64 &rng) {
    Word used = 0;
    for (Word i = 1; i < n;) {
        const bool pair = (n - i) % 2 == 0;
        const Word a = i + 1, b = pair ? i + 2 : 1, bound = a * b;
        const Wide first = Wide(rng()) * a;
        const Wide second = Wide(Word(first)) * b;
        ++used;
        if (Word(second) < bound && Word(second) < (-bound) % bound) continue;
        std::swap(ids[i], ids[first >> 64]);
        if (pair) std::swap(ids[i + 1], ids[second >> 64]);
        i += pair ? 2 : 1;
    }
    return used;
}

extern "C" Word draw_epoch(Word *ids, Word n, Word seed, int cpp) {
    KunoEpoch epoch;
    if (n >= (Word{1} << 32) || !epoch_init(&epoch, ids, n, 0, 1)) return UINT64_MAX;
    std::mt19937_64 rng(seed);
    if (cpp) return direct(ids, n, rng);

    Word tape[1024], consumed = 0;
    while (!epoch.ready) {
        const Word swaps = n - std::min(n, epoch.next);
        const Word count = std::min<Word>(1024, (swaps + 1) / 2);
        for (Word j = 0; j < count; ++j) tape[j] = rng();
        Word used = 0;
        if (epoch_feed(&epoch, tape, count, &used) < 0 || used != count ||
            (!used && !epoch.ready)) return UINT64_MAX;
        consumed += used;
    }
    return consumed;
}
