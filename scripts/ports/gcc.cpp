// Compile against the pinned libstdc++ headers. Use a finite generator so a
// failed read stops before any subsequent swap. No C++ exception runtime is
// needed in the freestanding test image. All live objects are trivial.
#include <algorithm>

using Word = __UINT64_TYPE__;
static_assert(sizeof(Word) == 8 && sizeof(void*) == 8);
static_assert(_GLIBCXX_RELEASE == 14);

struct Tape {
    using result_type = Word;
    const Word *input;
    Word count;
    Word *cursor;
    void **eof;

    static constexpr Word min() { return 0; }
    static constexpr Word max() { return ~Word(0); }
    Word operator()() {
        if (*cursor == count)
            __builtin_longjmp(eof, 1);
        return input[(*cursor)++];
    }
};

// data contains [n], [a,b] or the mutable array. result contains the
// completion flag, cursor, and up to two output values.
extern "C" void gcc_call(Word kind, Word *data, Word size, const Word *input,
                         Word count, Word *result) {
    void *eof[5];
    result[0] = result[1] = 0;
    Tape tape{input, count, result + 1, eof};
    if (__builtin_setjmp(eof))
        return;

    if (kind == 0) {
        result[2] = std::uniform_int_distribution<Word>(0, data[0] - 1)(tape);
    } else if (kind == 1) {
        auto pair = std::__gen_two_uniform_ints(data[0], data[1], tape);
        result[2] = pair.first;
        result[3] = pair.second;
    } else {
        std::shuffle(data, data + size, tape);
    }
    result[0] = 1;
}
