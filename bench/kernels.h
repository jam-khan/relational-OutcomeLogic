#pragma once
#include "kuno-ports.h"

typedef uint64_t Word;
typedef KunoResult Call(Word *frame, const Word *tape, Word count);

extern Call c_gcc_bound, c_cached_bound, c_gcc_pair, c_mul_pair;
extern Call c_gcc_shuffle, c_mul_shuffle, c_weighted, c_inverse;
extern Call c_speculative, c_spec_cdf, c_spec_reuse;
extern Call c_separate, c_single_shuffle;

Word prepare_threshold(Word n);
void make_inverse(Word *out, Word total, const Word *prefix, Word size);
void make_recovery(Word *out, const Word *q, const Word *p, Word size);
