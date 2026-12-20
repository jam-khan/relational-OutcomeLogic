#pragma once
#include "kuno-transfer.h"

typedef uint64_t Word;
typedef KunoResult Call(Word *frame, const Word *tape, Word count);
extern Call c_debias, c_disk, c_ruin, c_dropout, c_rounding;
extern Call c_reservoir, c_urn, c_walk, c_bootstrap, c_systematic;
