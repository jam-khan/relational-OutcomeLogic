#pragma once
#include <stdint.h>

// Caller-owned permutation for one epoch. Each worker uses the same tape,
// then reads every workers-th row starting at its rank, without padding.
typedef struct {
    uint64_t *ids;
    uint64_t size, next, workers, offset, ready;
} KunoEpoch;

// ids has room for size elements and stays valid until the last batch.
// Returns zero for invalid rank or storage.
int epoch_init(KunoEpoch *e, uint64_t *ids, uint64_t size,
               uint64_t rank, uint64_t workers);

// Advance the permutation using a disjoint buffer. Returns 1 on completion,
// 0 for refill, or -1 on misuse. Advance the input by *used words.
int epoch_feed(KunoEpoch *e, const uint64_t *words, uint64_t count, uint64_t *used);

// Paired division has identical results and can resume epoch_feed or vice versa.
int epoch_feed_rank(KunoEpoch *e, const uint64_t *words, uint64_t count, uint64_t *used);

#ifdef KUNO_EPOCH_COMPARE
// Single draws have a different tape contract. Use this for the entire epoch.
int epoch_feed_single(KunoEpoch *e, const uint64_t *words, uint64_t count, uint64_t *used);
#endif

// Copy at most capacity row indices into a disjoint array. Returns zero
// until ready and after all batches have been read.
uint64_t epoch_batch(KunoEpoch *e, uint64_t *out, uint64_t capacity);
