#include "epoch.h"
#ifdef KUNO_EPOCH_COMPARE
#include "kuno-epochs.h"
#else
#include "kuno-ports.h"
#endif

// The entries share their caller-visible layout. Only private space can differ.
#define SAME_LAYOUT(k) \
    _Static_assert(k##_WORDS <= KUNO_GEN_GCC_SHUFFLE_WORDS && \
                   k##_SIZES == KUNO_GEN_GCC_SHUFFLE_SIZES && \
                   k##_PTRS == KUNO_GEN_GCC_SHUFFLE_PTRS && \
                   k##_OUTPUT == KUNO_GEN_GCC_SHUFFLE_OUTPUT && \
                   k##_NEXT == KUNO_GEN_GCC_SHUFFLE_NEXT && \
                   k##_COMPLETE == KUNO_GEN_GCC_SHUFFLE_COMPLETE, "shuffle ABI mismatch")
SAME_LAYOUT(KUNO_GEN_MUL_SHUFFLE);
#ifdef KUNO_EPOCH_COMPARE
SAME_LAYOUT(KUNO_GEN_SINGLE_SHUFFLE);
#endif

typedef KunoResult (*Shuffle)(uint64_t *, const uint64_t *, uint64_t);

int epoch_init(KunoEpoch *e, uint64_t *ids, uint64_t size,
               uint64_t rank, uint64_t workers) {
    if (!e || rank >= workers || (size && !ids) || size > UINT64_MAX / sizeof(*ids))
        return 0;
    *e = (KunoEpoch){ids, size, 1, workers, rank, 0};
    for (uint64_t i = 0; i < size; ++i)
        ids[i] = i;
    return 1;
}

static int feed(Shuffle shuffle, KunoEpoch *e, const uint64_t *words,
                uint64_t count, uint64_t *used) {
    if (!e || !used || (count && !words) || e->ready)
        return -1;
    uint64_t frame[KUNO_GEN_GCC_SHUFFLE_WORDS] = {0};
    frame[0] = e->next;
    frame[KUNO_GEN_GCC_SHUFFLE_SIZES] = e->size;
    frame[KUNO_GEN_GCC_SHUFFLE_PTRS] = (uintptr_t)e->ids;
    KunoResult r = shuffle(frame, words, count);
    *used = r.cursor;
    if (r.status == KUNO_GEN_GCC_SHUFFLE_NEXT) {
        e->next = frame[KUNO_GEN_GCC_SHUFFLE_OUTPUT];
        return 0;
    }
    if (r.status != KUNO_GEN_GCC_SHUFFLE_COMPLETE)
        return -1;
    e->ready = 1;
    return 1;
}

int epoch_feed(KunoEpoch *e, const uint64_t *words, uint64_t count, uint64_t *used) {
    return feed(kuno_gen_mul_shuffle, e, words, count, used);
}

int epoch_feed_rank(KunoEpoch *e, const uint64_t *words, uint64_t count, uint64_t *used) {
    return feed(kuno_gen_gcc_shuffle, e, words, count, used);
}

#ifdef KUNO_EPOCH_COMPARE
int epoch_feed_single(KunoEpoch *e, const uint64_t *words, uint64_t count, uint64_t *used) {
    return feed(kuno_gen_single_shuffle, e, words, count, used);
}
#endif

uint64_t epoch_batch(KunoEpoch *e, uint64_t *out, uint64_t capacity) {
    if (!e || !out || !e->ready)
        return 0;
    uint64_t n = 0;
    while (n < capacity && e->offset < e->size) {
        out[n++] = e->ids[e->offset];
        // Saturate on the final row, even for an extreme worker count.
        if (e->workers >= e->size - e->offset)
            e->offset = e->size;
        else
            e->offset += e->workers;
    }
    return n;
}
