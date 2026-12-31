// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): DirectPageStore Lock-Free Slice
// Detach, Remote Free-List Push/Exchange & Signed `abandonedLive` Reclamation
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/shared/DirectMemory.c
//     - `directFreeSmall()` remote path:
//         CAS loop on `remoteFreeList` (`release`/`acquire`), switching to
//         `atomic_fetch_sub(&abandonedLive, 1, acq_rel)` upon observing
//         `DIRECT_REMOTE_ABANDONED`, releasing the slice on exact `prev == 1`.
//     - `directDetachSmallSlice()`:
//         `atomic_exchange(&remoteFreeList, DIRECT_REMOTE_ABANDONED, acq_rel)`,
//         harvesting pushed nodes (`harvested`), computing `remaining = 2 -
//         harvested`, and if `remaining > 0`, `atomic_fetch_add(&abandonedLive,
//         remaining, acq_rel)`, releasing on exact `prev + remaining == 0`.
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. Exact-once slice reclamation (`releaseCount == 1`) across ALL
//      interleavings of Owner detach vs 2 concurrent Remote Freers (zero leak,
//      zero double-release, zero lost nodes, zero payload data race).
//   2. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): omits the `prev + remaining
//      == 0` owner release check (assuming remote freers always run after
//      `fetch_add`); GenMC MUST synthesize the pre-add decrement trace where
//      `releaseCount == 0` (slice leak) under BOTH `--rc11` and `--arm8`.
// =============================================================================

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#define DIRECT_REMOTE_ABANDONED ((void *)(uintptr_t)1U)

typedef struct SlotNode {
    void *next;
    int payload;
} SlotNode;

static SlotNode slotA;
static SlotNode slotB;

static _Atomic(void *) remoteFreeList = NULL;
static _Atomic(int32_t) abandonedLive = 0;
static _Atomic(int) releaseCount = 0;
static _Atomic(int) sliceReused = 0;

static void releaseSlice(void) {
    // Verify all user payload writes happened-before slice release (no race).
    assert(slotA.payload == 11);
    assert(slotB.payload == 22);
    atomic_fetch_add_explicit(&releaseCount, 1, memory_order_acq_rel);
    atomic_store_explicit(&sliceReused, 1, memory_order_release);
}

static void remoteFreeSlot(SlotNode *node, int tag) {
    // Mutator finishes writing its slot before freeing it.
    node->payload = tag;
    void *cur = atomic_load_explicit(&remoteFreeList, memory_order_acquire);
    for (;;) {
        if (cur == DIRECT_REMOTE_ABANDONED) {
            int32_t prev = atomic_fetch_sub_explicit(&abandonedLive, 1,
                                                     memory_order_acq_rel);
            if (prev == 1) {
                releaseSlice();
            }
            return;
        }
        node->next = cur;
        if (atomic_compare_exchange_strong_explicit(
                &remoteFreeList, &cur, (void *)node, memory_order_release,
                memory_order_acquire)) {
            return;
        }
    }
}

static void *remoteFreer1(void *arg) {
    (void)arg;
    remoteFreeSlot(&slotA, 11);
    return NULL;
}

static void *remoteFreer2(void *arg) {
    (void)arg;
    remoteFreeSlot(&slotB, 22);
    return NULL;
}

static void *ownerDetachThread(void *arg) {
    (void)arg;
    void *remote = atomic_exchange_explicit(
        &remoteFreeList, DIRECT_REMOTE_ABANDONED, memory_order_acq_rel);
    uint32_t harvested = 0U;
    while (remote != NULL && remote != DIRECT_REMOTE_ABANDONED) {
        SlotNode *n = (SlotNode *)remote;
        assert(n->payload == 11 || n->payload == 22);
        harvested++;
        remote = n->next;
    }
    uint32_t remaining = 2U - harvested;
    if (remaining == 0U) {
        releaseSlice();
        return NULL;
    }
    int32_t prev = atomic_fetch_add_explicit(&abandonedLive, (int32_t)remaining,
                                             memory_order_acq_rel);
#ifndef HELIX_GENMC_BROKEN_MODEL
    if (prev + (int32_t)remaining == 0) {
        releaseSlice();
    }
#else
    (void)prev;
#endif
    return NULL;
}

int main(void) {
    pthread_t tOwner, tF1, tF2;
    pthread_create(&tOwner, NULL, ownerDetachThread, NULL);
    pthread_create(&tF1, NULL, remoteFreer1, NULL);
    pthread_create(&tF2, NULL, remoteFreer2, NULL);
    pthread_join(tOwner, NULL);
    pthread_join(tF1, NULL);
    pthread_join(tF2, NULL);

    assert(atomic_load_explicit(&releaseCount, memory_order_acquire) == 1);
    assert(atomic_load_explicit(&sliceReused, memory_order_acquire) == 1);
    assert(atomic_load_explicit(&abandonedLive, memory_order_acquire) == 0);
    return 0;
}
