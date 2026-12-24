// =============================================================================
// Helix GC Layer 6 (GenMC RC11/ARMv8 DPOR): ActiveRegionPool TLAB CAS & Bitmaps
// =============================================================================
// Mirrors exact C11 atomic memory orders from:
//   nativelib/src/main/resources/scala-native/gc/helix/HelixAlloc.c
//     - refillBufferFromRegion()         (r->top acq_rel CAS + allocBitmap OR)
//     - allocFromBufferOrNewRegionEx()   (pool->slots[] acq_rel CAS publish)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeap.c
//     - helix_allocRegionForPoolModeEx() (regionLock + state/bitmap
//     publication)
//   nativelib/src/main/resources/scala-native/gc/helix/HelixHeapInternal.h
//     - helixUpdateRegionBitmaps()       (youngRegionBitmap acq_rel OR)
//
// Proves under exhaustive RC11 & ARMv8 weak-memory DPOR:
//   1. Two concurrent mutators racing on `poolSlot[0]` (`r->top` CAS + region
//      exhaustion swap into a fresh region under `regionLock`) NEVER claim
//      overlapping granule slots (non-atomic payload writes remain race-free).
//   2. Every claimed slice has its anchor bit set in `allocBitmap`.
//   3. Any observer reading `poolSlot[0]` (`acquire`) after publication ALWAYS
//      observes BOTH `regionState[id] == REGION_YOUNG` AND the corresponding
//      bit set in `youngRegionBitmap` (so Init-Young STW never misses a Young
//      region).
//   4. Self-test (`-DHELIX_GENMC_BROKEN_MODEL=1`): publishes `poolSlot[0]`
//      BEFORE setting `youngRegionBitmap` -> observer catches missing bitmap
//      bit under BOTH RC11 & ARMv8!
// =============================================================================

#undef NDEBUG
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

#define NUM_REGIONS 2U
#define GRANULES_PER_REGION 2U
#define SLOT_NONE 0xFFFFFFFFU
#define REGION_FREE 0U
#define REGION_YOUNG 1U

static pthread_mutex_t regionLock = PTHREAD_MUTEX_INITIALIZER;
static uint32_t nextFreeRegion = 0U;

static _Atomic(uint32_t) poolSlot = SLOT_NONE;
static _Atomic(uint32_t) regionState[NUM_REGIONS] = {REGION_FREE, REGION_FREE};
static _Atomic(uint32_t) regionTop[NUM_REGIONS] = {0U, 0U};
static _Atomic(uint64_t) youngRegionBitmap = 0ULL;
static _Atomic(uint64_t) allocBitmap = 0ULL;

// Non-atomic heap granules (2 regions x 2 granules = 4 granules).
// If two mutators ever claim the same granule, GenMC reports a Non-atomic race
// or payload mismatch!
static uint32_t heapGranules[NUM_REGIONS * GRANULES_PER_REGION];

static bool tryClaimSlice(uint32_t rId, uint32_t *outGranuleIdx) {
    if (rId >= NUM_REGIONS) {
        return false;
    }
    if (atomic_load_explicit(&regionState[rId], memory_order_acquire) !=
        REGION_YOUNG) {
        return false;
    }
    uint32_t cur = atomic_load_explicit(&regionTop[rId], memory_order_relaxed);
    for (;;) {
        if (cur >= GRANULES_PER_REGION) {
            return false;
        }
        if (atomic_compare_exchange_strong_explicit(
                &regionTop[rId], &cur, cur + 1U, memory_order_acq_rel,
                memory_order_relaxed)) {
            uint32_t gIdx = rId * GRANULES_PER_REGION + cur;
            atomic_fetch_or_explicit(&allocBitmap, 1ULL << gIdx,
                                     memory_order_acq_rel);
            *outGranuleIdx = gIdx;
            return true;
        }
    }
}

static uint32_t allocFreshYoungRegionForPool(void) {
    pthread_mutex_lock(&regionLock);
    // Anti-Orphan Region Race re-check under regionLock:
    uint32_t existing = atomic_load_explicit(&poolSlot, memory_order_acquire);
    if (existing < NUM_REGIONS &&
        atomic_load_explicit(&regionTop[existing], memory_order_relaxed) <
            GRANULES_PER_REGION) {
        pthread_mutex_unlock(&regionLock);
        return existing;
    }
    if (nextFreeRegion >= NUM_REGIONS) {
        pthread_mutex_unlock(&regionLock);
        return SLOT_NONE;
    }
    uint32_t rId = nextFreeRegion++;
    atomic_store_explicit(&regionTop[rId], 0U, memory_order_relaxed);
#ifdef HELIX_GENMC_BROKEN_MODEL
    // BUG: Publish `poolSlot` BEFORE setting `youngRegionBitmap`!
    atomic_store_explicit(&regionState[rId], REGION_YOUNG,
                          memory_order_release);
    atomic_store_explicit(&poolSlot, rId, memory_order_release);
    atomic_fetch_or_explicit(&youngRegionBitmap, 1ULL << rId,
                             memory_order_acq_rel);
#else
    // Production order (`HelixHeap.c`): set `youngRegionBitmap` (acq_rel) and
    // `r->state = YOUNG` (release) strictly BEFORE publishing `poolSlot`.
    atomic_fetch_or_explicit(&youngRegionBitmap, 1ULL << rId,
                             memory_order_acq_rel);
    atomic_store_explicit(&regionState[rId], REGION_YOUNG,
                          memory_order_release);
    atomic_store_explicit(&poolSlot, rId, memory_order_release);
#endif
    pthread_mutex_unlock(&regionLock);
    return rId;
}

static uint32_t mutatorAllocOne(uint32_t tag) {
    uint32_t gIdx = SLOT_NONE;
    uint32_t active = atomic_load_explicit(&poolSlot, memory_order_acquire);
    if (tryClaimSlice(active, &gIdx)) {
        heapGranules[gIdx] = tag;
        return gIdx;
    }
    for (int retry = 0; retry < 2; retry++) {
        uint32_t rId = allocFreshYoungRegionForPool();
        if (rId == SLOT_NONE) {
            break;
        }
        if (tryClaimSlice(rId, &gIdx)) {
            heapGranules[gIdx] = tag;
            return gIdx;
        }
    }
    return SLOT_NONE;
}

static uint32_t claimedByM1[2] = {SLOT_NONE, SLOT_NONE};
static uint32_t claimedByM2[1] = {SLOT_NONE};

static void *mutator1(void *arg) {
    (void)arg;
    claimedByM1[0] = mutatorAllocOne(0x1111U);
    claimedByM1[1] = mutatorAllocOne(0x1112U);
    return NULL;
}

static void *mutator2(void *arg) {
    (void)arg;
    claimedByM2[0] = mutatorAllocOne(0x2221U);
    return NULL;
}

static void *poolObserver(void *arg) {
    (void)arg;
    uint32_t active = atomic_load_explicit(&poolSlot, memory_order_acquire);
    if (active != SLOT_NONE) {
        assert(active < NUM_REGIONS);
        assert(atomic_load_explicit(&regionState[active],
                                    memory_order_acquire) == REGION_YOUNG);
        uint64_t yBits =
            atomic_load_explicit(&youngRegionBitmap, memory_order_acquire);
        if ((yBits & (1ULL << active)) == 0ULL) {
            assert(0 && "Published Young pool region missing in "
                        "youngRegionBitmap!");
            abort();
        }
    }
    return NULL;
}

int main(void) {
    pthread_t t1, t2, tObs;
    assert(pthread_create(&t1, NULL, mutator1, NULL) == 0);
    assert(pthread_create(&t2, NULL, mutator2, NULL) == 0);
    assert(pthread_create(&tObs, NULL, poolObserver, NULL) == 0);

    assert(pthread_join(t1, NULL) == 0);
    assert(pthread_join(t2, NULL) == 0);
    assert(pthread_join(tObs, NULL) == 0);

    // Post-join STW snapshot invariants:
    // 1. All 3 granules were claimed cleanly with zero overlap and intact data.
    assert(claimedByM1[0] < 4U && claimedByM1[1] < 4U);
    assert(claimedByM2[0] < 4U);
    assert(claimedByM1[0] != claimedByM1[1]);
    assert(claimedByM1[0] != claimedByM2[0] &&
           claimedByM1[1] != claimedByM2[0]);
    assert(heapGranules[claimedByM1[0]] == 0x1111U);
    assert(heapGranules[claimedByM1[1]] == 0x1112U);
    assert(heapGranules[claimedByM2[0]] == 0x2221U);

    // 2. Every claimed granule has its anchor bit set in `allocBitmap`.
    uint64_t ab = atomic_load_explicit(&allocBitmap, memory_order_acquire);
    assert((ab & (1ULL << claimedByM1[0])) != 0ULL);
    assert((ab & (1ULL << claimedByM1[1])) != 0ULL);
    assert((ab & (1ULL << claimedByM2[0])) != 0ULL);

    // 3. Every active Young region has its bit set in `youngRegionBitmap`.
    uint64_t yb =
        atomic_load_explicit(&youngRegionBitmap, memory_order_acquire);
    for (uint32_t r = 0U; r < NUM_REGIONS; r++) {
        if (atomic_load_explicit(&regionTop[r], memory_order_acquire) > 0U) {
            assert(atomic_load_explicit(&regionState[r],
                                        memory_order_acquire) == REGION_YOUNG);
            assert((yb & (1ULL << r)) != 0ULL);
        }
    }
    return 0;
}
