#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)

#include "HelixHeap.h"
#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixObject.h"
#include "HelixSynchronizer.h"
#include "shared/GCConfig.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/MemoryMap.h"
#include "shared/MemoryPools.h"
#include "shared/Parsing.h"
#include "shared/Settings.h"
#include "shared/Time.h"
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <signal.h>
#include <sys/mman.h>
#include <unistd.h>
#endif
#ifdef __linux__
#include <sched.h>
#endif

extern void *scalanative_createOutOfMemoryError(void);
__attribute__((noreturn)) extern void scalanative_throw(void *obj);
__attribute__((noreturn)) extern void
scalanative_throwOutOfMemoryErrorFallback(void);

HelixHeap helixHeap;

static size_t getMemoryLimit(void) {
    size_t mem = getMemorySize();
    if (mem == 0) {
        return (size_t)2ULL * 1024 * 1024 * 1024;
    }
    return mem;
}

uint32_t HelixHeap_ChooseRegionShift(size_t minHeapBytes, size_t maxHeapBytes,
                                     size_t configuredRegionSize) {
    size_t targetBytes;
    if (configuredRegionSize > 0) {
        targetBytes = configuredRegionSize;
    } else {
        size_t avgHeapBytes = (minHeapBytes >> 1) + (maxHeapBytes >> 1);
        targetBytes = avgHeapBytes >> HELIX_TARGET_REGION_COUNT_SHIFT;
        size_t initialCap = minHeapBytes >> HELIX_MIN_INITIAL_REGIONS_SHIFT;
        if (initialCap > 0 && targetBytes > initialCap) {
            targetBytes = initialCap;
        }
    }

    uint32_t shift = HELIX_MIN_REGION_SHIFT;
    while (shift < HELIX_MAX_REGION_SHIFT &&
           ((size_t)1U << shift) < targetBytes) {
        shift++;
    }

    // Ensure maxRegions fits within 16-bit CRDT region IDs (up to 8 TB at
    // 128 MB regions; larger heaps gracefully overflow CRDT to -1).
    while (shift < HELIX_MAX_REGION_SHIFT &&
           (maxHeapBytes >> shift) > HELIX_CRDT_MAX_REGIONS) {
        shift++;
    }
    return shift;
}

static void *mapAlignedOrExit(size_t size, size_t alignment, const char *what) {
    size_t pageSize = getPageSize();
    if (alignment <= pageSize) {
        size_t rounded = Helix_AlignUp(size > 0 ? size : 1, pageSize);
        void *mem = (void *)memoryMap(rounded);
        if (mem == NULL) {
            GC_LOG_ERROR("Helix GC: failed to map %zu bytes for %s", size,
                         what);
            _Exit(1);
        }
        return mem;
    }
    size_t allocSize = size + alignment;
    void *raw = (void *)memoryMap(allocSize);
    if (raw == NULL) {
        GC_LOG_ERROR("Helix GC: failed to map %zu bytes for %s", size, what);
        _Exit(1);
    }
    uintptr_t rawAddr = (uintptr_t)raw;
    uintptr_t aligned = (rawAddr + alignment - 1) & ~(alignment - 1);
#ifndef _WIN32
    size_t prefix = (size_t)(aligned - rawAddr);
    size_t suffix = allocSize - prefix - size;
    if (prefix > 0)
        munmap((void *)rawAddr, prefix);
    if (suffix > 0)
        munmap((void *)(aligned + size), suffix);
#endif
    return (void *)aligned;
}

static void *reserveMetadataOrExit(size_t size, const char *what) {
    size_t pageSize = getPageSize();
    size_t rounded = Helix_AlignUp(size > 0 ? size : 1, pageSize);
    return mapAlignedOrExit(rounded, pageSize, what);
}

static void *mapMetadataOrExit(size_t size, const char *what) {
    size_t pageSize = getPageSize();
    size_t rounded = Helix_AlignUp(size > 0 ? size : 1, pageSize);
    void *mem = mapAlignedOrExit(rounded, pageSize, what);
#ifdef _WIN32
    if (!memoryCommit(mem, rounded)) {
        GC_LOG_ERROR("Helix GC: failed to commit %zu bytes for %s", rounded,
                     what);
        _Exit(1);
    }
#endif
    return mem;
}

#ifdef _WIN32
static void commitMetadataRange(void *base, size_t byteOff, size_t byteLen,
                                const char *what) {
    if (base == NULL || byteLen == 0) {
        return;
    }
    size_t pageSize = getPageSize();
    size_t pageMask = pageSize - 1U;
    size_t start = byteOff & ~pageMask;
    size_t end = byteOff + byteLen;
    if (end < byteOff) {
        GC_LOG_ERROR("Helix GC: overflow committing %s", what);
        _Exit(1);
    }
    size_t roundedEnd = Helix_AlignUp(end, pageSize);
    if (roundedEnd < end) {
        GC_LOG_ERROR("Helix GC: overflow rounding commit end for %s", what);
        _Exit(1);
    }
    size_t commitSize = roundedEnd - start;
    if (!memoryCommit((void *)((uintptr_t)base + start), commitSize)) {
        GC_LOG_ERROR("Helix GC: failed to commit %zu bytes at +%zu for %s",
                     commitSize, start, what);
        _Exit(1);
    }
}

static void commitBitmapRegionRange(const HelixHeap *heap,
                                    const HelixBitmap *bm, uint32_t startRegion,
                                    uint32_t regionCount, const char *what) {
    if (bm->words == NULL || regionCount == 0) {
        return;
    }
    size_t granulesPerRegion =
        heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t startGranule = (size_t)startRegion * granulesPerRegion;
    size_t endGranule = startGranule + (size_t)regionCount * granulesPerRegion;
    size_t startWord = startGranule >> 6;
    size_t endWord = (endGranule + 63U) >> 6;
    commitMetadataRange((void *)bm->words, startWord * sizeof(uint64_t),
                        (endWord - startWord) * sizeof(uint64_t), what);
}

static void commitCardRegionRange(const HelixHeap *heap, uint8_t *table,
                                  uint32_t startRegion, uint32_t regionCount,
                                  size_t elemSize, const char *what) {
    if (table == NULL || regionCount == 0) {
        return;
    }
    size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
    size_t startCard = (size_t)startRegion * cardsPerRegion;
    size_t cardCount = (size_t)regionCount * cardsPerRegion;
    commitMetadataRange((void *)table, startCard * elemSize,
                        cardCount * elemSize, what);
}
#endif

static void commitCoreMetadataRange(HelixHeap *heap, uint32_t startRegion,
                                    uint32_t regionCount) {
#ifdef _WIN32
    if (regionCount == 0) {
        return;
    }
    commitMetadataRange(
        (void *)heap->regions, (size_t)startRegion * sizeof(HelixRegion),
        (size_t)regionCount * sizeof(HelixRegion), "region descriptor table");
    commitMetadataRange((void *)heap->csetTable, (size_t)startRegion,
                        (size_t)regionCount, "cset table");
    commitCardRegionRange(heap, heap->cardTable, startRegion, regionCount,
                          sizeof(uint8_t), "card table");
    commitBitmapRegionRange(heap, &heap->allocBitmap, startRegion, regionCount,
                            "alloc bitmap");
    commitBitmapRegionRange(heap, &heap->pinBitmap, startRegion, regionCount,
                            "pin bitmap");
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

static void commitYoungMetadataRange(HelixHeap *heap, uint32_t startRegion,
                                     uint32_t regionCount) {
#ifdef _WIN32
    commitCardRegionRange(heap, heap->cardSnapshot, startRegion, regionCount,
                          sizeof(uint8_t), "card snapshot");
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

static void commitOldMetadataRange(HelixHeap *heap, uint32_t startRegion,
                                   uint32_t regionCount) {
#ifdef _WIN32
    if (regionCount == 0) {
        return;
    }
    commitBitmapRegionRange(heap, &heap->liveBitmap, startRegion, regionCount,
                            "live bitmap");
    commitBitmapRegionRange(heap, &heap->scannedBitmap, startRegion,
                            regionCount, "scanned bitmap");
    if (heap->spanQueueState != NULL) {
        size_t spansPerRegion = heap->regionSize >> HELIX_SPAN_SHIFT;
        size_t startSpan = (size_t)startRegion * spansPerRegion;
        size_t spanCount = (size_t)regionCount * spansPerRegion;
        commitMetadataRange(
            (void *)heap->spanQueueState, startSpan * sizeof(_Atomic(uint16_t)),
            spanCount * sizeof(_Atomic(uint16_t)), "span queue state");
    }
    commitCardRegionRange(heap, heap->oldDeltaCards, startRegion, regionCount,
                          sizeof(uint8_t), "old delta cards");
    commitCardRegionRange(heap, heap->oldGroupDeltaSnap, startRegion,
                          regionCount, sizeof(uint8_t), "old group delta snap");
    commitCardRegionRange(heap, heap->oldGroupDrainCards, startRegion,
                          regionCount, sizeof(uint8_t),
                          "old group drain cards");
    commitCardRegionRange(heap, heap->oldGroupCardSnapshot, startRegion,
                          regionCount, sizeof(uint8_t),
                          "old group card snapshot");
    if (heap->crdt.entries != NULL) {
        commitCardRegionRange(heap, (uint8_t *)heap->crdt.entries, startRegion,
                              regionCount, sizeof(uint32_t), "CRDT");
    }
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

// =============================================================================
// Lazy Auxiliary Metadata Initialization (PR #5792)
// =============================================================================
void HelixHeap_EnsureYoungMetadata(HelixHeap *heap) {
    if (LIKELY(atomic_load_explicit(&heap->youngMetadataReady,
                                    memory_order_acquire))) {
        return;
    }
    mutex_lock(&heap->metadataLock);
    if (!atomic_load_explicit(&heap->youngMetadataReady,
                              memory_order_relaxed)) {
        heap->cardSnapshot =
            (uint8_t *)reserveMetadataOrExit(heap->cardCount, "card snapshot");
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_acquire);
        commitYoungMetadataRange(heap, 0, committed);
        atomic_store_explicit(&heap->youngMetadataReady, true,
                              memory_order_release);
    }
    mutex_unlock(&heap->metadataLock);
}

void HelixHeap_EnsureOldMetadata(HelixHeap *heap) {
    if (LIKELY(atomic_load_explicit(&heap->oldMetadataReady,
                                    memory_order_acquire))) {
        return;
    }
    mutex_lock(&heap->metadataLock);
    if (!atomic_load_explicit(&heap->oldMetadataReady, memory_order_relaxed)) {
        size_t objBitmapBytes = HelixBitmap_RequiredBytes(heap->granuleCount);
        void *liveBmMem = reserveMetadataOrExit(objBitmapBytes, "live bitmap");
        HelixBitmap_Init(&heap->liveBitmap, liveBmMem, heap->granuleCount);

        void *scannedBmMem =
            reserveMetadataOrExit(objBitmapBytes, "scanned bitmap");
        HelixBitmap_Init(&heap->scannedBitmap, scannedBmMem,
                         heap->granuleCount);

        heap->spanQueueState = (_Atomic(uint16_t) *)reserveMetadataOrExit(
            heap->spanCount * sizeof(_Atomic(uint16_t)), "span queue state");

        heap->oldDeltaCards = (uint8_t *)reserveMetadataOrExit(
            heap->cardCount, "old delta cards");
        heap->oldGroupDeltaSnap = (uint8_t *)reserveMetadataOrExit(
            heap->cardCount, "old group delta snap");
        heap->oldGroupDrainCards = (uint8_t *)reserveMetadataOrExit(
            heap->cardCount, "old group drain cards");
        heap->oldGroupCardSnapshot = (uint8_t *)reserveMetadataOrExit(
            heap->cardCount, "old group card snapshot");

        size_t crdtBytes = HelixCRDT_RequiredBytes(heap->cardCount);
        void *crdtMem = reserveMetadataOrExit(crdtBytes, "CRDT");
        HelixCRDT_Init(&heap->crdt, crdtMem, heap->cardCount);

        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_acquire);
        commitOldMetadataRange(heap, 0, committed);

        atomic_store_explicit(&heap->oldMetadataReady, true,
                              memory_order_release);
    }
    mutex_unlock(&heap->metadataLock);
}

bool HelixHeap_EnsureGroupRSet(HelixHeap *heap, uint32_t groupIdx) {
    assert(groupIdx < HELIX_MAX_GROUPS);
    if (LIKELY(heap->groupRSets[groupIdx].words != NULL)) {
        return false;
    }
    mutex_lock(&heap->metadataLock);
    bool newlyMapped = false;
    if (heap->groupRSets[groupIdx].words == NULL) {
        size_t rsetBytes = HelixBitmap_RequiredBytes(heap->cardCount);
        void *rsetMem = mapMetadataOrExit(rsetBytes, "group rset");
        HelixBitmap_Init(&heap->groupRSets[groupIdx], rsetMem, heap->cardCount);
        newlyMapped = true;
    }
    mutex_unlock(&heap->metadataLock);
    return newlyMapped;
}

// =============================================================================
// Heap Initialization & Shutdown
// =============================================================================
static double parseDoubleEnv(const char *name, double defVal) {
    const char *env = getenv(name);
    if (env == NULL || env[0] == '\0')
        return defVal;
    char *end = NULL;
    double v = strtod(env, &end);
    if (end == env || v <= 0.0 || v >= 1.0)
        return defVal;
    return v;
}

static void initRegionDescriptor(HelixHeap *heap, uint32_t i) {
    HelixRegion *r = &heap->regions[i];
    r->id = i;
    atomic_init(&r->state, HELIX_REGION_FREE);
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
    atomic_init(&r->top, base);
    atomic_init(&r->tams, base);
    atomic_init(&r->liveBytes, 0);
    atomic_init(&r->permanentPinCount, 0);
    atomic_init(&r->cyclePinned, 0);
    atomic_init(&r->age, 0);
    atomic_init(&r->groupId, -1);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    r->reserved0 = 0;
    atomic_init(&r->dirtyLimit, base);
    atomic_init(&r->bitmapState, HELIX_BM_FULL);
    r->decayState = HELIX_REGION_DECAY_CLEAN;
}

static void reinitShrunkRegionDescriptor(HelixHeap *heap, uint32_t i) {
    HelixRegion *r = &heap->regions[i];
    r->id = i;
    atomic_store_explicit(&r->state, HELIX_REGION_FREE, memory_order_relaxed);
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_relaxed);
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, 0, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    r->reserved0 = 0;
    // Preserve r->dirtyLimit and r->decayState across tail-shrink + re-grow so
    // macOS/Windows MADV_FREE_REUSABLE/MEM_RESET pages still zero dirty bytes
    // and restore footprint accounting on reuse.
    atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL, memory_order_relaxed);
}

// =============================================================================
// Lowest-Address First-Fit Flat Free-Region Bitmaps (protected by regionLock)
// =============================================================================
static inline void freeBitmapAddLocked(HelixHeap *heap, uint32_t id) {
    uint32_t w = id >> 6;
    uint64_t bit = 1ULL << (id & 63U);
    if (heap->regions[id].decayState == HELIX_REGION_DECAY_DIRTY) {
        heap->freeHotBitmap[w] |= bit;
        heap->freeColdBitmap[w] &= ~bit;
    } else {
        heap->freeColdBitmap[w] |= bit;
        heap->freeHotBitmap[w] &= ~bit;
    }
}

static inline uint32_t
freeBitmapRemoveRangeLocked(HelixHeap *heap, uint32_t startId, uint32_t span) {
    uint32_t removed = 0U;
    uint32_t pos = startId;
    uint32_t rem = span;
    while (rem > 0U) {
        uint32_t w = pos >> 6;
        uint32_t bit = pos & 63U;
        uint32_t take = 64U - bit;
        if (take > rem)
            take = rem;
        uint64_t mask =
            (take == 64U) ? ~0ULL : (((1ULL << take) - 1ULL) << bit);
        uint64_t hotBits = heap->freeHotBitmap[w] & mask;
        uint64_t coldBits = heap->freeColdBitmap[w] & mask;
        assert((hotBits & coldBits) == 0ULL);
        removed += (uint32_t)__builtin_popcountll(hotBits | coldBits);
        heap->freeHotBitmap[w] &= ~mask;
        heap->freeColdBitmap[w] &= ~mask;
        pos += take;
        rem -= take;
    }
    assert(removed == span);
    atomic_fetch_sub_explicit(&heap->freeRegionCount, removed,
                              memory_order_relaxed);
    return removed;
}

static inline uint32_t freeBitmapPopLowestLocked(HelixHeap *heap,
                                                 uint32_t committed) {
    uint32_t wordLimit = (committed + 63U) >> 6;
    // 1. Prefer hot physical pages (DIRTY) at lowest address first.
    for (uint32_t w = 0; w < wordLimit; w++) {
        uint64_t bits = heap->freeHotBitmap[w];
        if (bits != 0ULL) {
            uint32_t id = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            if (LIKELY(id < committed)) {
                heap->freeHotBitmap[w] = bits & (bits - 1ULL);
                return id;
            }
        }
    }
    // 2. Fall back to cold (MUZZY / CLEAN) pages at lowest address first.
    for (uint32_t w = 0; w < wordLimit; w++) {
        uint64_t bits = heap->freeColdBitmap[w];
        if (bits != 0ULL) {
            uint32_t id = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            if (LIKELY(id < committed)) {
                heap->freeColdBitmap[w] = bits & (bits - 1ULL);
                return id;
            }
        }
    }
    return UINT32_MAX;
}

// Word-level lowest-address contiguous run search across (freeHot | freeCold),
// inspired by jemalloc fb_srange_iter. Touches zero HelixRegion descriptors.
static uint32_t freeBitmapFindRunLocked(const HelixHeap *heap,
                                        uint32_t committed, uint32_t span) {
    if (span == 0U || span > committed)
        return UINT32_MAX;
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t runStart = 0U;
    uint32_t runLen = 0U;
    for (uint32_t w = 0; w < wordLimit; w++) {
        uint64_t avail = heap->freeHotBitmap[w] | heap->freeColdBitmap[w];
        if (w == wordLimit - 1U && (committed & 63U) != 0U) {
            avail &= ((1ULL << (committed & 63U)) - 1ULL);
        }
        if (avail == 0ULL) {
            runLen = 0U;
            continue;
        }
        if (avail == ~0ULL) {
            if (runLen == 0U)
                runStart = w << 6;
            runLen += 64U;
            if (runLen >= span)
                return runStart;
            continue;
        }
        uint32_t bit = 0U;
        while (bit < 64U) {
            uint64_t shifted = avail >> bit;
            if (shifted == 0ULL) {
                runLen = 0U;
                break;
            }
            uint32_t zeros = (uint32_t)__builtin_ctzll(shifted);
            if (zeros > 0U) {
                runLen = 0U;
                bit += zeros;
                if (bit >= 64U)
                    break;
                shifted = avail >> bit;
            }
            uint64_t inv = ~shifted;
            uint32_t ones =
                (inv == 0ULL) ? (64U - bit) : (uint32_t)__builtin_ctzll(inv);
            if (ones > 64U - bit)
                ones = 64U - bit;
            if (runLen == 0U)
                runStart = (w << 6) + bit;
            runLen += ones;
            if (runLen >= span)
                return runStart;
            bit += ones;
            if (bit < 64U)
                runLen = 0U;
        }
    }
    return UINT32_MAX;
}

void HelixHeap_Init(HelixHeap *heap, size_t minHeapSize, size_t maxHeapSize) {
    memset(heap, 0, sizeof(HelixHeap));

    size_t memLimit = getMemoryLimit();
    if (maxHeapSize == 0 || maxHeapSize > memLimit) {
        maxHeapSize = memLimit;
    }
    if (maxHeapSize < HELIX_MIN_HEAP_SIZE) {
        maxHeapSize = HELIX_MIN_HEAP_SIZE;
    }
    if (minHeapSize < HELIX_MIN_HEAP_SIZE) {
        minHeapSize = HELIX_MIN_HEAP_SIZE;
    }
    if (minHeapSize > maxHeapSize) {
        minHeapSize = maxHeapSize;
    }

    size_t configuredRegionSize = Parse_Env_Or_Default(
        "GC_HELIX_REGION_SIZE", GC_CONFIG_REGION_SIZE_OR(0));
    uint32_t regionShift = HelixHeap_ChooseRegionShift(minHeapSize, maxHeapSize,
                                                       configuredRegionSize);
    size_t regionSize = (size_t)1 << regionShift;

    // Align sizes to whole regions.
    maxHeapSize = (maxHeapSize / regionSize) * regionSize;
    if (maxHeapSize < 4 * regionSize) {
        maxHeapSize = 4 * regionSize;
    }
    minHeapSize = ((minHeapSize + regionSize - 1) / regionSize) * regionSize;
    if (minHeapSize < 4 * regionSize) {
        minHeapSize = 4 * regionSize;
    }
    if (minHeapSize > maxHeapSize) {
        minHeapSize = maxHeapSize;
    }

    uint32_t maxRegions = (uint32_t)(maxHeapSize >> regionShift);
    uint32_t initRegions = (uint32_t)(minHeapSize >> regionShift);
    size_t granuleCount = maxHeapSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t cardCount = maxHeapSize >> HELIX_CARD_SHIFT;
    size_t spanCount = maxHeapSize >> HELIX_SPAN_SHIFT;

    heap->regionShift = regionShift;
    heap->regionSize = regionSize;
    // Scale TLAB bounds cleanly across both ultra-small embedded heaps
    // (4-16 MB -> 8K..16K) and large multi-core Pekko/http4s server heaps
    // (> 32 MB -> 16K cold start, ramping up to 128K-256K for hot carriers).
    if (maxHeapSize <= ((size_t)16U << 20)) {
        heap->tlabMinRefillSize = HELIX_TLAB_EMBEDDED_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_EMBEDDED_MIN_REFILL;
        heap->tlabMaxRefillSize = HELIX_TLAB_MIN_REFILL;
    } else if (maxHeapSize <= ((size_t)32U << 20)) {
        heap->tlabMinRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->tlabMaxRefillSize = ((size_t)32U << 10);
    } else {
        heap->tlabMinRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_MAX_REFILL;
        size_t maxByHeap = (maxHeapSize > ((size_t)512U << 20))
                               ? HELIX_TLAB_SERVER_MAX_REFILL
                               : ((size_t)128U << 10);
        size_t maxByRegion = regionSize >> 3; // <= 12.5% of regionSize
        if (maxByRegion < HELIX_TLAB_MIN_REFILL) {
            maxByRegion = HELIX_TLAB_MIN_REFILL;
        }
        heap->tlabMaxRefillSize =
            maxByHeap < maxByRegion ? maxByHeap : maxByRegion;
    }
    if (heap->tlabMinRefillSize > regionSize) {
        heap->tlabMinRefillSize = regionSize;
    }
    if (heap->tlabRefillSize > regionSize) {
        heap->tlabRefillSize = regionSize;
    }
    if (heap->tlabMaxRefillSize > regionSize) {
        heap->tlabMaxRefillSize = regionSize;
    }
    if (heap->tlabMaxRefillSize < heap->tlabMinRefillSize) {
        heap->tlabMaxRefillSize = heap->tlabMinRefillSize;
    }
    heap->maxRegions = maxRegions;
    heap->granuleCount = granuleCount;
    heap->cardCount = cardCount;
    heap->spanCount = spanCount;
    atomic_init(&heap->committedRegions, initRegions);
    heap->highWaterCommitted = initRegions;
    heap->heapMaxBytes = maxHeapSize;
    atomic_init(&heap->heapCommittedBytes, minHeapSize);
    heap->minHeapSize = minHeapSize;
    heap->maxHeapSize = maxHeapSize;

    // Configurable Helix occupancy and trigger ratios.
    heap->liveThreshold =
        parseDoubleEnv("GC_HELIX_LIVE_THRESHOLD", HELIX_DEFAULT_LIVE_THRESHOLD);
    heap->youngRatio =
        parseDoubleEnv("GC_HELIX_YOUNG_RATIO", HELIX_DEFAULT_YOUNG_RATIO);
    heap->oldTriggerRatio = parseDoubleEnv("GC_HELIX_OLD_TRIGGER_RATIO",
                                           HELIX_DEFAULT_OLD_TRIGGER_RATIO);
    heap->youngTriggerRatio = parseDoubleEnv("GC_HELIX_YOUNG_TRIGGER_RATIO",
                                             HELIX_DEFAULT_YOUNG_TRIGGER_RATIO);
    heap->youngTriggerExplicit =
        (getenv("GC_HELIX_YOUNG_TRIGGER_RATIO") != NULL);
    heap->maxGroups = (uint32_t)Parse_Env_Or_Default_Long("GC_HELIX_MAX_GROUPS",
                                                          HELIX_MAX_GROUPS);
    if (heap->maxGroups == 0 || heap->maxGroups > HELIX_MAX_GROUPS) {
        heap->maxGroups = HELIX_MAX_GROUPS;
    }
    long defaultMaxAge = (maxHeapSize > ((size_t)32U << 20))
                             ? (long)HELIX_MAX_PROMOTION_AGE
                             : (long)HELIX_PROMOTION_AGE;
    long cfgMaxAge =
        Parse_Env_Or_Default_Long("GC_HELIX_MAX_TENURING_AGE", defaultMaxAge);
    if (cfgMaxAge < (long)HELIX_MIN_PROMOTION_AGE)
        cfgMaxAge = (long)HELIX_MIN_PROMOTION_AGE;
    if (cfgMaxAge > (long)HELIX_MAX_PROMOTION_AGE)
        cfgMaxAge = (long)HELIX_MAX_PROMOTION_AGE;
    heap->maxPromotionAge = (uint8_t)cfgMaxAge;
    uint8_t initThresh = (heap->maxPromotionAge < (uint8_t)HELIX_PROMOTION_AGE)
                             ? heap->maxPromotionAge
                             : (uint8_t)HELIX_PROMOTION_AGE;
    atomic_init(&heap->tenuringThreshold, initThresh);

    // PR #5792: Capture GC_NPROCS env override (and Linux startup CPU affinity)
    // without calling sysconf(_SC_NPROCESSORS_ONLN) or spawning GC pthreads
    // during process startup.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#ifdef __linux__
    helix_saveStartupAffinity();
#endif
    long envNprocs = Parse_Env_Or_Default_Long("GC_NPROCS", 0);
    heap->envGcThreads = envNprocs > 0 ? (int)envNprocs : 0;
    heap->normalGcThreads = 1;
    heap->chasingGcThreads = 1;
    atomic_init(&heap->threadCountsResolved, false);
    atomic_init(&heap->bgInitState, HELIX_BG_UNINIT);
    atomic_init(&heap->oldBgInitState, HELIX_BG_UNINIT);
#else
    // Single-threaded build (`SN_ThreadLocal` is non-TLS global storage): run
    // all GC work inline on the single thread with zero background pthreads.
    heap->envGcThreads = 1;
    heap->normalGcThreads = 1;
    heap->chasingGcThreads = 1;
    atomic_init(&heap->threadCountsResolved, true);
    atomic_init(&heap->bgInitState, HELIX_BG_FAILED);
    atomic_init(&heap->oldBgInitState, HELIX_BG_FAILED);
#endif

    // Reserve main region-aligned heap virtual address space.
    heap->heapBase =
        (uintptr_t)mapAlignedOrExit(maxHeapSize, regionSize, "helix heap");
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    // jemalloc THP alignment guard: only hint 2 MiB Transparent Huge Pages on
    // large Linux heaps (>= 64 MB) with >= 2 MiB regions so every region
    // aligns to a whole hugepage (zero partial split on MADV_DONTNEED) and
    // ultra-small embedded heaps never suffer 2 MiB THP RSS inflation.
    if (maxHeapSize >= ((size_t)64U << 20) &&
        regionSize >= ((size_t)2U << 20) &&
        Parse_Env_Or_Default_Long("GC_HELIX_THP", 1L) != 0L) {
        (void)madvise((void *)heap->heapBase, maxHeapSize, MADV_HUGEPAGE);
    }
#endif
#ifdef _WIN32
    if (!memoryCommit((void *)heap->heapBase, minHeapSize)) {
        GC_LOG_ERROR("Helix GC: failed to commit initial heap");
        _Exit(1);
    }
#endif

    // Allocate region descriptors (demand-zeroed calloc; only [0..initRegions)
    // are touched at startup) and mutator fast-path barrier/lookup tables.
    // Auxiliary GC-only tables (cardSnapshot, oldDeltaCards, liveBitmap, CRDT,
    // and 16 groupRSets) are deferred until Young/Old GC actually runs.
    heap->regions = (HelixRegion *)reserveMetadataOrExit(
        (size_t)maxRegions * sizeof(HelixRegion), "region descriptor table");
    heap->csetTable =
        (uint8_t *)reserveMetadataOrExit(maxRegions, "cset table");
    heap->cardTable = (uint8_t *)reserveMetadataOrExit(cardCount, "card table");

    size_t objBitmapBytes = HelixBitmap_RequiredBytes(granuleCount);
    void *allocBmMem = reserveMetadataOrExit(objBitmapBytes, "alloc bitmap");
    void *pinBmMem = reserveMetadataOrExit(objBitmapBytes, "pin bitmap");
    HelixBitmap_Init(&heap->allocBitmap, allocBmMem, granuleCount);
    HelixBitmap_Init(&heap->pinBitmap, pinBmMem, granuleCount);

    commitCoreMetadataRange(heap, 0, initRegions);

    mutex_init(&heap->metadataLock);
    atomic_init(&heap->youngMetadataReady, false);
    atomic_init(&heap->oldMetadataReady, false);

    // Initialize locks and region free list for initially committed regions.
    mutex_init(&heap->regionLock);
    mutex_init(&heap->gcCycleLock);
    mutex_init(&heap->workerSpawnLock);
    mutex_init(&heap->taskDispatchLock);
    for (uint32_t d = 0; d < HELIX_EVAC_DOMAIN_COUNT; d++) {
        mutex_init(&heap->evacAbortLock[d]);
        atomic_init(&heap->evacAbortState[d], HELIX_EVAC_NORMAL);
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            atomic_init(&heap->evacCopierStripes[d][i].count, 0);
        }
    }
    mutex_init(&heap->specialObjectsLock);
    heap->specialObjects = NULL;
    heap->specialObjectCount = 0;
    heap->specialObjectCap = 0;
    atomic_init(&heap->stwRootScanState, NULL);
    atomic_init(&heap->lastStwSpecialYoungSkipped, 0ULL);
    atomic_init(&heap->lastStwRootWorkers, 0U);
    mutex_init(&heap->customRoots.lock);
    atomic_flag_clear(&heap->weakSlotsLock);

    heap->freeBitmapWords = (maxRegions + 63U) >> 6;
    heap->freeHotBitmap =
        (uint64_t *)calloc(heap->freeBitmapWords, sizeof(uint64_t));
    heap->freeColdBitmap =
        (uint64_t *)calloc(heap->freeBitmapWords, sizeof(uint64_t));
    if (heap->freeHotBitmap == NULL || heap->freeColdBitmap == NULL) {
        GC_LOG_ERROR("Helix GC: failed to allocate free region bitmaps");
        _Exit(1);
    }
    for (uint32_t i = 0; i < initRegions; i++) {
        initRegionDescriptor(heap, i);
        freeBitmapAddLocked(heap, i);
    }
    atomic_init(&heap->freeRegionCount, initRegions);
    atomic_init(&heap->youngRegionCount, 0);
    atomic_init(&heap->oldRegionCount, 0);
    atomic_init(&heap->humongousRegionCount, 0);
    atomic_init(&heap->emergencyRegionId, UINT32_MAX);
    atomic_init(&heap->emergencyClaimed, false);
    HelixActivePool_Init(&heap->activeYoungPool);
    HelixActivePool_Init(&heap->activeOldCopyPool);
    HelixActivePool_Init(&heap->activeSurvivorCopyPool);
    for (uint32_t a = 0; a < HELIX_MAX_PROMOTION_AGE; a++) {
        atomic_init(&heap->activeSurvivorByAge[a], UINT32_MAX);
    }
    atomic_init(&heap->activePinnedRegionId, UINT32_MAX);
    heap->recycledGaps = NULL;
    heap->recycledGapCount = 0U;
    heap->recycledGapCapacity = 0U;
    atomic_init(&heap->recycledGapHint, 0U);
    atomic_init(&heap->recycledGapBytes, 0U);
    atomic_init(&heap->recycledGapMisses, 0U);

    atomic_init(&heap->phase, HELIX_PHASE_IDLE);
    atomic_init(&heap->youngGcActive, false);
    atomic_init(&heap->oldGcActive, false);
    atomic_init(&heap->oldMarkingActive, false);
    atomic_init(&heap->oldGroupEvacActive, false);
    atomic_init(&heap->youngGcBlocked, false);
    atomic_init(&heap->oldPhase4Preemptible, false);
    atomic_init(&heap->oldPhase4PreemptRequested, false);
    atomic_init(&heap->chasingMode, false);
    atomic_init(&heap->currentOldGroup, -1);
    atomic_init(&heap->youngGcCount, 0);
    atomic_init(&heap->oldGcCount, 0);
    atomic_init(&heap->fullGcCount, 0);
    atomic_init(&heap->coRunYoungDuringOldMarkCount, 0);
    atomic_init(&heap->preemptYoungDuringOldPhase4Count, 0);
    atomic_init(&heap->stalledMutators, 0);
    atomic_init(&heap->hasRecycledRegions, false);
    atomic_init(&heap->youngPromotedBytes, 0);
    atomic_init(&heap->youngEvacCopiedBytes, 0);
    atomic_init(&heap->weakRefsCollectedPending, false);
    atomic_init(&heap->clearSoftReferences, false);

    HelixWorkQueue_Init(&heap->youngWorkQueue);
    HelixWorkQueue_Init(&heap->oldMarkQueue);
    HelixWorkQueue_Init(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Init(&heap->oldMarkRawYoungRoots);
    HelixSpanQueue_Init(&heap->oldSpanQueue);
    HelixWorkQueue_Init(&heap->satbQueue);
    HelixWorkQueue_Init(&heap->youngWeakRefQueue);
    HelixWorkQueue_Init(&heap->oldWeakRefQueue);
    HelixWorkQueue_Init(&heap->oldLvbCopyQueue);
    HelixGroupPlan_Init(&heap->groupPlan);

    atomic_init(&heap->promotionRateBps, 0);
    atomic_init(&heap->estimatedOldGcNs, 50000000ULL); // 50ms initial estimate
    heap->lastYoungGcTimeNs = Time_current_nanos();
    atomic_init(&heap->oldTriggerMinRegions, 0);
    atomic_init(&heap->youngAllocatedRegions, 0);
    heap->lastYoungAllocatedRegions = 0;
    atomic_init(&heap->youngSurvivalPermille, 800ULL);
    atomic_init(&heap->youngSurvivalPeakPermille, 800ULL);
    atomic_init(&heap->youngAllocRateBps, 0ULL);
    atomic_init(&heap->estimatedYoungGcNs, 1000000ULL);
    atomic_init(&heap->maxRecentYoungGcNs, 1000000ULL);

    // Reserve 1 emergency region for recoverable OutOfMemoryError throwing.
    HelixHeap_RefillEmergencyReserve(heap);

    // Publish barrier fast-path globals before any mutator code executes.
    HelixBarrier_Init(heap);

    // Initialize worker & background coordinator synchronization primitives
    // without spawning pthreads until GC is first triggered (PR #5792).
    atomic_init(&heap->workerSpawnFailed, false);
    heap->spawnedWorkerCount = 0;
    atomic_init(&heap->totalWorkerCount, 0);
    atomic_init(&heap->workersShutdown, false);
    helix_mutex_init(&heap->workerLock);
    helix_cond_init(&heap->workerWakeCond);
    helix_cond_init(&heap->workerDoneCond);
    heap->activeTask = HELIX_TASK_NONE;
    heap->taskEpoch = 0;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->runningWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    helix_mutex_init(&heap->oldMarkPauseLock);
    helix_cond_init(&heap->oldMarkPauseCond);
    atomic_init(&heap->oldMarkPauseRequested, false);
    heap->oldMarkActiveWorkers = 0;
    heap->oldMarkPausedWorkers = 0;
    atomic_init(&heap->oldMarkWorkingWorkers, 0);
    atomic_init(&heap->taskCursor, 0);
    atomic_init(&heap->oldPhase4Cursor, 0);
    atomic_init(&heap->youngCardCursor, 0);
    heap->youngCardLimit = 0;
    heap->youngEvacWorkUnits = 0U;
    memset(heap->workerMetrics, 0, sizeof(heap->workerMetrics));
    for (int t = 0; t < HELIX_TASK_COUNT; t++) {
        atomic_init(&heap->taskSkewReports[t].lastWorkTotal, 0ULL);
        atomic_init(&heap->taskSkewReports[t].lastBytesTotal, 0ULL);
        atomic_init(&heap->taskSkewReports[t].lastStallSpins, 0ULL);
        atomic_init(&heap->taskSkewReports[t].lastWorkImbalancePermille, 1000U);
        atomic_init(&heap->taskSkewReports[t].lastBytesImbalancePermille,
                    1000U);
        atomic_init(&heap->taskSkewReports[t].lastWorkerCount, 0U);
    }
    heap->youngReclaimIds = (uint32_t *)calloc(maxRegions, sizeof(uint32_t));
    heap->oldReclaimIds = (uint32_t *)calloc(maxRegions, sizeof(uint32_t));
    if (heap->youngReclaimIds == NULL || heap->oldReclaimIds == NULL) {
        GC_LOG_ERROR("Helix GC: failed to allocate reclaim queue buffers");
        _Exit(1);
    }
    heap->activeReclaimIds = NULL;
    heap->activeReclaimCount = 0;
    heap->activeReclaimClearOld = false;

    heap->bgThreadStarted = false;
    heap->oldBgThreadStarted = false;
    atomic_init(&heap->bgShutdown, false);
    atomic_init(&heap->bgRequestYoung, false);
    atomic_init(&heap->bgRequestOld, false);
    helix_mutex_init(&heap->bgLock);
    helix_cond_init(&heap->bgWakeCond);
    helix_cond_init(&heap->oldBgWakeCond);
    helix_cond_init(&heap->bgDoneCond);

    heap->initialized = true;
    GC_LOG_INFO("Helix GC initialized: init=%zuMB max=%zuMB region=%zuKB "
                "regions=%u/%u (lazy workers)",
                minHeapSize / (1024 * 1024), maxHeapSize / (1024 * 1024),
                regionSize / 1024, initRegions, maxRegions);
}

void HelixHeap_Shutdown(HelixHeap *heap) {
    if (!heap->initialized)
        return;
    heap->initialized = false;

    helix_mutex_lock(&heap->bgLock);
    atomic_store_explicit(&heap->bgShutdown, true, memory_order_release);
    bool joinBg = heap->bgThreadStarted;
    bool joinOldBg = heap->oldBgThreadStarted;
    helix_cond_broadcast(&heap->bgWakeCond);
    helix_cond_broadcast(&heap->oldBgWakeCond);
    helix_cond_broadcast(&heap->bgDoneCond);
    helix_mutex_unlock(&heap->bgLock);
    if (joinBg) {
        helix_thread_join(heap->bgThread);
        heap->bgThreadStarted = false;
    }
    if (joinOldBg) {
        helix_thread_join(heap->oldBgThread);
        heap->oldBgThreadStarted = false;
    }
    atomic_store_explicit(&heap->bgInitState, HELIX_BG_UNINIT,
                          memory_order_release);
    atomic_store_explicit(&heap->oldBgInitState, HELIX_BG_UNINIT,
                          memory_order_release);

    mutex_lock(&heap->workerSpawnLock);
    helix_mutex_lock(&heap->workerLock);
    atomic_store_explicit(&heap->workersShutdown, true, memory_order_release);
    helix_cond_broadcast(&heap->workerWakeCond);
    helix_mutex_unlock(&heap->workerLock);
    int toJoin = heap->spawnedWorkerCount;
    heap->spawnedWorkerCount = 0;
    atomic_store_explicit(&heap->totalWorkerCount, 0, memory_order_release);
    mutex_unlock(&heap->workerSpawnLock);

    for (int i = 0; i < toJoin; i++) {
        helix_thread_join(heap->workerThreads[i]);
    }
    helix_cond_destroy(&heap->oldMarkPauseCond);
    helix_mutex_destroy(&heap->oldMarkPauseLock);
    HelixGroupPlan_Destroy(&heap->groupPlan);
    free(heap->freeHotBitmap);
    free(heap->freeColdBitmap);
    heap->freeHotBitmap = NULL;
    heap->freeColdBitmap = NULL;
    free(heap->recycledGaps);
    heap->recycledGaps = NULL;
    heap->recycledGapCount = 0U;
    heap->recycledGapCapacity = 0U;
    atomic_store_explicit(&heap->recycledGapHint, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapBytes, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapMisses, 0U, memory_order_relaxed);
}

void HelixHeap_AfterForkChild(HelixHeap *heap) {
    // Only the fork-calling mutator thread survives in the child process;
    // reset all locks and mark background coordinator & workers unspawned so
    // any subsequent GC in the child spawns fresh threads cleanly.
    mutex_init(&heap->metadataLock);
    mutex_init(&heap->regionLock);
    mutex_init(&heap->gcCycleLock);
    mutex_init(&heap->workerSpawnLock);
    mutex_init(&heap->taskDispatchLock);
    for (uint32_t d = 0; d < HELIX_EVAC_DOMAIN_COUNT; d++) {
        mutex_init(&heap->evacAbortLock[d]);
        atomic_store_explicit(&heap->evacAbortState[d], HELIX_EVAC_NORMAL,
                              memory_order_relaxed);
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            atomic_store_explicit(&heap->evacCopierStripes[d][i].count, 0,
                                  memory_order_relaxed);
        }
    }
    mutex_init(&heap->specialObjectsLock);
    HelixHeap_ResetSpecialYoungCleanHandlesLocked(heap);
    atomic_store_explicit(&heap->stwRootScanState, NULL, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwSpecialYoungSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwRootWorkers, 0U, memory_order_relaxed);
    mutex_init(&heap->customRoots.lock);
    atomic_flag_clear(&heap->weakSlotsLock);

    mutex_init(&heap->youngWorkQueue.lock);
    mutex_init(&heap->oldMarkQueue.lock);
    mutex_init(&heap->oldMarkYoungQueue.lock);
    mutex_init(&heap->oldMarkRawYoungRoots.lock);
    mutex_init(&heap->oldSpanQueue.lock);
    mutex_init(&heap->satbQueue.lock);
    mutex_init(&heap->youngWeakRefQueue.lock);
    mutex_init(&heap->oldWeakRefQueue.lock);
    mutex_init(&heap->oldLvbCopyQueue.lock);
    atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                          memory_order_relaxed);

    helix_mutex_init(&heap->workerLock);
    helix_cond_init(&heap->workerWakeCond);
    helix_cond_init(&heap->workerDoneCond);
    heap->spawnedWorkerCount = 0;
    atomic_store_explicit(&heap->totalWorkerCount, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->workerSpawnFailed, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->workersShutdown, false, memory_order_relaxed);
    heap->activeTask = HELIX_TASK_NONE;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->runningWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    memset(heap->workerMetrics, 0, sizeof(heap->workerMetrics));
    for (int t = 0; t < HELIX_TASK_COUNT; t++) {
        atomic_store_explicit(&heap->taskSkewReports[t].lastWorkTotal, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->taskSkewReports[t].lastBytesTotal, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->taskSkewReports[t].lastStallSpins, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(
            &heap->taskSkewReports[t].lastWorkImbalancePermille, 1000U,
            memory_order_relaxed);
        atomic_store_explicit(
            &heap->taskSkewReports[t].lastBytesImbalancePermille, 1000U,
            memory_order_relaxed);
        atomic_store_explicit(&heap->taskSkewReports[t].lastWorkerCount, 0U,
                              memory_order_relaxed);
    }
    helix_mutex_init(&heap->oldMarkPauseLock);
    helix_cond_init(&heap->oldMarkPauseCond);
    atomic_store_explicit(&heap->oldMarkPauseRequested, false,
                          memory_order_relaxed);
    heap->oldMarkActiveWorkers = 0;
    heap->oldMarkPausedWorkers = 0;

    // Defensively clear all active concurrent GC phase/barrier flags so a
    // child forked mid-evacuation or mid-marking never hangs or dereferences
    // stale state from vanished parent GC threads.
    bool hadActiveGc =
        atomic_load_explicit(&heap->youngGcActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_relaxed) ||
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            memory_order_relaxed) != 0 ||
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_relaxed) != 0 ||
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            memory_order_relaxed) != 0;
    atomic_store_explicit(&heap->phase, HELIX_PHASE_IDLE, memory_order_relaxed);
    atomic_store_explicit(&heap->youngGcActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldGcActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldMarkingActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldGroupEvacActive, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldPhase4Preemptible, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->currentOldGroup, -1, memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_relaxed);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_relaxed);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags, 0,
        memory_order_relaxed);
    if (hadActiveGc) {
        HelixWorkQueue_Clear(&heap->youngWorkQueue);
        HelixWorkQueue_Clear(&heap->oldMarkQueue);
        HelixWorkQueue_Clear(&heap->oldMarkYoungQueue);
        HelixWorkQueue_Clear(&heap->oldMarkRawYoungRoots);
        HelixWorkQueue_Clear(&heap->satbQueue);
        HelixWorkQueue_Clear(&heap->youngWeakRefQueue);
        HelixWorkQueue_Clear(&heap->oldWeakRefQueue);
        HelixWorkQueue_Clear(&heap->oldLvbCopyQueue);
        HelixSpanQueue_Clear(&heap->oldSpanQueue);
        size_t committedSpans = HelixHeap_CommittedSpans(heap);
        if (heap->spanQueueState != NULL && committedSpans > 0) {
            memset((void *)heap->spanQueueState, 0,
                   committedSpans * sizeof(*heap->spanQueueState));
        }
        // OR-merge any in-flight snapshot/delta dirty cards back into
        // cardTable before clearing the auxiliary buffers.
        size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
        size_t activeCards =
            (size_t)HelixHeap_CommittedRegions(heap) * cardsPerRegion;
        if (heap->cardTable != NULL && activeCards > 0) {
            if (heap->cardSnapshot != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->cardSnapshot[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->cardSnapshot[c] = 0;
                    }
                }
            }
            if (heap->oldDeltaCards != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldDeltaCards[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldDeltaCards[c] = 0;
                    }
                }
            }
            if (heap->oldGroupDeltaSnap != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldGroupDeltaSnap[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldGroupDeltaSnap[c] = 0;
                    }
                }
            }
            if (heap->oldGroupCardSnapshot != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldGroupCardSnapshot[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldGroupCardSnapshot[c] = 0;
                    }
                }
            }
            if (heap->oldGroupDrainCards != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldGroupDrainCards[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldGroupDrainCards[c] = 0;
                    }
                }
            }
        }
    }

    helix_mutex_init(&heap->bgLock);
    helix_cond_init(&heap->bgWakeCond);
    helix_cond_init(&heap->oldBgWakeCond);
    helix_cond_init(&heap->bgDoneCond);
    heap->bgThreadStarted = false;
    heap->oldBgThreadStarted = false;
    atomic_store_explicit(&heap->bgShutdown, false, memory_order_relaxed);
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_relaxed);
    atomic_store_explicit(&heap->bgRequestOld, false, memory_order_relaxed);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&heap->bgInitState, HELIX_BG_UNINIT,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldBgInitState, HELIX_BG_UNINIT,
                          memory_order_relaxed);
#else
    atomic_store_explicit(&heap->bgInitState, HELIX_BG_FAILED,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldBgInitState, HELIX_BG_FAILED,
                          memory_order_relaxed);
#endif

    // Reset shared allocation region pools before resuming child mutators.
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    HelixActivePool_ResetAll(&heap->activeOldCopyPool);
    HelixActivePool_ResetAll(&heap->activeSurvivorCopyPool);
    HelixHeap_ResetSurvivorAgeSlots(heap);
    atomic_store_explicit(&heap->activePinnedRegionId, UINT32_MAX,
                          memory_order_relaxed);
    heap->recycledGapCount = 0U;
    atomic_store_explicit(&heap->recycledGapHint, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapBytes, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapMisses, 0U, memory_order_relaxed);

    // Complete any in-flight deferred region reclamation abandoned by parent GC
    // threads that do not survive fork(), and clear any active CSet entries
    // and cycle pin bits left behind by an interrupted concurrent cycle.
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    bool hadAnyCSet = false;
    if (heap->csetTable != NULL) {
        for (uint32_t i = 0; i < committed; i++) {
            if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                     memory_order_relaxed) != HELIX_CSET_NONE) {
                hadAnyCSet = true;
                break;
            }
        }
    }
    if (hadActiveGc || hadAnyCSet) {
        HelixCollector_RecoverAfterForkChild(heap, hadActiveGc, hadAnyCSet);
    }
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        if (heap->csetTable != NULL &&
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                 memory_order_relaxed) != HELIX_CSET_NONE) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                  HELIX_CSET_NONE, memory_order_relaxed);
        }
        atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
        if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
            HELIX_REGION_RECLAIMING) {
            HelixHeap_ClearRegionMetadata(heap, i, true);
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            freeBitmapAddLocked(heap, i);
            atomic_fetch_add_explicit(&heap->freeRegionCount, 1,
                                      memory_order_release);
        }
    }
}

// =============================================================================
// Region Pool Operations & Heap Growth
// =============================================================================
static bool tryGrowLocked(HelixHeap *heap, uint32_t additionalRegions) {
    uint32_t cur =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (cur >= heap->maxRegions) {
        return false;
    }
    uint32_t add = additionalRegions;
    if (cur + add > heap->maxRegions) {
        add = heap->maxRegions - cur;
    }
    if (add == 0) {
        return false;
    }
#ifdef _WIN32
    uintptr_t commitStart =
        HelixRegion_Base(heap->heapBase, heap->regionShift, cur);
    if (!memoryCommit((void *)commitStart, (size_t)add * heap->regionSize)) {
        return false;
    }
    // Commit metadata slices for [cur, cur + add) before exposing the new
    // regions on freeListHead or advancing committedRegions.
    mutex_lock(&heap->metadataLock);
    commitCoreMetadataRange(heap, cur, add);
    if (atomic_load_explicit(&heap->youngMetadataReady, memory_order_acquire)) {
        commitYoungMetadataRange(heap, cur, add);
    }
    if (atomic_load_explicit(&heap->oldMetadataReady, memory_order_acquire)) {
        commitOldMetadataRange(heap, cur, add);
    }
    mutex_unlock(&heap->metadataLock);
#endif
    for (uint32_t idx = cur; idx < cur + add; idx++) {
        if (idx < heap->highWaterCommitted) {
            reinitShrunkRegionDescriptor(heap, idx);
        } else {
            initRegionDescriptor(heap, idx);
        }
        freeBitmapAddLocked(heap, idx);
    }
    uint32_t nextCommitted = cur + add;
    if (nextCommitted > heap->highWaterCommitted) {
        heap->highWaterCommitted = nextCommitted;
    }
    size_t nextBytes = (size_t)nextCommitted * heap->regionSize;
    atomic_store_explicit(&heap->heapCommittedBytes, nextBytes,
                          memory_order_release);
    atomic_store_explicit(&heap->committedRegions, nextCommitted,
                          memory_order_release);
    atomic_fetch_add_explicit(&heap->freeRegionCount, add,
                              memory_order_release);
    GC_LOG_DEBUG("Helix GC: grew heap by %u regions (committed=%zuMB)", add,
                 nextBytes / (1024 * 1024));
    return true;
}

bool HelixHeap_TryGrow(HelixHeap *heap, uint32_t additionalRegions) {
    mutex_lock(&heap->regionLock);
    bool ok = tryGrowLocked(heap, additionalRegions);
    mutex_unlock(&heap->regionLock);
    return ok;
}

static inline void helixRegionRaiseDirtyLimit(HelixRegion *r, uintptr_t limit) {
    uintptr_t cur = atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
    while (limit > cur) {
        if (atomic_compare_exchange_weak_explicit(&r->dirtyLimit, &cur, limit,
                                                  memory_order_release,
                                                  memory_order_relaxed)) {
            break;
        }
    }
}

static inline void zeroClaimedRange(uintptr_t start, uintptr_t end,
                                    uintptr_t dirtyLimit) {
    if (start < dirtyLimit) {
        uintptr_t zeroEnd = end < dirtyLimit ? end : dirtyLimit;
        memset((void *)start, 0, (size_t)(zeroEnd - start));
    }
}

void HelixHeap_AccountRegionStateChange(HelixHeap *heap,
                                        HelixRegionState oldState,
                                        HelixRegionState newState) {
    if (oldState == HELIX_REGION_YOUNG ||
        oldState == HELIX_REGION_YOUNG_SURVIVOR)
        atomic_fetch_sub_explicit(&heap->youngRegionCount, 1,
                                  memory_order_relaxed);
    else if (oldState == HELIX_REGION_OLD)
        atomic_fetch_sub_explicit(&heap->oldRegionCount, 1,
                                  memory_order_relaxed);
    else if (oldState == HELIX_REGION_HUMONGOUS_START ||
             oldState == HELIX_REGION_HUMONGOUS_CONT)
        atomic_fetch_sub_explicit(&heap->humongousRegionCount, 1,
                                  memory_order_relaxed);

    if (newState == HELIX_REGION_YOUNG ||
        newState == HELIX_REGION_YOUNG_SURVIVOR)
        atomic_fetch_add_explicit(&heap->youngRegionCount, 1,
                                  memory_order_relaxed);
    else if (newState == HELIX_REGION_OLD)
        atomic_fetch_add_explicit(&heap->oldRegionCount, 1,
                                  memory_order_relaxed);
    else if (newState == HELIX_REGION_HUMONGOUS_START ||
             newState == HELIX_REGION_HUMONGOUS_CONT)
        atomic_fetch_add_explicit(&heap->humongousRegionCount, 1,
                                  memory_order_relaxed);
}

static uint32_t helixComputeDecayWarmFloor(const HelixHeap *heap,
                                           bool aggressive) {
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t minKeep = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    uint32_t usedR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    if (aggressive) {
        uint32_t floor = (usedR >> 1) + 4U;
        if (floor < 4U)
            floor = 4U;
        if (floor > minKeep)
            floor = minKeep;
        return floor;
    }
    uint32_t floor = usedR + (usedR >> 1) + 8U;
    uint32_t halfMin = minKeep >> 1;
    if (halfMin < 8U)
        halfMin = 8U;
    if (floor < halfMin)
        floor = halfMin;
    if (committed > minKeep && floor > committed / 2U) {
        floor = committed / 2U;
    }
    return floor;
}

static void helixReleaseRegionPages(HelixHeap *heap, uint32_t id,
                                    bool aggressive) {
    HelixRegion *r = &heap->regions[id];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, id);
    uintptr_t dirty =
        atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
    if (dirty <= base) {
        r->decayState = HELIX_REGION_DECAY_CLEAN;
        r->idleCycles = 0;
        return;
    }
    size_t len = (size_t)(dirty - base);
#if defined(__linux__)
    if (aggressive || r->decayState == HELIX_REGION_DECAY_MUZZY) {
        if (madvise((void *)base, len, MADV_DONTNEED) == 0) {
            atomic_store_explicit(&r->dirtyLimit, base, memory_order_release);
            r->decayState = HELIX_REGION_DECAY_CLEAN;
        }
    } else {
#ifdef MADV_FREE
        if (madvise((void *)base, len, MADV_FREE) == 0) {
            r->decayState = HELIX_REGION_DECAY_MUZZY;
        } else if (madvise((void *)base, len, MADV_DONTNEED) == 0) {
            atomic_store_explicit(&r->dirtyLimit, base, memory_order_release);
            r->decayState = HELIX_REGION_DECAY_CLEAN;
        }
#else
        if (madvise((void *)base, len, MADV_DONTNEED) == 0) {
            atomic_store_explicit(&r->dirtyLimit, base, memory_order_release);
            r->decayState = HELIX_REGION_DECAY_CLEAN;
        }
#endif
    }
#elif defined(__APPLE__)
    (void)aggressive;
    if (r->decayState != HELIX_REGION_DECAY_MUZZY) {
        // MADV_FREE_REUSABLE immediately lowers macOS phys_footprint/RSS while
        // preserving dirtyLimit so reuse still zeroes unpurged bytes.
        if (madvise((void *)base, len, MADV_FREE_REUSABLE) == 0) {
            r->decayState = HELIX_REGION_DECAY_MUZZY;
        }
    }
#elif defined(_WIN32)
    (void)aggressive;
    if (r->decayState != HELIX_REGION_DECAY_MUZZY) {
        if (VirtualAlloc((void *)base, len, MEM_RESET, PAGE_READWRITE) !=
            NULL) {
            r->decayState = HELIX_REGION_DECAY_MUZZY;
        }
    }
#else
    (void)aggressive;
    (void)len;
#endif
    r->idleCycles = 0;
}

bool HelixHeap_HasDecayableFreeRegions(HelixHeap *heap) {
    uint32_t warmFloor = helixComputeDecayWarmFloor(heap, false);
    uint32_t hotCount = 0U;
    bool hasMuzzy = false;

    mutex_lock(&heap->regionLock);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t wordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0; w < wordLimit; w++) {
        hotCount += (uint32_t)__builtin_popcountll(heap->freeHotBitmap[w]);
        if (hotCount > warmFloor) {
            mutex_unlock(&heap->regionLock);
            return true;
        }
    }
#if defined(__linux__)
    for (uint32_t w = 0; w < wordLimit && !hasMuzzy; w++) {
        uint64_t bits = heap->freeColdBitmap[w];
        while (bits != 0ULL) {
            uint32_t id = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            bits &= bits - 1ULL;
            if (id < committed &&
                heap->regions[id].decayState == HELIX_REGION_DECAY_MUZZY) {
                hasMuzzy = true;
                break;
            }
        }
    }
#endif
    mutex_unlock(&heap->regionLock);
    return hasMuzzy;
}

void HelixHeap_DecayFreeRegionsMode(HelixHeap *heap, bool aggressive) {
    if (!aggressive &&
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
        return;
    }
    uint32_t warmFloor = helixComputeDecayWarmFloor(heap, aggressive);
    uint32_t maxBatch = aggressive ? 64U : 16U;
    uint32_t maxPasses =
        aggressive ? (HelixHeap_CommittedRegions(heap) / 64U + 1U) : 1U;
    uint32_t minSafeFree = HelixHeap_MinFreeReserveRegions(heap) + 4U;

    for (uint32_t pass = 0; pass < maxPasses; pass++) {
        uint32_t batch[64];
        uint32_t batchCount = 0;
        uint32_t hotDirtySeen = 0;

        mutex_lock(&heap->regionLock);
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t wordLimit = (committed + 63U) >> 6;
        uint32_t avail =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);

        // Scan freeHotBitmap ascending so the lowest `warmFloor` IDs remain
        // hot for lowest-address first-fit while higher-address excess regions
        // cool to MUZZY/CLEAN and clear the tail for HelixHeap_TryShrinkTail.
        for (uint32_t w = 0; w < wordLimit; w++) {
            uint64_t bits = heap->freeHotBitmap[w];
            while (bits != 0ULL) {
                uint32_t bitIdx = (uint32_t)__builtin_ctzll(bits);
                uint64_t bitMask = 1ULL << bitIdx;
                bits &= bits - 1ULL;
                uint32_t id = (w << 6) + bitIdx;
                if (id >= committed)
                    break;
                HelixRegion *r = &heap->regions[id];
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                uintptr_t dirty =
                    atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
                if (dirty <= base) {
                    r->decayState = HELIX_REGION_DECAY_CLEAN;
                    r->idleCycles = 0;
                    heap->freeHotBitmap[w] &= ~bitMask;
                    heap->freeColdBitmap[w] |= bitMask;
                } else if (hotDirtySeen < warmFloor) {
                    hotDirtySeen++;
                } else {
                    if (r->idleCycles < 255U)
                        r->idleCycles++;
                    bool canUnlink = batchCount < maxBatch &&
                                     (avail - batchCount > minSafeFree);
                    if (canUnlink && (aggressive || r->idleCycles >= 1U)) {
                        heap->freeHotBitmap[w] &= ~bitMask;
                        // Mark RECLAIMING while unlocked so
                        // AllocHumongousRegions and TryShrinkTail never claim
                        // a region mid-madvise.
                        atomic_store_explicit(&r->state,
                                              HELIX_REGION_RECLAIMING,
                                              memory_order_release);
                        batch[batchCount++] = id;
                    }
                }
            }
        }

#if defined(__linux__)
        // Second stage on Linux: transition MUZZY (MADV_FREE) regions in
        // freeColdBitmap to CLEAN (MADV_DONTNEED) after sustained idle time.
        for (uint32_t w = 0; w < wordLimit && batchCount < maxBatch; w++) {
            uint64_t bits = heap->freeColdBitmap[w];
            while (bits != 0ULL && batchCount < maxBatch) {
                uint32_t bitIdx = (uint32_t)__builtin_ctzll(bits);
                uint64_t bitMask = 1ULL << bitIdx;
                bits &= bits - 1ULL;
                uint32_t id = (w << 6) + bitIdx;
                if (id >= committed)
                    break;
                HelixRegion *r = &heap->regions[id];
                if (r->decayState != HELIX_REGION_DECAY_MUZZY)
                    continue;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                uintptr_t dirty =
                    atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
                if (dirty <= base) {
                    r->decayState = HELIX_REGION_DECAY_CLEAN;
                    r->idleCycles = 0;
                } else {
                    if (r->idleCycles < 255U)
                        r->idleCycles++;
                    bool canUnlink = (avail - batchCount > minSafeFree);
                    if (canUnlink && (aggressive || r->idleCycles >= 4U)) {
                        heap->freeColdBitmap[w] &= ~bitMask;
                        atomic_store_explicit(&r->state,
                                              HELIX_REGION_RECLAIMING,
                                              memory_order_release);
                        batch[batchCount++] = id;
                    }
                }
            }
        }
#endif

        if (batchCount > 0U) {
            atomic_fetch_sub_explicit(&heap->freeRegionCount, batchCount,
                                      memory_order_relaxed);
        }
        mutex_unlock(&heap->regionLock);

        if (batchCount == 0U)
            break;

        for (uint32_t i = 0; i < batchCount; i++) {
            helixReleaseRegionPages(heap, batch[i], aggressive);
        }

        // Return cooled regions to freeColdBitmap (or freeHotBitmap if madvise
        // failed and decayState stayed DIRTY).
        mutex_lock(&heap->regionLock);
        for (uint32_t i = 0; i < batchCount; i++) {
            uint32_t id = batch[i];
            HelixRegion *r = &heap->regions[id];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            freeBitmapAddLocked(heap, id);
        }
        atomic_fetch_add_explicit(&heap->freeRegionCount, batchCount,
                                  memory_order_release);
        mutex_unlock(&heap->regionLock);

        if (batchCount < maxBatch)
            break;
    }
}

void HelixHeap_DecayFreeRegions(HelixHeap *heap) {
    HelixHeap_DecayFreeRegionsMode(heap, false);
}

static void waitBgProgressSlice(HelixHeap *heap, long waitNs);

static bool isRegionEligibleForPool(const HelixHeap *heap, uint32_t regionId,
                                    HelixRegionState targetState,
                                    uint8_t targetAge) {
    if (regionId == UINT32_MAX || regionId >= HelixHeap_CommittedRegions(heap))
        return false;
    const HelixRegion *r = &heap->regions[regionId];
    if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            (int)targetState ||
        atomic_load_explicit(&r->age, memory_order_relaxed) != targetAge ||
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                             memory_order_acquire) != HELIX_CSET_NONE) {
        return false;
    }
    if (targetState == HELIX_REGION_YOUNG) {
        return atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
               HELIX_BM_ANCHORS_ONLY;
    }
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    return atomic_load_explicit(&r->groupId, memory_order_acquire) < 0 &&
           atomic_load_explicit(&r->tams, memory_order_acquire) == base;
}

static HelixRegion *allocRegionForPoolImpl(HelixHeap *heap,
                                           HelixActiveRegionPool *pool,
                                           uint32_t stripeIdx,
                                           HelixRegionState newState,
                                           uint8_t age, size_t minAvailBytes,
                                           bool allowReserve, bool allowGrow) {
    bool kickOldAfterUnlock = false;
    bool waitedForYoung = false;
retry_alloc_region:
    mutex_lock(&heap->regionLock);
    // Anti-Orphan Region Race guard: re-check the target active stripe under
    // regionLock before consuming a fresh free region. If a peer thread just
    // installed a new region with room for `minAvailBytes`, reuse it instead
    // of stranding N freshly allocated regions during concurrent bursts.
    if (pool != NULL) {
        uint32_t curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        if (isRegionEligibleForPool(heap, curId, newState, age)) {
            HelixRegion *existing = &heap->regions[curId];
            uintptr_t curTop =
                atomic_load_explicit(&existing->top, memory_order_relaxed);
            uintptr_t curEnd =
                HelixRegion_End(heap->heapBase, heap->regionShift, curId);
            if (curEnd > curTop && (size_t)(curEnd - curTop) >= minAvailBytes) {
                mutex_unlock(&heap->regionLock);
                return existing;
            }
        }
    }
    uint32_t freeCount =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t minFree =
        allowReserve ? 0U : HelixHeap_MinFreeReserveRegions(heap);
    if (freeCount <= minFree) {
        if (!allowGrow) {
            mutex_unlock(&heap->regionLock);
            return NULL;
        }
        uint32_t curCommitted =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t minKeep = (uint32_t)(heap->minHeapSize >> heap->regionShift);
        // When a Young GC is already in flight (about to free dozens of regions
        // within a few ms), wait one bounded slice outside regionLock before
        // expanding committedRegions by +25% so burst churn (e.g. 1M+ virtual
        // threads) stays flat in RSS instead of ratcheting heap size upward:
        // - >= 2x initial heap: wait for ephemeral workloads (<35% survival).
        // - >= 4x initial heap: also wait for mixed-survival bursts (<65%
        //   survival) where the in-flight Young GC will reclaim >35% of CSet.
        uint64_t survEwma = atomic_load_explicit(&heap->youngSurvivalPermille,
                                                 memory_order_relaxed);
        bool shouldWaitForYoung =
            (curCommitted >= minKeep * 2U && survEwma < 350ULL) ||
            (curCommitted >= minKeep * 4U && survEwma < 650ULL);
        if (!waitedForYoung && !allowReserve && currentMutatorThread != NULL &&
            shouldWaitForYoung &&
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire)) {
            waitedForYoung = true;
            mutex_unlock(&heap->regionLock);
            waitBgProgressSlice(heap, 5000000L);
            goto retry_alloc_region;
        }
        // Grow directly under regionLock so N concurrent mutators hitting an
        // empty free list perform a single +25% growth instead of a
        // thundering-herd N-way exponential expansion.
        uint32_t oldR =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
            atomic_load_explicit(&heap->humongousRegionCount,
                                 memory_order_relaxed);
        if (curCommitted >= minKeep * 4U &&
            oldR >= (curCommitted * 50U) / 100U &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
            kickOldAfterUnlock = true;
        }
        uint32_t growBy = curCommitted / 4U;
        if (growBy < 4U)
            growBy = 4U;
        if (!tryGrowLocked(heap, growBy)) {
            mutex_unlock(&heap->regionLock);
            if (kickOldAfterUnlock) {
                HelixHeap_RequestAsyncGC(heap, false, true);
            }
            return NULL;
        }
        freeCount =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        if (freeCount <= minFree) {
            mutex_unlock(&heap->regionLock);
            if (kickOldAfterUnlock) {
                HelixHeap_RequestAsyncGC(heap, false, true);
            }
            return NULL;
        }
    }

    uint32_t curCommitted =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t id = freeBitmapPopLowestLocked(heap, curCommitted);
    if (UNLIKELY(id == UINT32_MAX)) {
        mutex_unlock(&heap->regionLock);
        if (kickOldAfterUnlock) {
            HelixHeap_RequestAsyncGC(heap, false, true);
        }
        return NULL;
    }
    HelixRegion *r = &heap->regions[id];
    uint8_t prevDecay = r->decayState;
    r->decayState = HELIX_REGION_DECAY_DIRTY;
    atomic_fetch_sub_explicit(&heap->freeRegionCount, 1, memory_order_relaxed);

    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, id);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    // Allocate-black during concurrent old marking: TAMS = base so every object
    // allocated into this fresh region is >= TAMS and treated as live.
    atomic_store_explicit(&r->tams, base, memory_order_release);
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, age, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    atomic_store_explicit(&r->bitmapState,
                          (newState == HELIX_REGION_YOUNG)
                              ? HELIX_BM_ANCHORS_ONLY
                              : HELIX_BM_FULL,
                          memory_order_relaxed);
    atomic_store_explicit(&r->state, (int)newState, memory_order_release);
    HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE, newState);
    if (newState == HELIX_REGION_YOUNG) {
        atomic_fetch_add_explicit(&heap->youngAllocatedRegions, 1,
                                  memory_order_relaxed);
    }
    if (pool != NULL) {
        atomic_store_explicit(&pool->slots[stripeIdx], id,
                              memory_order_release);
    }

    mutex_unlock(&heap->regionLock);
    if (UNLIKELY(kickOldAfterUnlock)) {
        HelixHeap_RequestAsyncGC(heap, false, true);
    }
#if defined(__APPLE__)
    if (prevDecay == HELIX_REGION_DECAY_MUZZY) {
        (void)madvise((void *)base, heap->regionSize, MADV_FREE_REUSE);
    }
#else
    (void)prevDecay;
#endif
    return r;
}

static HelixRegion *allocRegionImpl(HelixHeap *heap, HelixRegionState newState,
                                    uint8_t age, bool allowReserve,
                                    bool allowGrow) {
    return allocRegionForPoolImpl(heap, NULL, 0U, newState, age, 0U,
                                  allowReserve, allowGrow);
}

HelixRegion *HelixHeap_AllocRegion(HelixHeap *heap, HelixRegionState newState,
                                   uint8_t age, bool allowReserve) {
    return allocRegionImpl(heap, newState, age, allowReserve, true);
}

uint32_t HelixHeap_TryShrinkTail(HelixHeap *heap) {
    uint32_t minKeep = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    uint32_t usedR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    uint32_t target = usedR * 2U + 8U;
    if (target < minKeep)
        target = minKeep;

    // Phase 1: Unlink contiguous FREE tail regions from freeHot/ColdBitmaps
    // under regionLock and mark them RECLAIMING without lowering
    // committedRegions yet so any concurrent TryGrow cannot re-allocate them
    // while backing pages are being advised.
    mutex_lock(&heap->regionLock);
    uint32_t oldCommitted =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (oldCommitted <= target) {
        mutex_unlock(&heap->regionLock);
        return 0U;
    }
    uint32_t newCommitted = oldCommitted;
    while (newCommitted > target) {
        HelixRegion *r = &heap->regions[newCommitted - 1U];
        if ((HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed) != HELIX_REGION_FREE ||
            atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) !=
                0U ||
            atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) != 0U) {
            break;
        }
        newCommitted--;
    }
    if (newCommitted >= oldCommitted) {
        mutex_unlock(&heap->regionLock);
        return 0U;
    }
    uint32_t shrinkCount = oldCommitted - newCommitted;
    freeBitmapRemoveRangeLocked(heap, newCommitted, shrinkCount);
    for (uint32_t i = newCommitted; i < oldCommitted; i++) {
        atomic_store_explicit(&heap->regions[i].state, HELIX_REGION_RECLAIMING,
                              memory_order_release);
    }
    mutex_unlock(&heap->regionLock);

    // Phase 2: Release backing physical pages outside regionLock.
    for (uint32_t i = newCommitted; i < oldCommitted; i++) {
        helixReleaseRegionPages(heap, i, true);
    }

    // Phase 3: Lower committedRegions if no concurrent TryGrow intervened;
    // otherwise return the cooled regions safely to freeColdBitmap.
    mutex_lock(&heap->regionLock);
    uint32_t curCommitted =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (curCommitted == oldCommitted) {
        for (uint32_t i = newCommitted; i < oldCommitted; i++) {
            atomic_store_explicit(&heap->regions[i].state, HELIX_REGION_FREE,
                                  memory_order_release);
        }
        size_t nextBytes = (size_t)newCommitted * heap->regionSize;
        atomic_store_explicit(&heap->heapCommittedBytes, nextBytes,
                              memory_order_release);
        atomic_store_explicit(&heap->committedRegions, newCommitted,
                              memory_order_release);
        if (newCommitted < 64U) {
            atomic_store_explicit(&heap->activeYoungPool.stripeCount, 1U,
                                  memory_order_release);
            atomic_store_explicit(&heap->activeOldCopyPool.stripeCount, 1U,
                                  memory_order_release);
            atomic_store_explicit(&heap->activeSurvivorCopyPool.stripeCount, 1U,
                                  memory_order_release);
        }
        mutex_unlock(&heap->regionLock);
        GC_LOG_DEBUG("Helix GC: shrank heap tail by %u regions "
                     "(committed=%zuMB)",
                     shrinkCount, nextBytes / (1024 * 1024));
        return shrinkCount;
    }

    for (uint32_t i = newCommitted; i < oldCommitted; i++) {
        HelixRegion *r = &heap->regions[i];
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        freeBitmapAddLocked(heap, i);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, shrinkCount,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
    return 0U;
}

HelixRegion *HelixHeap_AllocHumongousRegions(HelixHeap *heap, uint32_t span) {
    if (span == 0 || span > heap->maxRegions)
        return NULL;

    for (int attempt = 0; attempt < 2; attempt++) {
        mutex_lock(&heap->regionLock);
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t runStart = freeBitmapFindRunLocked(heap, committed, span);
        if (runStart != UINT32_MAX) {
            freeBitmapRemoveRangeLocked(heap, runStart, span);
            bool anyMuzzy = false;
            for (uint32_t k = 0; k < span; k++) {
                HelixRegion *r = &heap->regions[runStart + k];
                if (r->decayState == HELIX_REGION_DECAY_MUZZY) {
                    anyMuzzy = true;
                }
                r->decayState = HELIX_REGION_DECAY_DIRTY;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
                HelixRegionState st = (k == 0) ? HELIX_REGION_HUMONGOUS_START
                                               : HELIX_REGION_HUMONGOUS_CONT;
                atomic_store_explicit(&r->top, base + heap->regionSize,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->tams, base, memory_order_relaxed);
                atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
                atomic_store_explicit(&r->permanentPinCount, 0,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
                atomic_store_explicit(&r->age, 0, memory_order_relaxed);
                atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
                r->idleCycles = 0;
                r->humongousSpan = (k == 0) ? span : 0;
                atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->state, (int)st, memory_order_release);
                HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE, st);
            }
            HelixRegion *head = &heap->regions[runStart];
            mutex_unlock(&heap->regionLock);
#if defined(__APPLE__)
            if (anyMuzzy) {
                uintptr_t startBase = HelixRegion_Base(
                    heap->heapBase, heap->regionShift, runStart);
                (void)madvise((void *)startBase,
                              (size_t)span * heap->regionSize, MADV_FREE_REUSE);
            }
#else
            (void)anyMuzzy;
#endif
            // Zero any recycled dirty prefixes outside STW and outside
            // regionLock.
            for (uint32_t k = 0; k < span; k++) {
                HelixRegion *rk = &heap->regions[runStart + k];
                uintptr_t baseK =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rk->id);
                uintptr_t dirtyK =
                    atomic_load_explicit(&rk->dirtyLimit, memory_order_acquire);
                zeroClaimedRange(baseK, baseK + heap->regionSize, dirtyK);
            }
            return head;
        }
        mutex_unlock(&heap->regionLock);

        uint32_t growBy = span > 4 ? span : 4;
        if (!HelixHeap_TryGrow(heap, growBy)) {
            return NULL;
        }
    }
    return NULL;
}

void HelixHeap_ClearRegionMetadata(HelixHeap *heap, uint32_t regionId,
                                   bool clearOldTables) {
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    size_t startGranule = HelixHeap_GranuleIndex(heap, base);
    size_t granulesPerRegion =
        heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t startCard = HelixHeap_CardIndex(heap, base);
    size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;

    HelixBitmap_ClearAlignedRange(&heap->allocBitmap, startGranule,
                                  startGranule + granulesPerRegion);
    HelixBitmap_ClearAlignedRange(&heap->pinBitmap, startGranule,
                                  startGranule + granulesPerRegion);
    memset(&heap->cardTable[startCard], 0, cardsPerRegion);
    // Every auxiliary card-table buffer must remain zero-invariant for a
    // reclaimed region: O(1) table swaps rotate these buffers into the active
    // cardTable, so clearing only the currently active buffer would let stale
    // dirty cards from a previous life resurface after a region is recycled.
    if (heap->cardSnapshot != NULL) {
        memset(&heap->cardSnapshot[startCard], 0, cardsPerRegion);
    }
    if (heap->oldGroupDrainCards != NULL) {
        memset(&heap->oldGroupDrainCards[startCard], 0, cardsPerRegion);
    }
    if (heap->oldGroupCardSnapshot != NULL) {
        memset(&heap->oldGroupCardSnapshot[startCard], 0, cardsPerRegion);
    }
    if (heap->oldDeltaCards != NULL) {
        memset(&heap->oldDeltaCards[startCard], 0, cardsPerRegion);
    }
    if (heap->oldGroupDeltaSnap != NULL) {
        memset(&heap->oldGroupDeltaSnap[startCard], 0, cardsPerRegion);
    }
    if (UNLIKELY(clearOldTables)) {
        if (heap->liveBitmap.words != NULL) {
            HelixBitmap_ClearAlignedRange(&heap->liveBitmap, startGranule,
                                          startGranule + granulesPerRegion);
        }
        if (heap->scannedBitmap.words != NULL) {
            HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, startGranule,
                                          startGranule + granulesPerRegion);
        }
        if (heap->spanQueueState != NULL) {
            size_t startSpan = HelixHeap_SpanIndex(heap, base);
            size_t spansPerRegion = heap->regionSize >> HELIX_SPAN_SHIFT;
            memset((void *)(heap->spanQueueState + startSpan), 0,
                   spansPerRegion * sizeof(*heap->spanQueueState));
        }
        if (heap->crdt.entries != NULL) {
            HelixCRDT_ClearCardRange(&heap->crdt, startCard,
                                     startCard + cardsPerRegion);
        }
    }
}

void HelixHeap_DeferFreeRegionSTW(HelixHeap *heap, uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);

    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                          HELIX_CSET_NONE, memory_order_release);

    HelixActivePool_ClearRegion(&heap->activeOldCopyPool, regionId);
    HelixActivePool_ClearRegion(&heap->activeSurvivorCopyPool, regionId);
    HelixHeap_ClearSurvivorAgeRegion(heap, regionId);
    uint32_t expectedPin = regionId;
    atomic_compare_exchange_strong_explicit(
        &heap->activePinnedRegionId, &expectedPin, UINT32_MAX,
        memory_order_acq_rel, memory_order_relaxed);

    // Transition descriptor to HELIX_REGION_RECLAIMING in O(1) without any
    // synchronous bitmap/card memset inside STW; parallel workers clear the
    // metadata slices outside STW before returning the region to freeListHead.
    mutex_lock(&heap->regionLock);
    HelixRegionState prevState =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    uintptr_t prevTop = atomic_load_explicit(&r->top, memory_order_relaxed);
    uintptr_t regEnd = base + heap->regionSize;
    if (prevTop > regEnd)
        prevTop = regEnd;
    helixRegionRaiseDirtyLimit(r, prevTop);
    uintptr_t curDirty =
        atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
    r->decayState =
        (curDirty > base) ? HELIX_REGION_DECAY_DIRTY : HELIX_REGION_DECAY_CLEAN;
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_release);
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, 0, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL, memory_order_relaxed);
    atomic_store_explicit(&heap->hasRecycledRegions, true,
                          memory_order_release);
    atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                          memory_order_release);
    HelixHeap_AccountRegionStateChange(heap, prevState, HELIX_REGION_FREE);
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_WorkerReclaimRegions(HelixHeap *heap, int workerId) {
    const uint32_t *ids = heap->activeReclaimIds;
    size_t total = heap->activeReclaimCount;
    bool clearOld = heap->activeReclaimClearOld;
    if (ids == NULL || total == 0U)
        return;
    const size_t batch = 8U;
    uint64_t localRegions = 0ULL;
    for (;;) {
        size_t start = atomic_fetch_add_explicit(&heap->taskCursor, batch,
                                                 memory_order_relaxed);
        if (start >= total)
            break;
        size_t end = start + batch;
        if (end > total)
            end = total;
        for (size_t k = start; k < end; k++) {
            HelixHeap_ClearRegionMetadata(heap, ids[k], clearOld);
        }
        localRegions += (uint64_t)(end - start);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions,
                                  localRegions * (uint64_t)heap->regionSize,
                                  0ULL);
}

void HelixHeap_FinishDeferredReclaim(HelixHeap *heap, const uint32_t *regionIds,
                                     uint32_t count, bool clearOldTables) {
    if (count == 0U || regionIds == NULL)
        return;

    if (count >= 16U && heap->spawnedWorkerCount > 0 &&
        mutex_tryLock(&heap->taskDispatchLock)) {
        heap->activeReclaimIds = regionIds;
        heap->activeReclaimCount = count;
        heap->activeReclaimClearOld = clearOldTables;
        heap->taskLimit = count;
        atomic_store_explicit(&heap->taskCursor, 0, memory_order_release);
        helix_dispatchTaskLocked(heap, HELIX_TASK_RECLAIM_REGIONS, count,
                                 false);
        heap->activeReclaimIds = NULL;
        heap->activeReclaimCount = 0U;
        mutex_unlock(&heap->taskDispatchLock);
    } else {
        for (uint32_t k = 0; k < count; k++) {
            HelixHeap_ClearRegionMetadata(heap, regionIds[k], clearOldTables);
        }
    }

    mutex_lock(&heap->regionLock);
    for (uint32_t k = 0; k < count; k++) {
        uint32_t rId = regionIds[k];
        HelixRegion *r = &heap->regions[rId];
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        freeBitmapAddLocked(heap, rId);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, count,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_FreeRegion(HelixHeap *heap, uint32_t regionId) {
    HelixHeap_ClearRegionMetadata(
        heap, regionId,
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));
    HelixHeap_DeferFreeRegionSTW(heap, regionId);

    HelixRegion *r = &heap->regions[regionId];
    mutex_lock(&heap->regionLock);
    atomic_store_explicit(&r->state, HELIX_REGION_FREE, memory_order_release);
    freeBitmapAddLocked(heap, regionId);
    atomic_fetch_add_explicit(&heap->freeRegionCount, 1, memory_order_release);
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_FreeHumongous(HelixHeap *heap, uint32_t startRegionId) {
    uint32_t span = heap->regions[startRegionId].humongousSpan;
    if (span == 0)
        span = 1;
    for (uint32_t i = 0; i < span; i++) {
        HelixHeap_FreeRegion(heap, startRegionId + i);
    }
}

// =============================================================================
// Fast TLAB / Copy PLAB Allocation & Rollback
// =============================================================================
// See HELIX_ALLOC_BITMAP_WORD_BYTES in HelixHeap.h.

static bool refillBufferFromRegion(HelixHeap *heap, HelixAllocBuffer *buf,
                                   HelixRegion *r, size_t minSize,
                                   size_t chunkSize, bool zeroSlice,
                                   uint32_t *outRetries) {
    size_t alignedChunk =
        Helix_AlignUp(chunkSize, HELIX_ALLOC_BITMAP_WORD_BYTES);
    uintptr_t end = HelixRegion_End(heap->heapBase, heap->regionShift, r->id);
    uintptr_t cur = atomic_load_explicit(&r->top, memory_order_relaxed);
    uint32_t retries = 0U;
    for (;;) {
        if (cur >= end) {
            if (outRetries != NULL)
                *outRetries = retries;
            return false;
        }
        size_t avail = (size_t)(end - cur);
        if (avail < minSize) {
            if (outRetries != NULL)
                *outRetries = retries;
            return false;
        }
        size_t take = avail < alignedChunk ? avail : alignedChunk;
        if (atomic_compare_exchange_weak_explicit(&r->top, &cur, cur + take,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed)) {
            if (outRetries != NULL)
                *outRetries = retries;
            if (zeroSlice) {
                uintptr_t dirty =
                    atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
                zeroClaimedRange(cur, cur + take, dirty);
                // Mark the 512B-aligned TLAB slice start as an anchor bit in
                // allocBitmap so fast-path alloc_small needs zero bitmap RMWs.
                // Atomic OR keeps concurrent multi-mutator slices in a shared
                // Young region race-free with on-demand slice materialization.
                HelixBitmap_SetAtomic(&heap->allocBitmap,
                                      HelixHeap_GranuleIndex(heap, cur));
            }
            // Write cursor before spanStart (spanStart was cleared by
            // FlushTlabMetrics before refill) so concurrent racy metric readers
            // never observe a stale cursor with a lower new spanStart.
            __atomic_store_n(&buf->cursor, cur, __ATOMIC_RELAXED);
            __atomic_store_n(&buf->spanStart, cur, __ATOMIC_RELAXED);
            buf->limit = cur + take;
            buf->regionId = r->id;
            return true;
        }
        retries++;
    }
}

static bool tryRefillFromActivePool(
    HelixHeap *heap, HelixActiveRegionPool *pool, HelixAllocBuffer *buf,
    HelixRegionState targetState, uint8_t targetAge, size_t alignedSize,
    size_t refillSize, bool zeroSlice, uintptr_t threadSalt) {
    if (pool == NULL || buf == NULL)
        return false;
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (UNLIKELY(stripes == 0U))
        stripes = 1U;
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    uint32_t start = HelixActivePool_PreferredStripe(pool, threadSalt);
    uint32_t mask = stripes - 1U;
    for (uint32_t s = 0; s < stripes; s++) {
        uint32_t idx = (start + s) & mask;
        uint32_t activeId =
            atomic_load_explicit(&pool->slots[idx], memory_order_acquire);
        if (!isRegionEligibleForPool(heap, activeId, targetState, targetAge))
            continue;
        uint32_t retries = 0U;
        bool ok = refillBufferFromRegion(heap, buf, &heap->regions[activeId],
                                         alignedSize, refillSize, zeroSlice,
                                         &retries);
        if (UNLIKELY(retries >= 2U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
        }
        if (ok) {
            return true;
        }
    }
    return false;
}

static void *allocFromBufferOrNewRegion(HelixHeap *heap, HelixAllocBuffer *buf,
                                        HelixActiveRegionPool *pool,
                                        uintptr_t threadSalt,
                                        HelixRegionState targetState,
                                        uint8_t targetAge, size_t alignedSize,
                                        size_t refillSize, bool allowReserve,
                                        bool zeroMemory, bool allowGrow) {
    if (buf != NULL && buf->cursor + alignedSize <= buf->limit) {
        uintptr_t ptr = buf->cursor;
        __atomic_store_n(&buf->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
        return (void *)ptr;
    }

    size_t want = alignedSize > refillSize ? alignedSize : refillSize;
    if (want > heap->regionSize) {
        return NULL;
    }

    if (buf != NULL) {
        for (int retry = 0; retry < 3; retry++) {
            uint32_t stripeIdx =
                (pool != NULL)
                    ? HelixActivePool_PreferredStripe(pool, threadSalt)
                    : 0U;
            HelixRegion *r = allocRegionForPoolImpl(
                heap, pool, stripeIdx, targetState, targetAge, alignedSize,
                allowReserve, allowGrow);
            if (r == NULL) {
                return NULL;
            }
            uint32_t casRetries = 0U;
            if (refillBufferFromRegion(heap, buf, r, alignedSize, want,
                                       zeroMemory, &casRetries)) {
                if (UNLIKELY(pool != NULL && casRetries >= 2U)) {
                    HelixActivePool_NoteContention(heap, pool, casRetries);
                }
                uintptr_t ptr = buf->cursor;
                __atomic_store_n(&buf->cursor, ptr + alignedSize,
                                 __ATOMIC_RELAXED);
                return (void *)ptr;
            }
            if (UNLIKELY(pool != NULL && casRetries >= 2U)) {
                HelixActivePool_NoteContention(heap, pool, casRetries);
            }
        }
        return NULL;
    }

    HelixRegion *r =
        allocRegionImpl(heap, targetState, targetAge, allowReserve, allowGrow);
    if (r == NULL) {
        return NULL;
    }
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
    atomic_store_explicit(&r->top, base + alignedSize, memory_order_release);
    if (zeroMemory) {
        uintptr_t dirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
        zeroClaimedRange(base, base + alignedSize, dirty);
        HelixBitmap_SetExclusiveRelaxed(&heap->allocBitmap,
                                        HelixHeap_GranuleIndex(heap, base));
    }
    return (void *)base;
}

static inline size_t helixTlabTargetSize(const HelixHeap *heap,
                                         const HelixAllocBuffer *tlab) {
    size_t target = heap->tlabMinRefillSize;
    if (tlab != NULL && tlab->nextPlabSize >= heap->tlabMinRefillSize) {
        target = tlab->nextPlabSize;
    }
    if (target > heap->tlabMaxRefillSize) {
        target = heap->tlabMaxRefillSize;
    }
    return target;
}

static inline void helixTlabAdvanceSize(const HelixHeap *heap,
                                        HelixAllocBuffer *tlab,
                                        size_t currentTarget) {
    if (tlab == NULL)
        return;
    size_t base = currentTarget < heap->tlabMinRefillSize
                      ? heap->tlabMinRefillSize
                      : currentTarget;
    // jemalloc tcache_ncached_fill_after_refill: double on consecutive refills
    // within a Young cycle up to tlabMaxRefillSize so hot carrier threads cut
    // slow-path r->top CAS traffic by up to 75%.
    size_t next = Helix_AlignUp(base << 1, HELIX_ALLOC_BITMAP_WORD_BYTES);
    if (next > heap->tlabMaxRefillSize) {
        next = heap->tlabMaxRefillSize;
    }
    tlab->nextPlabSize = (uint32_t)next;
}

static inline size_t helixPlabTargetSize(const HelixAllocBuffer *plab,
                                         size_t alignedSize) {
    size_t target = HELIX_PLAB_MIN_SIZE;
    if (plab != NULL && plab->nextPlabSize >= HELIX_PLAB_MIN_SIZE) {
        target = plab->nextPlabSize;
    }
    return alignedSize > target ? alignedSize : target;
}

static inline void helixPlabAdvanceSize(HelixAllocBuffer *plab,
                                        size_t currentTarget) {
    if (plab == NULL)
        return;
    size_t base = currentTarget < HELIX_PLAB_MIN_SIZE ? HELIX_PLAB_MIN_SIZE
                                                      : currentTarget;
    size_t next =
        Helix_AlignUp(base + (base >> 1), HELIX_ALLOC_BITMAP_WORD_BYTES);
    if (next > HELIX_PLAB_SIZE) {
        next = HELIX_PLAB_SIZE;
    }
    plab->nextPlabSize = (uint32_t)next;
}

void *HelixHeap_AllocCopy(HelixHeap *heap, HelixAllocBuffer *plab,
                          HelixRegionState targetState, uint8_t targetAge,
                          size_t alignedSize, bool allowReserve) {
    size_t plabTarget = helixPlabTargetSize(plab, alignedSize);
    if (plab != NULL && plab->regionId != UINT32_MAX) {
        // Verify PLAB still belongs to a compatible non-CSet region of
        // targetState & age.
        HelixRegion *curR = &heap->regions[plab->regionId];
        if (atomic_load_explicit(&curR->state, memory_order_acquire) !=
                (int)targetState ||
            atomic_load_explicit(&curR->age, memory_order_relaxed) !=
                targetAge ||
            atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[plab->regionId],
                memory_order_acquire) != HELIX_CSET_NONE) {
            plab->cursor = 0;
            plab->limit = 0;
            plab->spanStart = 0;
            plab->regionId = UINT32_MAX;
            plab->nextPlabSize = 0;
            plabTarget = helixPlabTargetSize(plab, alignedSize);
        } else if (plab->cursor + alignedSize <= plab->limit) {
            uintptr_t ptr = plab->cursor;
            plab->cursor += alignedSize;
            return (void *)ptr;
        } else if (refillBufferFromRegion(heap, plab, curR, alignedSize,
                                          plabTarget, false, NULL)) {
            helixPlabAdvanceSize(plab, plabTarget);
            if (plab->cursor + alignedSize <= plab->limit) {
                uintptr_t ptr = plab->cursor;
                plab->cursor += alignedSize;
                return (void *)ptr;
            }
        }
    }

    size_t want = plabTarget;
    // Reuse shared active Old / Survivor To-Space regions before allocating a
    // brand-new region so small promotions and multi-age survivors pack densely
    // across GC cycles and parallel workers.
    HelixActiveRegionPool *activePool = NULL;
    _Atomic(uint32_t) *ageSlot = NULL;
    if (plab != NULL) {
        if (targetState == HELIX_REGION_OLD) {
            activePool = &heap->activeOldCopyPool;
        } else if (targetState == HELIX_REGION_YOUNG_SURVIVOR) {
            if (targetAge == 1U) {
                activePool = &heap->activeSurvivorCopyPool;
            } else if (targetAge >= 2U && targetAge < HELIX_MAX_PROMOTION_AGE) {
                ageSlot = &heap->activeSurvivorByAge[targetAge];
            }
        }
    }
    uintptr_t threadSalt =
        (plab != NULL) ? (uintptr_t)plab : (uintptr_t)&threadSalt;
    if (activePool != NULL && want <= heap->regionSize &&
        tryRefillFromActivePool(heap, activePool, plab, targetState, targetAge,
                                alignedSize, want, false, threadSalt)) {
        helixPlabAdvanceSize(plab, want);
        if (plab->cursor + alignedSize <= plab->limit) {
            uintptr_t ptr = plab->cursor;
            plab->cursor += alignedSize;
            return (void *)ptr;
        }
    }
    uint32_t seenAgeId = UINT32_MAX;
    if (ageSlot != NULL && want <= heap->regionSize) {
        seenAgeId = atomic_load_explicit(ageSlot, memory_order_acquire);
        if (isRegionEligibleForPool(heap, seenAgeId, targetState, targetAge) &&
            refillBufferFromRegion(heap, plab, &heap->regions[seenAgeId],
                                   alignedSize, want, false, NULL)) {
            helixPlabAdvanceSize(plab, want);
            if (plab->cursor + alignedSize <= plab->limit) {
                uintptr_t ptr = plab->cursor;
                plab->cursor += alignedSize;
                return (void *)ptr;
            }
        }
    }

    void *res = allocFromBufferOrNewRegion(heap, plab, activePool, threadSalt,
                                           targetState, targetAge, alignedSize,
                                           want, allowReserve, false, true);
    if (res != NULL && plab != NULL) {
        helixPlabAdvanceSize(plab, want);
        if (ageSlot != NULL && plab->regionId != UINT32_MAX) {
            atomic_compare_exchange_strong_explicit(
                ageSlot, &seenAgeId, plab->regionId, memory_order_acq_rel,
                memory_order_relaxed);
        }
    }
    return res;
}

void HelixHeap_UndoCopy(HelixHeap *heap, HelixAllocBuffer *plab, void *copy,
                        size_t alignedSize) {
    if (copy == NULL)
        return;
    if (plab != NULL && plab->cursor == (uintptr_t)copy + alignedSize) {
        if (plab->regionId != UINT32_MAX) {
            helixRegionRaiseDirtyLimit(&heap->regions[plab->regionId],
                                       (uintptr_t)copy + alignedSize);
        }
        plab->cursor = (uintptr_t)copy;
    }
}

void HelixHeap_RetirePlab(HelixHeap *heap, HelixAllocBuffer *plab) {
    if (plab == NULL)
        return;
    if (plab->regionId != UINT32_MAX && plab->cursor < plab->limit) {
        uintptr_t alignedCursor =
            Helix_AlignUp(plab->cursor, HELIX_ALLOC_BITMAP_WORD_BYTES);
        if (alignedCursor < plab->limit) {
            HelixRegion *r = &heap->regions[plab->regionId];
            if (atomic_load_explicit(&r->state, memory_order_acquire) !=
                    HELIX_REGION_FREE &&
                alignedCursor >=
                    atomic_load_explicit(&r->tams, memory_order_acquire)) {
                // Record the full claimed PLAB limit as potentially dirty
                // BEFORE rolling r->top back, so any speculative memcpy rolled
                // back via HelixHeap_UndoCopy is guaranteed to be zeroed if
                // this region is later recycled as HELIX_REGION_YOUNG.
                helixRegionRaiseDirtyLimit(r, plab->limit);
                uintptr_t expected = plab->limit;
                atomic_compare_exchange_strong_explicit(
                    &r->top, &expected, alignedCursor, memory_order_acq_rel,
                    memory_order_relaxed);
            }
        }
    }
    plab->cursor = 0;
    plab->limit = 0;
    plab->spanStart = 0;
    plab->regionId = UINT32_MAX;
    plab->nextPlabSize = 0;
}

static void recordAllocationPublish(HelixHeap *heap, MutatorThread *self,
                                    Object *obj, Rtti *rtti, size_t alignedSize,
                                    bool usedTlab) {
    Object_SetRtti(obj, rtti);
    // Young TLAB slices record a single 512B-aligned anchor bit in allocBitmap
    // on refill, so per-object TLAB allocations need zero bitmap writes.
    // Non-TLAB (Humongous / unattached) allocations publish per-object bits
    // with release ordering.
    size_t granule = HelixHeap_GranuleIndex(heap, (uintptr_t)obj);
    if (UNLIKELY(!usedTlab || self == NULL)) {
        atomic_thread_fence(memory_order_release);
        HelixBitmap_SetAtomic(&heap->allocBitmap, granule);
#if GC_METRICS_ENABLED
        if (self != NULL) {
            uint64_t prev = atomic_load_explicit(&self->allocatedBytes,
                                                 memory_order_relaxed);
            atomic_store_explicit(&self->allocatedBytes, prev + alignedSize,
                                  memory_order_relaxed);
        }
#else
        (void)alignedSize;
#endif
    }

    // ObjectTracer owners (virtual-thread SuspendedStacks) register via
    // scalanative_GC_trace_owned before their captured stacks leave global
    // roots; only intrinsically pinned BlobArrays need allocation-time pinning
    // and specialObjects tracking.
    if (UNLIKELY(HelixObject_IsIntrinsicPinned(rtti))) {
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        // Ensure allocBitmap bit is set for specialObjects so Init-Young STW
        // verifies liveness in O(1) instead of walking Young TLAB slices.
        HelixBitmap_SetAtomic(&heap->allocBitmap, granule);
        if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
            HelixRegion_AddPermanentPin(&heap->regions[rIdx]);
        }
        HelixHeap_RegisterSpecialObject(heap, obj);
    }
}

static inline bool hasFreeRegionsForMutator(HelixHeap *heap,
                                            uint32_t minRegionsNeeded) {
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t reserve = HelixHeap_MinFreeReserveRegions(heap);
    if (minRegionsNeeded <= 1U) {
        return freeR > reserve;
    }
    return freeR >= minRegionsNeeded;
}

static void waitBgProgressSlice(HelixHeap *heap, long waitNs) {
    if (heap->bgThreadStarted) {
        MutatorThread *self = currentMutatorThread;
        if (self != NULL) {
            HelixMutatorThread_SwitchState(self,
                                           GC_MutatorThreadState_Unmanaged);
        }
        helix_mutex_lock(&heap->bgLock);
        if (!hasFreeRegionsForMutator(heap, 1U) &&
            (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
             atomic_load_explicit(&heap->oldGcActive, memory_order_acquire))) {
            helix_cond_timedwait_ns(&heap->bgDoneCond, &heap->bgLock, waitNs);
        }
        helix_mutex_unlock(&heap->bgLock);
        if (self != NULL) {
            HelixMutatorThread_Admit(self);
        }
    } else {
        if (currentMutatorThread != NULL) {
            scalanative_GC_yield();
        }
        thread_yield();
    }
}

static void handleAllocationStall(HelixHeap *heap, uint32_t minRegionsNeeded,
                                  uint64_t entryFullGcCount,
                                  bool canUseRecycledGaps) {
    // Sustained or multi-mutator stalls trigger Chasing Mode (all CPU cores)
    // to burst GC workers across CPU cores while running concurrent Young/Old
    // cycles before ever resorting to Fallback STW Full GC. Defer Chasing Mode
    // on a single-mutator first-step handoff so short ephemeral Young cycles
    // avoid unnecessary thread wakeups and context-switch storms.
    uint32_t prevStalled = atomic_fetch_add_explicit(&heap->stalledMutators, 1,
                                                     memory_order_acq_rel);
    bool enteredChasing = false;
    if (prevStalled > 0U ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
        HelixHeap_EnterChasingMode(heap);
        enteredChasing = true;
    }

    bool triedFreshOldThisStall = false;
    for (int step = 0;
         step < 96 && !hasFreeRegionsForMutator(heap, minRegionsNeeded);
         step++) {
        if (canUseRecycledGaps &&
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
                entryFullGcCount &&
            HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
            break;
        }
        if (step >= 1 && !enteredChasing) {
            HelixHeap_EnterChasingMode(heap);
            enteredChasing = true;
        }
        bool yActive =
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire);
        bool oActive =
            atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);

        if (yActive) {
            waitBgProgressSlice(heap, 2000000L); // 2ms bounded slice
            continue;
        }

        if (oActive) {
            // Co-running & Preemptive Young + Old GC: while Old GC is outside
            // a STW transition (`!youngGcBlocked`) and Young regions exist,
            // run full-core Young GC immediately; if Old Phase 4 is running
            // a preemptible worker slice, signal preemption so Old yields at
            // the next 64 KiB / card-batch boundary (~30us) and hands the
            // worker pool to Young GC.
            if (atomic_load_explicit(&heap->youngRegionCount,
                                     memory_order_acquire) > 0U) {
                if (!atomic_load_explicit(&heap->youngGcBlocked,
                                          memory_order_acquire)) {
                    if (HelixCollector_CollectYoungIfNoFull(heap, true,
                                                            entryFullGcCount) &&
                        hasFreeRegionsForMutator(heap, minRegionsNeeded)) {
                        break;
                    }
                } else if (atomic_load_explicit(&heap->oldPhase4Preemptible,
                                                memory_order_acquire)) {
                    atomic_store_explicit(&heap->bgRequestYoung, true,
                                          memory_order_release);
                    atomic_store_explicit(&heap->oldPhase4PreemptRequested,
                                          true, memory_order_release);
                }
            }
            waitBgProgressSlice(heap, 2000000L);
            continue;
        }

        // Neither Young nor Old GC is currently active: run concurrent Young
        // GC first, then a fresh concurrent Old GC covering newly promoted
        // objects.
        if (atomic_load_explicit(&heap->youngRegionCount,
                                 memory_order_acquire) > 0U) {
            HelixCollector_CollectYoungIfNoFull(heap, true, entryFullGcCount);
            if (hasFreeRegionsForMutator(heap, minRegionsNeeded) ||
                (canUseRecycledGaps &&
                 atomic_load_explicit(&heap->fullGcCount,
                                      memory_order_acquire) !=
                     entryFullGcCount &&
                 HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
                break;
            }
        }
        if (!triedFreshOldThisStall) {
            triedFreshOldThisStall = true;
            HelixCollector_CollectOldIfNoFull(heap, true, entryFullGcCount);
            if (hasFreeRegionsForMutator(heap, minRegionsNeeded) ||
                (canUseRecycledGaps &&
                 atomic_load_explicit(&heap->fullGcCount,
                                      memory_order_acquire) !=
                     entryFullGcCount &&
                 HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
                break;
            }
        } else {
            break;
        }
    }

    if (atomic_fetch_sub_explicit(&heap->stalledMutators, 1,
                                  memory_order_acq_rel) == 1 &&
        enteredChasing) {
        HelixHeap_LeaveChasingMode(heap);
    }
}

// =============================================================================
// Emergency OOM Reserve & Recoverable OutOfMemoryError Throwing
// =============================================================================
void HelixHeap_RefillEmergencyReserve(HelixHeap *heap) {
    if (atomic_load_explicit(&heap->emergencyRegionId, memory_order_acquire) !=
        UINT32_MAX) {
        return;
    }
    HelixRegion *r =
        HelixHeap_AllocRegion(heap, HELIX_REGION_RESERVED, 0, false);
    if (r != NULL) {
        atomic_store_explicit(&heap->emergencyRegionId, r->id,
                              memory_order_release);
        atomic_store_explicit(&heap->emergencyClaimed, false,
                              memory_order_release);
    }
}

static bool HelixHeap_BeginEmergencyAllocation(HelixHeap *heap) {
    MutatorThread *self = currentMutatorThread;
    if (self == NULL)
        return false;
    bool expected = false;
    if (!atomic_compare_exchange_strong_explicit(
            &heap->emergencyClaimed, &expected, true, memory_order_acq_rel,
            memory_order_relaxed)) {
        return false;
    }
    uint32_t rId = atomic_exchange_explicit(&heap->emergencyRegionId,
                                            UINT32_MAX, memory_order_acq_rel);
    if (rId == UINT32_MAX) {
        return false;
    }
    HelixRegion *r = &heap->regions[rId];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, rId);
    size_t reserveSlice = HELIX_TLAB_MAX_REFILL < heap->regionSize
                              ? HELIX_TLAB_MAX_REFILL
                              : heap->regionSize;
    uintptr_t end = base + reserveSlice;
    atomic_store_explicit(&r->top, end, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_release);
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, 0, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    atomic_store_explicit(&r->bitmapState, HELIX_BM_ANCHORS_ONLY,
                          memory_order_relaxed);
    atomic_store_explicit(&r->state, HELIX_REGION_YOUNG, memory_order_release);
    atomic_fetch_add_explicit(&heap->youngRegionCount, 1, memory_order_relaxed);
    zeroClaimedRange(
        base, end, atomic_load_explicit(&r->dirtyLimit, memory_order_acquire));
    HelixBitmap_SetExclusiveRelaxed(&heap->allocBitmap,
                                    HelixHeap_GranuleIndex(heap, base));

    HelixMutatorThread_FlushTlabMetrics(self);
    __atomic_store_n(&self->tlab.cursor, base, __ATOMIC_RELAXED);
    __atomic_store_n(&self->tlab.spanStart, base, __ATOMIC_RELAXED);
    self->tlab.limit = end;
    self->tlab.regionId = rId;
    return true;
}

__attribute__((noreturn)) void HelixHeap_ThrowOutOfMemory(HelixHeap *heap) {
    if (!HelixHeap_BeginEmergencyAllocation(heap)) {
        scalanative_throwOutOfMemoryErrorFallback();
    }
    uint32_t rId = currentMutatorThread->tlab.regionId;
    void *error = scalanative_createOutOfMemoryError();
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && self->tlab.regionId == rId && rId != UINT32_MAX) {
        HelixRegion *r = &heap->regions[rId];
        helixRegionRaiseDirtyLimit(r, self->tlab.limit);
        atomic_store_explicit(&r->top, self->tlab.cursor, memory_order_release);
        HelixMutatorThread_FlushTlabMetrics(self);
        self->tlab.regionId = UINT32_MAX;
    }
    scalanative_throw(error);
}

static void *tryDirectAllocFromYoungRegion(HelixHeap *heap, uint32_t regionId,
                                           size_t alignedSize,
                                           uint32_t *outRetries) {
    if (!isRegionEligibleForPool(heap, regionId, HELIX_REGION_YOUNG, 0U)) {
        return NULL;
    }
    HelixRegion *r = &heap->regions[regionId];
    size_t take = Helix_AlignUp(alignedSize, HELIX_ALLOC_BITMAP_WORD_BYTES);
    uintptr_t end =
        HelixRegion_End(heap->heapBase, heap->regionShift, regionId);
    uintptr_t cur = atomic_load_explicit(&r->top, memory_order_relaxed);
    uint32_t retries = 0U;
    for (;;) {
        if (cur >= end || (size_t)(end - cur) < take ||
            UNLIKELY((cur & (HELIX_ALLOC_BITMAP_WORD_BYTES - 1U)) != 0U)) {
            if (outRetries != NULL)
                *outRetries = retries;
            return NULL;
        }
        if (atomic_compare_exchange_weak_explicit(&r->top, &cur, cur + take,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed)) {
            if (outRetries != NULL)
                *outRetries = retries;
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            zeroClaimedRange(cur, cur + take, dirty);
            return (void *)cur;
        }
        retries++;
    }
}

static void *tryDirectAllocFromActiveYoungPool(HelixHeap *heap,
                                               size_t alignedSize,
                                               uintptr_t threadSalt) {
    HelixActiveRegionPool *pool = &heap->activeYoungPool;
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (UNLIKELY(stripes == 0U))
        stripes = 1U;
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    uint32_t start = HelixActivePool_PreferredStripe(pool, threadSalt);
    uint32_t mask = stripes - 1U;
    for (uint32_t s = 0; s < stripes; s++) {
        uint32_t idx = (start + s) & mask;
        uint32_t sharedId =
            atomic_load_explicit(&pool->slots[idx], memory_order_acquire);
        uint32_t retries = 0U;
        void *mem = tryDirectAllocFromYoungRegion(heap, sharedId, alignedSize,
                                                  &retries);
        if (UNLIKELY(retries >= 2U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
        }
        if (mem != NULL)
            return mem;
    }
    return NULL;
}

static void *allocDirectFromNewYoungRegion(HelixHeap *heap, size_t alignedSize,
                                           uintptr_t threadSalt,
                                           bool allowReserve) {
    size_t take = Helix_AlignUp(alignedSize, HELIX_ALLOC_BITMAP_WORD_BYTES);
    if (take > heap->regionSize)
        return NULL;
    HelixActiveRegionPool *pool = &heap->activeYoungPool;
    for (int retry = 0; retry < 3; retry++) {
        uint32_t stripeIdx = HelixActivePool_PreferredStripe(pool, threadSalt);
        HelixRegion *r =
            allocRegionForPoolImpl(heap, pool, stripeIdx, HELIX_REGION_YOUNG,
                                   0U, take, allowReserve, true);
        if (r == NULL)
            return NULL;
        uint32_t casRetries = 0U;
        void *mem = tryDirectAllocFromYoungRegion(heap, r->id, alignedSize,
                                                  &casRetries);
        if (UNLIKELY(casRetries >= 2U)) {
            HelixActivePool_NoteContention(heap, pool, casRetries);
        }
        if (mem != NULL)
            return mem;
    }
    return NULL;
}

static void *tryRefillFromSharedYoungRegion(HelixHeap *heap,
                                            HelixAllocBuffer *tlab,
                                            size_t alignedSize,
                                            size_t refillSize,
                                            uintptr_t threadSalt) {
    if (tlab == NULL)
        return NULL;
    if (tryRefillFromActivePool(heap, &heap->activeYoungPool, tlab,
                                HELIX_REGION_YOUNG, 0U, alignedSize, refillSize,
                                true, threadSalt) &&
        tlab->cursor + alignedSize <= tlab->limit) {
        uintptr_t ptr = tlab->cursor;
        __atomic_store_n(&tlab->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
        return (void *)ptr;
    }
    return NULL;
}

void HelixHeap_ClearRecycledGaps(HelixHeap *heap) {
    mutex_lock(&heap->regionLock);
    heap->recycledGapCount = 0U;
    atomic_store_explicit(&heap->recycledGapHint, 0U, memory_order_release);
    atomic_store_explicit(&heap->recycledGapBytes, 0U, memory_order_release);
    atomic_store_explicit(&heap->recycledGapMisses, 0U, memory_order_release);
    mutex_unlock(&heap->regionLock);
}

bool HelixHeap_PushRecycledGapSTW(HelixHeap *heap, uint32_t regionId,
                                  uintptr_t start, uintptr_t end) {
    uintptr_t alignedStart =
        Helix_AlignUp(start, HELIX_ALLOC_BITMAP_WORD_BYTES);
    uintptr_t alignedEnd =
        end & ~(uintptr_t)(HELIX_ALLOC_BITMAP_WORD_BYTES - 1U);
    if (alignedEnd <= alignedStart ||
        (size_t)(alignedEnd - alignedStart) < heap->tlabMinRefillSize) {
        return false;
    }
    mutex_lock(&heap->regionLock);
    if (heap->recycledGapCount == heap->recycledGapCapacity) {
        uint32_t newCap = heap->recycledGapCapacity == 0U
                              ? 32U
                              : heap->recycledGapCapacity * 2U;
        struct HelixRecycledGap *grown = (struct HelixRecycledGap *)realloc(
            heap->recycledGaps, (size_t)newCap * sizeof(*grown));
        if (grown == NULL) {
            mutex_unlock(&heap->regionLock);
            return false;
        }
        heap->recycledGaps = grown;
        heap->recycledGapCapacity = newCap;
    }
    struct HelixRecycledGap *g = &heap->recycledGaps[heap->recycledGapCount++];
    g->regionId = regionId;
    g->cursor = alignedStart;
    g->end = alignedEnd;
    size_t gapBytes = (size_t)(alignedEnd - alignedStart);
    size_t prevBytes =
        atomic_load_explicit(&heap->recycledGapBytes, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapBytes, prevBytes + gapBytes,
                          memory_order_release);
    atomic_store_explicit(&heap->recycledGapHint, heap->recycledGapCount,
                          memory_order_release);
    mutex_unlock(&heap->regionLock);
    return true;
}

static void *tryAllocFromRecycledGaps(HelixHeap *heap, HelixAllocBuffer *tlab,
                                      size_t alignedSize, size_t refillSize,
                                      bool countUnfitMiss) {
    if (LIKELY(atomic_load_explicit(&heap->recycledGapHint,
                                    memory_order_acquire) == 0U)) {
        return NULL;
    }
    size_t minSlice = Helix_AlignUp(alignedSize, HELIX_ALLOC_BITMAP_WORD_BYTES);
    size_t want =
        Helix_AlignUp(refillSize > alignedSize ? refillSize : alignedSize,
                      HELIX_ALLOC_BITMAP_WORD_BYTES);
    size_t minRetain = heap->tlabMinRefillSize;
    if (minRetain < HELIX_ALLOC_BITMAP_WORD_BYTES) {
        minRetain = HELIX_ALLOC_BITMAP_WORD_BYTES;
    }
    uint32_t rId = UINT32_MAX;
    uintptr_t sliceStart = 0;
    uintptr_t sliceEnd = 0;

    mutex_lock(&heap->regionLock);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t idx = 0U;
    while (idx < heap->recycledGapCount) {
        struct HelixRecycledGap *g = &heap->recycledGaps[idx];
        uint32_t candId = g->regionId;
        size_t avail = (g->end > g->cursor) ? (size_t)(g->end - g->cursor) : 0U;
        bool eligible =
            candId < committed &&
            atomic_load_explicit(&heap->regions[candId].state,
                                 memory_order_acquire) == HELIX_REGION_YOUNG &&
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[candId],
                                 memory_order_acquire) == HELIX_CSET_NONE;
        if (!eligible || avail < minRetain) {
            if (avail > 0U) {
                size_t curB = atomic_load_explicit(&heap->recycledGapBytes,
                                                   memory_order_relaxed);
                atomic_store_explicit(&heap->recycledGapBytes,
                                      curB > avail ? (curB - avail) : 0U,
                                      memory_order_relaxed);
            }
            heap->recycledGaps[idx] =
                heap->recycledGaps[--heap->recycledGapCount];
            continue;
        }
        if (avail < minSlice) {
            idx++;
            continue;
        }
        size_t take = want <= avail ? want : avail;
        // Absorb any trailing sliver smaller than minRetain into this slice
        // (for TLABs) or retire it so tiny un-refillable stubs never linger
        // and suppress proactive GC triggers.
        size_t consumedBytes = take;
        if (avail > take && (avail - take) < minRetain) {
            if (tlab != NULL) {
                take = avail;
                consumedBytes = avail;
            } else {
                consumedBytes = avail;
            }
        }
        rId = candId;
        sliceStart = g->cursor;
        sliceEnd = sliceStart + take;
        g->cursor = sliceStart + consumedBytes;
        size_t curB =
            atomic_load_explicit(&heap->recycledGapBytes, memory_order_relaxed);
        atomic_store_explicit(&heap->recycledGapBytes,
                              curB > consumedBytes ? (curB - consumedBytes)
                                                   : 0U,
                              memory_order_release);
        if (g->end <= g->cursor || (size_t)(g->end - g->cursor) < minRetain) {
            heap->recycledGaps[idx] =
                heap->recycledGaps[--heap->recycledGapCount];
        }
        // Publish the 512B-aligned anchor bit BEFORE advancing r->top with
        // release ordering while holding regionLock so any reader observing
        // r->top >= sliceEnd also observes the sliceStart anchor bit.
        HelixBitmap_SetAtomic(&heap->allocBitmap,
                              HelixHeap_GranuleIndex(heap, sliceStart));
        HelixRegion *r = &heap->regions[rId];
        uintptr_t curTop = atomic_load_explicit(&r->top, memory_order_relaxed);
        while (sliceEnd > curTop) {
            if (atomic_compare_exchange_weak_explicit(
                    &r->top, &curTop, sliceEnd, memory_order_release,
                    memory_order_relaxed)) {
                break;
            }
        }
        uintptr_t curDirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
        while (sliceEnd > curDirty) {
            if (atomic_compare_exchange_weak_explicit(
                    &r->dirtyLimit, &curDirty, sliceEnd, memory_order_release,
                    memory_order_relaxed)) {
                break;
            }
        }
        break;
    }
    if (heap->recycledGapCount == 0U) {
        atomic_store_explicit(&heap->recycledGapBytes, 0U,
                              memory_order_release);
        atomic_store_explicit(&heap->recycledGapMisses, 0U,
                              memory_order_release);
    } else if (rId != UINT32_MAX) {
        atomic_store_explicit(&heap->recycledGapMisses, 0U,
                              memory_order_release);
    } else if (countUnfitMiss) {
        atomic_fetch_add_explicit(&heap->recycledGapMisses, 1U,
                                  memory_order_acq_rel);
    }
    atomic_store_explicit(&heap->recycledGapHint, heap->recycledGapCount,
                          memory_order_release);
    mutex_unlock(&heap->regionLock);

    if (rId == UINT32_MAX) {
        return NULL;
    }
    // Gap memory was zeroed during Full STW sweep. Keep tlab->regionId =
    // UINT32_MAX so subsequent slow-path refills never bump r->top into
    // sibling gaps.
    if (tlab != NULL) {
        tlab->spanStart = sliceStart;
        __atomic_store_n(&tlab->cursor, sliceStart + alignedSize,
                         __ATOMIC_RELAXED);
        tlab->limit = sliceEnd;
        tlab->regionId = UINT32_MAX;
    }
    return (void *)sliceStart;
}

static void *allocRawMemory(HelixHeap *heap, size_t alignedSize,
                            bool *outUsedTlab) {
    if (UNLIKELY(alignedSize > heap->regionSize / 2)) {
        *outUsedTlab = false;
        if (UNLIKELY(alignedSize > heap->heapMaxBytes)) {
            HelixCollector_CollectFullSTW(heap, true, true);
            HelixHeap_ThrowOutOfMemory(heap);
        }
        uint32_t span = (uint32_t)((alignedSize + heap->regionSize - 1) >>
                                   heap->regionShift);
        if (UNLIKELY(span > heap->maxRegions)) {
            HelixCollector_CollectFullSTW(heap, true, true);
            HelixHeap_ThrowOutOfMemory(heap);
        }
        if (UNLIKELY(atomic_load_explicit(&heap->recycledGapBytes,
                                          memory_order_acquire) >=
                     heap->tlabMinRefillSize)) {
            // Humongous allocations cannot consume recycled gaps; count toward
            // unfit misses so proactive GC resumes instead of stalling.
            atomic_fetch_add_explicit(&heap->recycledGapMisses, 1U,
                                      memory_order_acq_rel);
        }
        uint64_t humEntryFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        HelixCollector_CheckTriggers(heap);
        for (int attempt = 0; attempt < 4; attempt++) {
            HelixRegion *head = HelixHeap_AllocHumongousRegions(heap, span);
            if (head != NULL) {
                return (void *)HelixRegion_Base(heap->heapBase,
                                                heap->regionShift, head->id);
            }
            if (attempt < 2) {
                handleAllocationStall(heap, span, humEntryFull, false);
            } else {
                uint64_t seenFull = atomic_load_explicit(&heap->fullGcCount,
                                                         memory_order_acquire);
                HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
            }
        }
        HelixRegion *lastTry = HelixHeap_AllocHumongousRegions(heap, span);
        if (lastTry != NULL) {
            return (void *)HelixRegion_Base(heap->heapBase, heap->regionShift,
                                            lastTry->id);
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }

    MutatorThread *self = currentMutatorThread;
    HelixAllocBuffer *tlab = self ? &self->tlab : NULL;
    uintptr_t threadSalt =
        (self != NULL) ? (uintptr_t)self : (uintptr_t)&threadSalt;

    // Fast path: bump pointer inside current thread-local Young TLAB (including
    // recycled-gap slices whose regionId is UINT32_MAX and are retired at STW).
    if (LIKELY(tlab != NULL && tlab->cursor + alignedSize <= tlab->limit)) {
        if (LIKELY(tlab->regionId == UINT32_MAX ||
                   atomic_load_explicit(
                       (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                       memory_order_relaxed) == HELIX_CSET_NONE)) {
            uintptr_t ptr = tlab->cursor;
            __atomic_store_n(&tlab->cursor, ptr + alignedSize,
                             __ATOMIC_RELAXED);
            *outUsedTlab = true;
            return (void *)ptr;
        }
        HelixMutatorThread_FlushTlabMetrics(self);
        tlab->regionId = UINT32_MAX;
    }

    size_t baseRefill = heap->tlabRefillSize;
    bool tlabValid = (tlab != NULL && tlab->regionId != UINT32_MAX &&
                      atomic_load_explicit(
                          (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                          memory_order_relaxed) == HELIX_CSET_NONE);
    size_t tlabRemaining = (tlabValid && tlab->limit > tlab->cursor)
                               ? (size_t)(tlab->limit - tlab->cursor)
                               : 0U;

    // Medium-object TLAB bypass (jemalloc Small-tcache vs Large-extent rule):
    // When an allocation overflows the active TLAB and is either medium-sized
    // (>= baseRefill / 2) or would discard a substantial remaining TLAB tail
    // (>= baseRefill / 4), claim a 512B-aligned slice directly from a Young
    // region's r->top while keeping the thread's small-object TLAB intact.
    if (UNLIKELY(alignedSize >= (baseRefill >> 1) ||
                 tlabRemaining >= (baseRefill >> 2))) {
        void *directMem = NULL;
        if (tlabValid) {
            directMem = tryDirectAllocFromYoungRegion(heap, tlab->regionId,
                                                      alignedSize, NULL);
        }
        if (directMem == NULL) {
            directMem = tryDirectAllocFromActiveYoungPool(heap, alignedSize,
                                                          threadSalt);
        }
        uint64_t medEntryFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        if (directMem == NULL) {
            directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                 alignedSize, true);
        }
        if (directMem != NULL) {
            *outUsedTlab = false;
            return directMem;
        }

        HelixCollector_CheckTriggers(heap);
        for (int attempt = 0; attempt < 4; attempt++) {
            directMem = tryDirectAllocFromActiveYoungPool(heap, alignedSize,
                                                          threadSalt);
            if (directMem == NULL) {
                directMem = allocDirectFromNewYoungRegion(heap, alignedSize,
                                                          threadSalt, false);
            }
            if (directMem == NULL) {
                directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                     alignedSize, false);
            }
            if (directMem != NULL) {
                *outUsedTlab = false;
                return directMem;
            }
            if (attempt < 2) {
                handleAllocationStall(heap, 1U, medEntryFull, true);
            } else {
                uint64_t seenFull = atomic_load_explicit(&heap->fullGcCount,
                                                         memory_order_acquire);
                HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
            }
        }
        directMem =
            allocDirectFromNewYoungRegion(heap, alignedSize, threadSalt, false);
        if (directMem == NULL) {
            directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                 alignedSize, false);
        }
        if (directMem == NULL) {
            directMem = allocDirectFromNewYoungRegion(heap, alignedSize,
                                                      threadSalt, true);
        }
        if (directMem != NULL) {
            *outUsedTlab = false;
            return directMem;
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }

    // Flush current TLAB span into allocatedBytes before refilling or switching
    // regions so `allocatedBytes + (cursor - spanStart)` stays byte-exact.
    if (self != NULL) {
        HelixMutatorThread_FlushTlabMetrics(self);
    }

    size_t tlabTarget = helixTlabTargetSize(heap, tlab);
    size_t refillSize = alignedSize > tlabTarget ? alignedSize : tlabTarget;
    if (refillSize > heap->regionSize)
        refillSize = heap->regionSize;

    // Refill another TLAB slice from the mutator's current active Young region
    // BEFORE checking region-level GC triggers so synchronous Young GC does not
    // prematurely retire a mostly-empty 1MB Young region after its first slice.
    if (tlab != NULL && tlab->regionId != UINT32_MAX) {
        HelixRegion *r = &heap->regions[tlab->regionId];
        uint32_t casRetries = 0U;
        if (atomic_load_explicit(&r->state, memory_order_acquire) ==
                HELIX_REGION_YOUNG &&
            atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                memory_order_acquire) == HELIX_CSET_NONE &&
            refillBufferFromRegion(heap, tlab, r, alignedSize, refillSize, true,
                                   &casRetries)) {
            if (UNLIKELY(casRetries >= 2U)) {
                HelixActivePool_NoteContention(heap, &heap->activeYoungPool,
                                               casRetries);
            }
            helixTlabAdvanceSize(heap, tlab, tlabTarget);
            if (tlab->cursor + alignedSize <= tlab->limit) {
                uintptr_t ptr = tlab->cursor;
                __atomic_store_n(&tlab->cursor, ptr + alignedSize,
                                 __ATOMIC_RELAXED);
                *outUsedTlab = true;
                return (void *)ptr;
            }
        }
        HelixMutatorThread_FlushTlabMetrics(self);
        tlab->regionId = UINT32_MAX;
    }

    // Try claiming a slice from the striped active Young region pool so N
    // concurrent mutators pack densely into 1..4 Young regions instead of
    // grabbing and cycle-pinning N separate Young regions.
    void *sharedMem = tryRefillFromSharedYoungRegion(heap, tlab, alignedSize,
                                                     refillSize, threadSalt);
    if (sharedMem != NULL) {
        helixTlabAdvanceSize(heap, tlab, tlabTarget);
        *outUsedTlab = true;
        return sharedMem;
    }

    // Drain pin-swept recycled gaps before checking proactive GC triggers so
    // mutators consume the freshly reclaimed headroom instead of re-triggering
    // Young/Old GC on every TLAB refill and wiping recycledGaps.
    uint64_t smallEntryFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    void *gapMem =
        tryAllocFromRecycledGaps(heap, tlab, alignedSize, refillSize, true);
    if (gapMem != NULL) {
        helixTlabAdvanceSize(heap, tlab, tlabTarget);
        *outUsedTlab = (tlab != NULL);
        return gapMem;
    }

    HelixCollector_CheckTriggers(heap);

    for (int attempt = 0; attempt < 4; attempt++) {
        sharedMem = tryRefillFromSharedYoungRegion(heap, tlab, alignedSize,
                                                   refillSize, threadSalt);
        if (sharedMem != NULL) {
            helixTlabAdvanceSize(heap, tlab, tlabTarget);
            *outUsedTlab = true;
            return sharedMem;
        }
        // Keep allowReserve=false for mutator TLABs so
        // HELIX_MIN_FREE_RESERVE_REGIONS remain available for
        // evacuation/compaction when the heap fills up.
        void *mem = allocFromBufferOrNewRegion(
            heap, tlab, &heap->activeYoungPool, threadSalt, HELIX_REGION_YOUNG,
            0, alignedSize, refillSize, false, true, true);
        if (mem == NULL) {
            mem = tryAllocFromRecycledGaps(heap, tlab, alignedSize, refillSize,
                                           false);
        }
        if (mem != NULL) {
            helixTlabAdvanceSize(heap, tlab, tlabTarget);
            *outUsedTlab = (tlab != NULL);
            return mem;
        }

        if (attempt < 2) {
            handleAllocationStall(heap, 1U, smallEntryFull, true);
        } else {
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
        }
    }

    // Try once more respecting the evacuation reserve, then recycled pin-swept
    // gaps, then (only after two Full STW GCs have failed to lift
    // freeRegionCount above the reserve, e.g. under transient conservative
    // stack pinning on tight heaps) allow dipping into the reserve so mutators
    // can allocate, unwind their frames, and release transient pins instead of
    // false-OOMing. `emergencyRegionId` stays separately reserved in
    // HELIX_REGION_RESERVED for true OOM recovery.
    void *finalMem = allocFromBufferOrNewRegion(
        heap, tlab, &heap->activeYoungPool, threadSalt, HELIX_REGION_YOUNG, 0,
        alignedSize, refillSize, false, true, true);
    if (finalMem == NULL) {
        finalMem = tryAllocFromRecycledGaps(heap, tlab, alignedSize, refillSize,
                                            false);
    }
    if (finalMem == NULL) {
        finalMem = allocFromBufferOrNewRegion(
            heap, tlab, &heap->activeYoungPool, threadSalt, HELIX_REGION_YOUNG,
            0, alignedSize, refillSize, true, true, true);
    }
    if (finalMem != NULL) {
        helixTlabAdvanceSize(heap, tlab, tlabTarget);
        *outUsedTlab = (tlab != NULL);
        return finalMem;
    }

    HelixHeap_ThrowOutOfMemory(heap);
}

static void *tryBumpInPinnedRegion(HelixHeap *heap, uint32_t rId,
                                   size_t alignedSize) {
    if (rId == UINT32_MAX || rId >= HelixHeap_CommittedRegions(heap))
        return NULL;
    HelixRegion *r = &heap->regions[rId];
    if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            HELIX_REGION_OLD ||
        atomic_load_explicit(&r->groupId, memory_order_acquire) >= 0 ||
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rId],
                             memory_order_acquire) != HELIX_CSET_NONE) {
        return NULL;
    }
    uintptr_t end = HelixRegion_End(heap->heapBase, heap->regionShift, rId);
    uintptr_t cur = atomic_load_explicit(&r->top, memory_order_relaxed);
    while (cur + alignedSize <= end) {
        if (atomic_compare_exchange_weak_explicit(
                &r->top, &cur, cur + alignedSize, memory_order_acq_rel,
                memory_order_relaxed)) {
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            zeroClaimedRange(cur, cur + alignedSize, dirty);
            return (void *)cur;
        }
    }
    return NULL;
}

static HelixRegion *allocOrReusePinnedRegion(HelixHeap *heap,
                                             size_t alignedSize,
                                             bool allowReserve) {
    // Check if another thread already installed an eligible pinned Old region
    // with room before committing a brand-new region (anti-orphan install).
    uint32_t curId =
        atomic_load_explicit(&heap->activePinnedRegionId, memory_order_acquire);
    if (curId != UINT32_MAX && curId < HelixHeap_CommittedRegions(heap)) {
        HelixRegion *existing = &heap->regions[curId];
        if (atomic_load_explicit(&existing->state, memory_order_acquire) ==
                HELIX_REGION_OLD &&
            atomic_load_explicit(&existing->groupId, memory_order_acquire) <
                0 &&
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[curId],
                                 memory_order_acquire) == HELIX_CSET_NONE) {
            uintptr_t end =
                HelixRegion_End(heap->heapBase, heap->regionShift, curId);
            uintptr_t top =
                atomic_load_explicit(&existing->top, memory_order_acquire);
            if (top + alignedSize <= end) {
                return existing;
            }
        }
    }
    HelixRegion *r =
        HelixHeap_AllocRegion(heap, HELIX_REGION_OLD, 0, allowReserve);
    if (r == NULL) {
        return NULL;
    }
    // CAS-install if slot still holds `curId` (avoids overwriting a sibling's
    // fresh pinned region under concurrent slow-path arrivals). On CAS loss,
    // return our completely empty fresh region `r` directly to the free pool
    // (no objects or metadata were ever written to `r`) and reuse the winner
    // region so concurrent BlobArray allocations never strand orphan pinned
    // regions.
    uint32_t expected = curId;
    if (!atomic_compare_exchange_strong_explicit(
            &heap->activePinnedRegionId, &expected, r->id, memory_order_acq_rel,
            memory_order_acquire)) {
        mutex_lock(&heap->regionLock);
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_OLD,
                                           HELIX_REGION_FREE);
        freeBitmapAddLocked(heap, r->id);
        atomic_fetch_add_explicit(&heap->freeRegionCount, 1,
                                  memory_order_release);
        mutex_unlock(&heap->regionLock);
        if (expected != UINT32_MAX &&
            expected < HelixHeap_CommittedRegions(heap)) {
            return &heap->regions[expected];
        }
        return NULL;
    }
    return r;
}

static void *allocPinnedMemory(HelixHeap *heap, size_t alignedSize) {
    if (alignedSize > heap->regionSize / 2) {
        bool dummy = false;
        return allocRawMemory(heap, alignedSize, &dummy);
    }
    uint32_t activeId =
        atomic_load_explicit(&heap->activePinnedRegionId, memory_order_acquire);
    void *ptr = tryBumpInPinnedRegion(heap, activeId, alignedSize);
    if (LIKELY(ptr != NULL))
        return ptr;

    if (UNLIKELY(atomic_load_explicit(&heap->recycledGapBytes,
                                      memory_order_acquire) >=
                 heap->tlabMinRefillSize)) {
        // Permanently pinned allocations need a dedicated pinned Old region and
        // cannot consume Young recycled gaps; count toward unfit misses.
        atomic_fetch_add_explicit(&heap->recycledGapMisses, 1U,
                                  memory_order_acq_rel);
    }
    uint64_t pinEntryFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    HelixCollector_CheckTriggers(heap);
    for (int attempt = 0; attempt < 4; attempt++) {
        activeId = atomic_load_explicit(&heap->activePinnedRegionId,
                                        memory_order_acquire);
        ptr = tryBumpInPinnedRegion(heap, activeId, alignedSize);
        if (ptr != NULL)
            return ptr;

        HelixRegion *r = allocOrReusePinnedRegion(heap, alignedSize, false);
        if (r != NULL) {
            ptr = tryBumpInPinnedRegion(heap, r->id, alignedSize);
            if (ptr != NULL)
                return ptr;
        }
        if (attempt < 2) {
            handleAllocationStall(heap, 1U, pinEntryFull, false);
        } else {
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
        }
    }
    HelixRegion *r = allocOrReusePinnedRegion(heap, alignedSize, true);
    if (r != NULL) {
        ptr = tryBumpInPinnedRegion(heap, r->id, alignedSize);
        if (ptr != NULL)
            return ptr;
    }
    HelixHeap_ThrowOutOfMemory(heap);
}

NOINLINE void *HelixHeap_AllocSmall(HelixHeap *heap, Rtti *rtti,
                                    size_t alignedSize) {
    // Drain any pending WeakReference callback BEFORE allocating `obj` so no
    // GC cycle or safepoint can ever run between allocation and returning to
    // the caller (preserves Initializing Store Elision and fresh-array Young
    // invariants).
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        HelixCollector_InvokePendingWeakRefCallback(heap, true);
    }
    bool usedTlab = false;
    Object *obj = UNLIKELY(HelixObject_IsIntrinsicPinned(rtti))
                      ? (Object *)allocPinnedMemory(heap, alignedSize)
                      : (Object *)allocRawMemory(heap, alignedSize, &usedTlab);
    recordAllocationPublish(heap, currentMutatorThread, obj, rtti, alignedSize,
                            usedTlab);
    return (void *)obj;
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocSmallSlow(Rtti *rtti, size_t alignedSize) {
    return HelixHeap_AllocSmall(&helixHeap, rtti, alignedSize);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *HelixHeap_AllocSlow(Rtti *rtti,
                                                         size_t alignedSize) {
    if (alignedSize > helixHeap.regionSize / 2) {
        return HelixHeap_AllocLarge(&helixHeap, rtti, alignedSize);
    }
    return HelixHeap_AllocSmall(&helixHeap, rtti, alignedSize);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocArraySlow(Rtti *rtti, size_t length, size_t stride) {
    size_t size;
    if (UNLIKELY(__builtin_mul_overflow(length, stride, &size) ||
                 __builtin_add_overflow(size, (size_t)rtti->size, &size) ||
                 size > helixHeap.heapMaxBytes)) {
        HelixCollector_CollectFullSTW(&helixHeap, true, true);
        HelixHeap_ThrowOutOfMemory(&helixHeap);
    }
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    return HelixHeap_AllocArray(&helixHeap, rtti, length, stride, size);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_CopyOfRefsSlow(Rtti *arrcls, void *srcObj, size_t srcPos,
                         size_t copyLen, size_t newLen) {
    // Keep srcObj on the C stack across HelixHeap_AllocArraySlow (which may
    // trigger a Young or Full GC) so conservative stack scanning pins srcObj's
    // region, and resolve any prior forwarding word afterward.
    volatile Object *pinnedSrc = (Object *)srcObj;
    ArrayHeader *arr = (ArrayHeader *)HelixHeap_AllocArraySlow(
        arrcls, newLen, sizeof(uintptr_t));
    if (copyLen > 0) {
        Object *resolvedSrc =
            HelixObject_ResolveForwarded((Object *)(uintptr_t)pinnedSrc);
        uintptr_t *dstSlots = (uintptr_t *)(arr + 1);
        const uintptr_t *srcSlots =
            (const uintptr_t *)((const ArrayHeader *)resolvedSrc + 1) + srcPos;
        uint8_t evacActive = atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_state.evacActive,
            memory_order_relaxed);
        HelixBarrier_CopyRefsFreshSlow(dstSlots, (void *)srcSlots, copyLen,
                                       evacActive);
    }
    return (void *)arr;
}

NOINLINE void *HelixHeap_AllocLarge(HelixHeap *heap, Rtti *rtti,
                                    size_t alignedSize) {
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        HelixCollector_InvokePendingWeakRefCallback(heap, true);
    }
    bool usedTlab = false;
    Object *obj = UNLIKELY(HelixObject_IsIntrinsicPinned(rtti))
                      ? (Object *)allocPinnedMemory(heap, alignedSize)
                      : (Object *)allocRawMemory(heap, alignedSize, &usedTlab);
    recordAllocationPublish(heap, currentMutatorThread, obj, rtti, alignedSize,
                            usedTlab);
    return (void *)obj;
}

NOINLINE void *HelixHeap_AllocArray(HelixHeap *heap, Rtti *rtti, size_t length,
                                    size_t stride, size_t alignedSize) {
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        HelixCollector_InvokePendingWeakRefCallback(heap, true);
    }
    bool usedTlab = false;
    ArrayHeader *arr =
        UNLIKELY(HelixObject_IsIntrinsicPinned(rtti))
            ? (ArrayHeader *)allocPinnedMemory(heap, alignedSize)
            : (ArrayHeader *)allocRawMemory(heap, alignedSize, &usedTlab);
    // Write length and stride BEFORE publishing in allocBitmap so concurrent GC
    // threads always observe valid array dimensions.
    arr->length = (int32_t)length;
    arr->stride = (int32_t)stride;
    recordAllocationPublish(heap, currentMutatorThread, (Object *)arr, rtti,
                            alignedSize, usedTlab);
    return (void *)arr;
}

// =============================================================================
// Exact Object Lookup via AllocBitmap (supports conservative interior pointers)
// =============================================================================
static inline size_t helixSafeAlignedObjectSize(const Object *obj,
                                                uintptr_t h) {
    size_t sz;
    if (HelixObject_IsForwardedWord(h)) {
        const Object *fwd = HelixObject_ForwardedAddr(h);
        uintptr_t fh = HelixObject_LoadHeaderAcquire(fwd);
        sz = HelixObject_SizeFromHeader(fwd, fh);
    } else {
        sz = HelixObject_SizeFromHeader(obj, h);
    }
    if (sz < sizeof(ObjectHeader)) {
        sz = sizeof(ObjectHeader);
    }
    return Helix_AlignUp(sz, HELIX_ALLOC_ALIGNMENT);
}

static inline void helixCpuPause(void) {
#if defined(__aarch64__)
    __asm__ volatile("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ volatile("pause" ::: "memory");
#else
    thread_yield();
#endif
}

static void materializeYoungRegionBitmapLocked(HelixHeap *heap,
                                               uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    if (top <= base)
        return;

    size_t gCur = HelixHeap_GranuleIndex(heap, base);
    size_t gTop = HelixHeap_GranuleIndex(heap, top);
    size_t anchorG = 0;
    while (gCur < gTop &&
           HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gTop, &anchorG)) {
        uintptr_t anchorAddr = HelixHeap_AddrForGranule(heap, anchorG);
        uintptr_t p = anchorAddr;
        size_t curWordIdx = SIZE_MAX;
        uint64_t curWordMask = 0ULL;

        while (p < top) {
            const Object *curObj = (const Object *)p;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
            if (h == 0) {
                size_t zeroG = HelixHeap_GranuleIndex(heap, p);
                if (p == anchorAddr ||
                    HelixBitmap_Test(&heap->allocBitmap, zeroG)) {
                    // Empty TLAB/snapshot anchor with no object written; clear
                    // so subsequent HELIX_BM_FULL scans never read a zero
                    // header.
                    HelixBitmap_ClearBitAtomic(&heap->allocBitmap, zeroG);
                }
                break;
            }
            if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
                h = HelixObject_LoadHeaderAcquire(curObj);
            }
            size_t g = HelixHeap_GranuleIndex(heap, p);
            size_t wIdx = g >> 6;
            uint64_t bit = 1ULL << (g & 63U);
            if (wIdx == curWordIdx) {
                curWordMask |= bit;
            } else {
                if (curWordMask != 0ULL) {
                    atomic_fetch_or_explicit(
                        &heap->allocBitmap.words[curWordIdx], curWordMask,
                        memory_order_release);
                }
                curWordIdx = wIdx;
                curWordMask = bit;
            }
            p += helixSafeAlignedObjectSize(curObj, h);
        }
        if (curWordMask != 0ULL) {
            atomic_fetch_or_explicit(&heap->allocBitmap.words[curWordIdx],
                                     curWordMask, memory_order_release);
        }
        if (p >= top)
            break;
        gCur = HelixHeap_GranuleIndex(heap, p) + 1U;
    }
}

bool HelixHeap_VerifyObjectStartInSlice(HelixHeap *heap, uint32_t regionId,
                                        const Object *obj) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    uintptr_t addr = (uintptr_t)obj;
    if (addr < base || addr >= top) {
        return false;
    }
    size_t minGranule = HelixHeap_GranuleIndex(heap, base);
    size_t targetGranule = HelixHeap_GranuleIndex(heap, addr);
    size_t foundGranule = 0;
    if (!HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule, targetGranule,
                                 &foundGranule)) {
        return false;
    }
    uintptr_t p = HelixHeap_AddrForGranule(heap, foundGranule);
    while (p <= addr && p < top) {
        const Object *curObj = (const Object *)p;
        uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
        if (h == 0) {
            return false;
        }
        if (p == addr) {
            return true;
        }
        if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
            h = HelixObject_LoadHeaderAcquire(curObj);
        }
        p += helixSafeAlignedObjectSize(curObj, h);
    }
    return false;
}

bool HelixHeap_VerifyAndMaterializeObjectStartInSlice(HelixHeap *heap,
                                                      uint32_t regionId,
                                                      const Object *obj) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    uintptr_t addr = (uintptr_t)obj;
    if (addr < base || addr >= top) {
        return false;
    }
    size_t targetGranule = HelixHeap_GranuleIndex(heap, addr);
    if (LIKELY(HelixBitmap_Test(&heap->allocBitmap, targetGranule))) {
        return true;
    }
    size_t minGranule = HelixHeap_GranuleIndex(heap, base);
    size_t foundGranule = 0;
    if (!HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule, targetGranule,
                                 &foundGranule)) {
        return false;
    }

    // Walk ONLY the local TLAB slice containing `obj` plus an 8 KB lookahead
    // window, publishing valid object starts into `allocBitmap` so sibling
    // objects in the same surviving graph hit O(1) without materializing dead
    // TLAB slices across 2-128 MB Young regions.
    uintptr_t p = HelixHeap_AddrForGranule(heap, foundGranule);
    uintptr_t lookaheadEnd = addr + (size_t)8192U;
    if (lookaheadEnd < addr || lookaheadEnd > top) {
        lookaheadEnd = top;
    }
    bool matched = false;
    size_t curWordIdx = SIZE_MAX;
    uint64_t curWordMask = 0ULL;

    while (p < lookaheadEnd) {
        const Object *curObj = (const Object *)p;
        uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
        if (h == 0) {
            break;
        }
        if (p == addr) {
            matched = true;
        }
        if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
            h = HelixObject_LoadHeaderAcquire(curObj);
        }
        size_t g = HelixHeap_GranuleIndex(heap, p);
        size_t wIdx = g >> 6;
        uint64_t bit = 1ULL << (g & 63U);
        if (wIdx == curWordIdx) {
            curWordMask |= bit;
        } else {
            if (curWordMask != 0ULL) {
                atomic_fetch_or_explicit(&heap->allocBitmap.words[curWordIdx],
                                         curWordMask, memory_order_release);
            }
            curWordIdx = wIdx;
            curWordMask = bit;
        }
        p += helixSafeAlignedObjectSize(curObj, h);
        if (!matched && p > addr) {
            break;
        }
    }
    if (curWordMask != 0ULL) {
        atomic_fetch_or_explicit(&heap->allocBitmap.words[curWordIdx],
                                 curWordMask, memory_order_release);
    }
    return matched;
}

bool HelixHeap_TryEnsureRegionBitmapMaterialized(HelixHeap *heap,
                                                 uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    if (LIKELY(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
               HELIX_BM_FULL)) {
        return true;
    }
    uint8_t expected = HELIX_BM_ANCHORS_ONLY;
    if (atomic_compare_exchange_strong_explicit(
            &r->bitmapState, &expected, HELIX_BM_MATERIALIZING,
            memory_order_acq_rel, memory_order_acquire)) {
        HelixActivePool_ClearRegion(&heap->activeYoungPool, regionId);
        materializeYoungRegionBitmapLocked(heap, regionId);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_release);
        return true;
    }
    return atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_FULL;
}

void HelixHeap_EnsureRegionBitmapMaterialized(HelixHeap *heap,
                                              uint32_t regionId) {
    if (LIKELY(HelixHeap_TryEnsureRegionBitmapMaterialized(heap, regionId))) {
        return;
    }
    HelixRegion *r = &heap->regions[regionId];
    while (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
           HELIX_BM_FULL) {
        helixCpuPause();
    }
}

Object *HelixHeap_FindObjectContainingEx(HelixHeap *heap, uintptr_t addr,
                                         bool allowAnchorBackfill) {
    if (!HelixHeap_ContainsAddr(heap, addr))
        return NULL;

    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= HelixHeap_CommittedRegions(heap))
        return NULL;

    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (HelixRegion_IsInactiveState(st)) {
        return NULL;
    }

    if (st == HELIX_REGION_HUMONGOUS_START ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        uint32_t startIdx = rIdx;
        while (startIdx > 0 &&
               atomic_load_explicit(&heap->regions[startIdx].state,
                                    memory_order_acquire) ==
                   HELIX_REGION_HUMONGOUS_CONT) {
            startIdx--;
        }
        if (atomic_load_explicit(&heap->regions[startIdx].state,
                                 memory_order_acquire) !=
            HELIX_REGION_HUMONGOUS_START) {
            return NULL;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, startIdx);
        size_t g = HelixHeap_GranuleIndex(heap, base);
        if (!HelixBitmap_Test(&heap->allocBitmap, g))
            return NULL;
        Object *obj = (Object *)base;
        uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
        if (HelixObject_IsForwardedWord(h))
            return obj;
        size_t size = HelixObject_SizeFromHeader(obj, h);
        return (addr < base + size) ? obj : NULL;
    }

    uintptr_t regionBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t regionTop = atomic_load_explicit(&r->top, memory_order_acquire);
    if (addr < regionBase || addr >= regionTop) {
        return NULL;
    }

    uintptr_t alignedAddr = addr & HELIX_ALLOC_ALIGNMENT_MASK;
    size_t minGranule = HelixHeap_GranuleIndex(heap, regionBase);
    size_t startGranule = HelixHeap_GranuleIndex(heap, alignedAddr);
    size_t foundGranule = 0;

    if (addr == alignedAddr &&
        HelixBitmap_Test(&heap->allocBitmap, startGranule)) {
        foundGranule = startGranule;
    } else if (!HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule,
                                        startGranule, &foundGranule)) {
        return NULL;
    }

    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
        HELIX_BM_FULL) {
        uintptr_t p = HelixHeap_AddrForGranule(heap, foundGranule);
        size_t lastWord = foundGranule >> 6;
        while (p <= alignedAddr && p < regionTop) {
            const Object *curObj = (const Object *)p;
            uintptr_t h = HelixObject_LoadHeaderAcquire(curObj);
            if (h == 0) {
                return NULL;
            }
            size_t sz = helixSafeAlignedObjectSize(curObj, h);
            size_t g = HelixHeap_GranuleIndex(heap, p);
            size_t wIdx = g >> 6;
            // Cache one valid object-start anchor per 512B bitmap word crossed
            // and the matched object start itself so subsequent conservative
            // scans hit O(1) instead of re-walking the whole TLAB slice.
            if (allowAnchorBackfill && wIdx != lastWord) {
                HelixBitmap_SetAtomic(&heap->allocBitmap, g);
                lastWord = wIdx;
            }
            if (addr < p + sz) {
                if (allowAnchorBackfill && g != foundGranule) {
                    HelixBitmap_SetAtomic(&heap->allocBitmap, g);
                }
                return (Object *)curObj;
            }
            p += sz;
        }
        return NULL;
    }

    uintptr_t objAddr = HelixHeap_AddrForGranule(heap, foundGranule);
    Object *obj = (Object *)objAddr;
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0)) {
        return NULL;
    }
    size_t size = helixSafeAlignedObjectSize(obj, h);

    return (addr < objAddr + size) ? obj : NULL;
}

bool HelixHeap_RegisterSpecialObject(HelixHeap *heap, Object *obj) {
    mutex_lock(&heap->specialObjectsLock);
    if (heap->specialObjectCount == heap->specialObjectCap) {
        size_t newCap =
            heap->specialObjectCap == 0 ? 32 : heap->specialObjectCap * 2;
        HelixSpecialEntry *items = (HelixSpecialEntry *)realloc(
            heap->specialObjects, newCap * sizeof(HelixSpecialEntry));
        if (items == NULL) {
            mutex_unlock(&heap->specialObjectsLock);
            GC_LOG_ERROR("Helix GC: OOM growing specialObjects to %zu entries",
                         newCap);
            return false;
        }
        heap->specialObjects = items;
        heap->specialObjectCap = newCap;
    }
    heap->specialObjects[heap->specialObjectCount].obj = obj;
    heap->specialObjects[heap->specialObjectCount].youngCleanHandle = NULL;
    heap->specialObjectCount++;
    mutex_unlock(&heap->specialObjectsLock);
    return true;
}

bool HelixHeap_RegisterSpecialObjectUnique(HelixHeap *heap, Object *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return false;
    mutex_lock(&heap->specialObjectsLock);
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        if (heap->specialObjects[i].obj == obj) {
            // Invalidate any cached Young-clean handle on explicit
            // re-registration so reused owner/handle pairs are always
            // rescanned.
            heap->specialObjects[i].youngCleanHandle = NULL;
            mutex_unlock(&heap->specialObjectsLock);
            return true;
        }
    }
    if (heap->specialObjectCount == heap->specialObjectCap) {
        size_t newCap =
            heap->specialObjectCap == 0 ? 32 : heap->specialObjectCap * 2;
        HelixSpecialEntry *items = (HelixSpecialEntry *)realloc(
            heap->specialObjects, newCap * sizeof(HelixSpecialEntry));
        if (items == NULL) {
            mutex_unlock(&heap->specialObjectsLock);
            GC_LOG_ERROR("Helix GC: OOM growing specialObjects to %zu entries",
                         newCap);
            return false;
        }
        heap->specialObjects = items;
        heap->specialObjectCap = newCap;
    }
    heap->specialObjects[heap->specialObjectCount].obj = obj;
    heap->specialObjects[heap->specialObjectCount].youngCleanHandle = NULL;
    heap->specialObjectCount++;
    mutex_unlock(&heap->specialObjectsLock);
    return true;
}

void HelixHeap_ShrinkSpecialObjectsLocked(HelixHeap *heap) {
    if (heap->specialObjectCap > 256U &&
        heap->specialObjectCount * 4U <= heap->specialObjectCap) {
        size_t targetCap = 256U;
        while (targetCap < heap->specialObjectCount * 2U) {
            targetCap *= 2U;
        }
        if (targetCap < heap->specialObjectCap) {
            HelixSpecialEntry *shrunk = (HelixSpecialEntry *)realloc(
                heap->specialObjects, targetCap * sizeof(HelixSpecialEntry));
            if (shrunk != NULL) {
                heap->specialObjects = shrunk;
                heap->specialObjectCap = targetCap;
            }
        }
    }
}

// =============================================================================
// Custom Roots, WeakSlots, ObjectTracer, and MemoryPools (JMX)
// =============================================================================
bool HelixHeap_AddCustomRoots(HelixHeap *heap, void *low, void *high) {
    HelixRootNode *node = (HelixRootNode *)malloc(sizeof(HelixRootNode));
    if (node == NULL)
        return false;
    node->low = low;
    node->high = high;
    mutex_lock(&heap->customRoots.lock);
    node->next = heap->customRoots.head;
    heap->customRoots.head = node;
    mutex_unlock(&heap->customRoots.lock);
    return true;
}

void HelixHeap_RemoveCustomRoots(HelixHeap *heap, void *low, void *high) {
    mutex_lock(&heap->customRoots.lock);
    HelixRootNode **link = &heap->customRoots.head;
    while (*link != NULL) {
        HelixRootNode *cur = *link;
        if ((uintptr_t)cur->low >= (uintptr_t)low &&
            (uintptr_t)cur->high <= (uintptr_t)high) {
            *link = cur->next;
            free(cur);
        } else {
            link = &cur->next;
        }
    }
    mutex_unlock(&heap->customRoots.lock);
}

static inline void lockWeakSlots(HelixHeap *heap) {
    while (atomic_flag_test_and_set_explicit(&heap->weakSlotsLock,
                                             memory_order_acquire)) {
        thread_yield();
    }
}

static inline void unlockWeakSlots(HelixHeap *heap) {
    atomic_flag_clear_explicit(&heap->weakSlotsLock, memory_order_release);
}

bool HelixHeap_RegisterWeakSlots(HelixHeap *heap, void **slots, size_t count) {
    lockWeakSlots(heap);
    if (heap->weakSlotRegionCount == heap->weakSlotRegionCap) {
        size_t newCap =
            heap->weakSlotRegionCap == 0 ? 4 : heap->weakSlotRegionCap * 2;
        HelixWeakSlotRegion *items = (HelixWeakSlotRegion *)realloc(
            heap->weakSlotRegions, newCap * sizeof(HelixWeakSlotRegion));
        if (items == NULL) {
            unlockWeakSlots(heap);
            return false;
        }
        heap->weakSlotRegions = items;
        heap->weakSlotRegionCap = newCap;
    }
    heap->weakSlotRegions[heap->weakSlotRegionCount++] =
        (HelixWeakSlotRegion){slots, count};
    unlockWeakSlots(heap);
    return true;
}

void HelixHeap_UnregisterWeakSlots(HelixHeap *heap, void **slots) {
    lockWeakSlots(heap);
    for (size_t i = 0; i < heap->weakSlotRegionCount; i++) {
        if (heap->weakSlotRegions[i].slots == slots) {
            heap->weakSlotRegions[i] =
                heap->weakSlotRegions[--heap->weakSlotRegionCount];
            break;
        }
    }
    if (heap->weakSlotRegionCap > 16U &&
        heap->weakSlotRegionCount * 4U <= heap->weakSlotRegionCap) {
        size_t newCap = heap->weakSlotRegionCap / 2U;
        if (newCap < 16U)
            newCap = 16U;
        HelixWeakSlotRegion *shrunk = (HelixWeakSlotRegion *)realloc(
            heap->weakSlotRegions, newCap * sizeof(HelixWeakSlotRegion));
        if (shrunk != NULL) {
            heap->weakSlotRegions = shrunk;
            heap->weakSlotRegionCap = newCap;
        }
    }
    unlockWeakSlots(heap);
}

void **scalanative_GC_trace_owned(void *owner, GC_ObjectTracerFn *ownerTracer,
                                  GC_ObjectTracerFn *anchorTracer) {
    (void)anchorTracer;
    if (owner != NULL && HelixHeap_ContainsPtr(&helixHeap, owner)) {
        owner = (void *)HelixObject_ResolveForwarded((Object *)owner);
        HelixBitmap_SetAtomic(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)owner));
    }
    if (!Rtti_HasFlag(HelixObject_SafeRtti((Object *)owner),
                      RTTI_FLAG_HAS_OBJECT_TRACER)) {
        fprintf(stderr, "Helix GC: class of owner is not flagged for tracer\n");
        abort();
    }
    GC_ObjectTracerFn *cur = NULL;
    if (!atomic_compare_exchange_strong(&helixHeap.objectTracer, &cur,
                                        ownerTracer) &&
        cur != ownerTracer) {
        fprintf(stderr, "Helix GC: only one object tracer is supported\n");
        abort();
    }
    HelixHeap_RegisterSpecialObjectUnique(&helixHeap, (Object *)owner);
    return NULL;
}

int MemoryPools_count(void) { return 2; }

const char *MemoryPools_name(int pool) {
    switch (pool) {
    case 0:
        return "Helix Young Generation";
    case 1:
        return "Helix Old Generation";
    default:
        return NULL;
    }
}

void MemoryPools_measure(PoolUsage *usage, bool lock) {
    (void)lock;
    uint64_t youngRegions =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_relaxed);
    uint64_t oldRegions =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.humongousRegionCount,
                             memory_order_relaxed);
    uint64_t freeRegions =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_relaxed) +
        (atomic_load_explicit(&helixHeap.emergencyRegionId,
                              memory_order_relaxed) != UINT32_MAX
             ? 1U
             : 0U);

    usage[0].used = youngRegions * helixHeap.regionSize;
    usage[0].committed =
        (youngRegions + freeRegions / 2) * helixHeap.regionSize;
    usage[1].used = oldRegions * helixHeap.regionSize;
    usage[1].committed =
        (oldRegions + (freeRegions - freeRegions / 2)) * helixHeap.regionSize;
}

void MemoryPools_startCollection(void) {}
void MemoryPools_endCollection(void) {}

void MemoryPools_collectionUsage(PoolUsage *usage) {
    MemoryPools_measure(usage, false);
}

#endif // SCALANATIVE_GC_HELIX
