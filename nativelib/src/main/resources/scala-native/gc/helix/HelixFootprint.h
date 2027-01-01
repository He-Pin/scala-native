#ifndef HELIX_FOOTPRINT_H
#define HELIX_FOOTPRINT_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixBackingStore.h"
#include "HelixCacheLine.h"
#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>

#ifndef HELIX_INTERNAL
#if defined(__GNUC__) || defined(__clang__)
#define HELIX_INTERNAL __attribute__((visibility("hidden")))
#else
#define HELIX_INTERNAL
#endif
#endif

#ifndef HELIX_COLD
#if defined(__GNUC__) || defined(__clang__)
#define HELIX_COLD __attribute__((cold))
#else
#define HELIX_COLD
#endif
#endif

// =============================================================================
// Helix GC Native Memory Footprint Accounting (Zero Hot-Path Overhead)
// =============================================================================
// Tracks internal cold-path subsystem allocations (current & CAS high-water
// peak bytes), mapped backing-store categories, and three-state heap physical
// page ledgers (DIRTY / MUZZY / CLEAN) without intercepting global C allocator
// symbols or adding instructions to TLAB allocation or barrier fast paths.
//
// Standalone formal verification kernels (`HELIX_FORMAL_TEST` / `__GENMC__` /
// `__CPROVER__`) compile out global accounting symbols so directly-included
// concurrent data-structure headers remain self-contained.
#if defined(HELIX_FORMAL_TEST) || defined(__GENMC__) || defined(__CPROVER__)
#define HELIX_FOOTPRINT_DISABLED 1
#endif

typedef enum HelixFootprintBucket {
    // Heap-bound internal GC buffers (work queues, chunk deques, span overflow
    // chunks, decay wheel, region free/scannable bitmaps, special objects,
    // weak slots, recycled gaps, off-heap compressed ref tables, stable refs,
    // reclaim lists, custom roots, grouping/evac scratch). Must return to 0
    // when all Helix heaps have shut down.
    HELIX_FOOTPRINT_RUNTIME_BUFFERS = 0,
    // Thread-lifecycle mutator & thread-wrapper structs (`HelixMutatorThread`,
    // `HelixWrappedThreadArgs`). Combined with RUNTIME_BUFFERS in user-facing
    // runtime buffer metrics while tracked independently so repeated heap
    // init/shutdown with a live main mutator does not false-positive.
    HELIX_FOOTPRINT_MUTATOR_NODES = 1,
    // Opt-in diagnostic & verification buffers (Perfetto trace ring,
    // AllocProfile sampling hash table & dump scratch, Verify/Checkmark
    // scratch & histogram tables, HPROF class index). Must return to 0 when
    // all Helix heaps have shut down.
    HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS = 2,
    HELIX_FOOTPRINT_BUCKET_COUNT = 3,
} HelixFootprintBucket;

// Fixed int64_t slot indices for `scalanative_GC_get_native_memory_summary`.
typedef enum HelixNativeMemoryField {
    HELIX_MEM_HEAP_RESERVED = 0,
    HELIX_MEM_HEAP_COMMITTED = 1,
    HELIX_MEM_HEAP_USED = 2,
    HELIX_MEM_HEAP_FREE_DIRTY = 3,
    HELIX_MEM_HEAP_FREE_MUZZY = 4,
    HELIX_MEM_HEAP_FREE_CLEAN = 5,
    HELIX_MEM_META_REGION_TABLE = 6,
    HELIX_MEM_META_CARD_TABLES = 7,
    HELIX_MEM_META_BITMAPS = 8,
    HELIX_MEM_META_RSETS = 9,
    HELIX_MEM_META_OTHER = 10,
    HELIX_MEM_RUNTIME_BUFFERS_CURRENT = 11,
    HELIX_MEM_RUNTIME_BUFFERS_PEAK = 12,
    HELIX_MEM_DIAGNOSTICS_CURRENT = 13,
    HELIX_MEM_DIAGNOSTICS_PEAK = 14,
    HELIX_MEM_ZONE_COUNT = 15,
    HELIX_MEM_ZONE_CLAIMED = 16,
    HELIX_MEM_ZONE_RESERVED = 17,
    HELIX_MEM_LIBC_MALLOC_USED = 18,
    HELIX_MEM_LIBC_MALLOC_COMMITTED = 19,
    HELIX_MEM_PROCESS_RSS_CURRENT = 20,
    HELIX_MEM_PROCESS_RSS_PEAK = 21,
    HELIX_MEM_THREAD_STACKS = 22,
    HELIX_MEM_OTHER_NATIVE = 23,
    HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT = 24,
} HelixNativeMemoryField;

_Static_assert(HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT == 24,
               "Helix native memory summary ABI must stay 24 int64_t slots");
_Static_assert(HELIX_MEM_META_OTHER - HELIX_MEM_META_REGION_TABLE == 4,
               "Helix metadata summary slots must stay contiguous");

// Lock-free snapshot of heap-owned footprint fields populated by `HelixHeap.c`
// so `HelixFootprint.c` stays decoupled from `ThreadUtil.h` / `<mach/mach.h>`
// typedef collisions.
typedef struct HelixHeapFootprintCore {
    bool initialized;
    uint64_t heapReservedBytes;
    uint64_t heapCommittedBytes;
    uint64_t heapUsedBytes;
    uint64_t heapFreeDirtyBytes;
    uint64_t heapFreeMuzzyBytes;
    uint64_t heapFreeCleanBytes;
    uint64_t metaBytes[HELIX_BACKING_CAT_COUNT];
} HelixHeapFootprintCore;

#if defined(HELIX_FOOTPRINT_DISABLED)

static inline void HelixFootprint_Add(HelixFootprintBucket bucket,
                                      size_t bytes) {
    (void)bucket;
    (void)bytes;
}

static inline void HelixFootprint_Sub(HelixFootprintBucket bucket,
                                      size_t bytes) {
    (void)bucket;
    (void)bytes;
}

static inline void *HelixFootprint_Malloc(HelixFootprintBucket bucket,
                                          size_t size) {
    (void)bucket;
    return malloc(size);
}

#if !defined(HELIX_FORMAL_TEST) && !defined(__GENMC__)
static inline void *HelixFootprint_Calloc(HelixFootprintBucket bucket,
                                          size_t nmemb, size_t size) {
    (void)bucket;
    return calloc(nmemb, size);
}

static inline void *HelixFootprint_Realloc(HelixFootprintBucket bucket,
                                           void *ptr, size_t oldSize,
                                           size_t newSize) {
    (void)bucket;
    (void)oldSize;
    return realloc(ptr, newSize);
}
#endif

static inline void HelixFootprint_Free(HelixFootprintBucket bucket, void *ptr,
                                       size_t size) {
    (void)bucket;
    (void)size;
    free(ptr);
}

static inline size_t HelixFootprint_RuntimeCacheLineSize(void) {
    return (size_t)HELIX_CACHE_LINE_SIZE;
}

#if !defined(HELIX_FORMAL_TEST) && !defined(__GENMC__)
static inline void *HelixFootprint_AlignedCalloc(HelixFootprintBucket bucket,
                                                 size_t alignment,
                                                 size_t size) {
    (void)bucket;
    if (size == 0U || alignment > 4096U) {
        return NULL;
    }
    size_t align = sizeof(void *);
    if (align < (size_t)HELIX_CACHE_LINE_SIZE) {
        align = (size_t)HELIX_CACHE_LINE_SIZE;
    }
    while (align < alignment) {
        align <<= 1;
    }
    if (align > 4096U) {
        return NULL;
    }
    size_t extra = (align - 1U) + sizeof(void *);
    if (size > (SIZE_MAX - extra)) {
        return NULL;
    }
    void *raw = calloc(1U, size + extra);
    if (raw == NULL) {
        return NULL;
    }
    uintptr_t base = (uintptr_t)raw + sizeof(void *);
    uintptr_t aligned =
        (base + (uintptr_t)(align - 1U)) & ~((uintptr_t)(align - 1U));
    ((void **)aligned)[-1] = raw;
    return (void *)aligned;
}

static inline void HelixFootprint_AlignedFree(HelixFootprintBucket bucket,
                                              void *ptr, size_t size) {
    (void)bucket;
    (void)size;
    if (ptr != NULL) {
        free(((void **)ptr)[-1]);
    }
}
#endif

static inline uint64_t
HelixFootprint_BucketCurrentBytes(HelixFootprintBucket bucket) {
    (void)bucket;
    return 0ULL;
}

static inline uint64_t
HelixFootprint_BucketPeakBytes(HelixFootprintBucket bucket) {
    (void)bucket;
    return 0ULL;
}

static inline uint64_t HelixFootprint_RuntimeCombinedCurrentBytes(void) {
    return 0ULL;
}

static inline uint64_t HelixFootprint_RuntimeCombinedPeakBytes(void) {
    return 0ULL;
}

static inline void HelixFootprint_AddThreadStackBytes(size_t bytes) {
    (void)bytes;
}

static inline void HelixFootprint_SubThreadStackBytes(size_t bytes) {
    (void)bytes;
}

static inline int64_t HelixFootprint_ThreadStackBytes(void) { return -1LL; }

static inline void HelixFootprint_OnHeapInit(void) {}
static inline uint32_t HelixFootprint_OnHeapShutdown(void) { return 0U; }
static inline void HelixFootprint_AfterForkChild(uint64_t survivingRuntimeBytes,
                                                 uint64_t survivingDiagBytes) {
    (void)survivingRuntimeBytes;
    (void)survivingDiagBytes;
}
static inline bool HelixFootprint_HasPendingExitPrint(void) { return false; }
static inline void HelixFootprint_ResetExitPrintLatch(void) {}

#else

extern _Atomic(uint64_t) g_helixFootprintCur[HELIX_FOOTPRINT_BUCKET_COUNT];
extern _Atomic(uint64_t) g_helixFootprintPeak[HELIX_FOOTPRINT_BUCKET_COUNT];
extern _Atomic(uint64_t) g_helixFootprintRuntimeCombinedPeak;
extern _Atomic(uint64_t) g_helixFootprintThreadStackBytes;
extern _Atomic(uint32_t) g_helixFootprintActiveHeaps;

static inline uint64_t helixFootprintSatAddU64(uint64_t a, uint64_t b) {
    return (b > (UINT64_MAX - a)) ? UINT64_MAX : (a + b);
}

static inline void helixFootprintUpdatePeak(_Atomic(uint64_t) *peakSlot,
                                            uint64_t candidate) {
    uint64_t curPeak = atomic_load_explicit(peakSlot, memory_order_relaxed);
    while (candidate > curPeak) {
        if (atomic_compare_exchange_weak_explicit(peakSlot, &curPeak, candidate,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            break;
        }
    }
}

static inline void HelixFootprint_Add(HelixFootprintBucket bucket,
                                      size_t bytes) {
    if (bytes == 0U ||
        (unsigned)bucket >= (unsigned)HELIX_FOOTPRINT_BUCKET_COUNT) {
        return;
    }
    uint64_t delta = (uint64_t)bytes;
    uint64_t next = atomic_fetch_add_explicit(&g_helixFootprintCur[bucket],
                                              delta, memory_order_relaxed) +
                    delta;
    helixFootprintUpdatePeak(&g_helixFootprintPeak[bucket], next);
    if (bucket == HELIX_FOOTPRINT_RUNTIME_BUFFERS ||
        bucket == HELIX_FOOTPRINT_MUTATOR_NODES) {
        HelixFootprintBucket other = (bucket == HELIX_FOOTPRINT_RUNTIME_BUFFERS)
                                         ? HELIX_FOOTPRINT_MUTATOR_NODES
                                         : HELIX_FOOTPRINT_RUNTIME_BUFFERS;
        uint64_t otherCur = atomic_load_explicit(&g_helixFootprintCur[other],
                                                 memory_order_relaxed);
        helixFootprintUpdatePeak(&g_helixFootprintRuntimeCombinedPeak,
                                 helixFootprintSatAddU64(next, otherCur));
    }
}

static inline void HelixFootprint_Sub(HelixFootprintBucket bucket,
                                      size_t bytes) {
    if (bytes == 0U ||
        (unsigned)bucket >= (unsigned)HELIX_FOOTPRINT_BUCKET_COUNT) {
        return;
    }
    uint64_t delta = (uint64_t)bytes;
    uint64_t cur = atomic_load_explicit(&g_helixFootprintCur[bucket],
                                        memory_order_relaxed);
    for (;;) {
        assert(cur >= delta &&
               "HelixFootprint bucket underflow (mismatched alloc/free size)");
        uint64_t desired = (cur >= delta) ? (cur - delta) : 0ULL;
        if (atomic_compare_exchange_weak_explicit(
                &g_helixFootprintCur[bucket], &cur, desired,
                memory_order_relaxed, memory_order_relaxed)) {
            break;
        }
    }
}

static inline void *HelixFootprint_Malloc(HelixFootprintBucket bucket,
                                          size_t size) {
    if (size == 0U) {
        return NULL;
    }
    void *p = malloc(size);
    if (p != NULL) {
        HelixFootprint_Add(bucket, size);
    }
    return p;
}

static inline void *HelixFootprint_Calloc(HelixFootprintBucket bucket,
                                          size_t nmemb, size_t size) {
    if (nmemb == 0U || size == 0U || size > (SIZE_MAX / nmemb)) {
        return NULL;
    }
    size_t total = nmemb * size;
    void *p = calloc(nmemb, size);
    if (p != NULL) {
        HelixFootprint_Add(bucket, total);
    }
    return p;
}

static inline void *HelixFootprint_Realloc(HelixFootprintBucket bucket,
                                           void *ptr, size_t oldSize,
                                           size_t newSize) {
    if (ptr == NULL) {
        return HelixFootprint_Malloc(bucket, newSize);
    }
    if (newSize == 0U) {
        free(ptr);
        HelixFootprint_Sub(bucket, oldSize);
        return NULL;
    }
    void *p = realloc(ptr, newSize);
    if (p != NULL) {
        if (newSize > oldSize) {
            HelixFootprint_Add(bucket, newSize - oldSize);
        } else if (oldSize > newSize) {
            HelixFootprint_Sub(bucket, oldSize - newSize);
        }
    }
    return p;
}

static inline void HelixFootprint_Free(HelixFootprintBucket bucket, void *ptr,
                                       size_t size) {
    if (ptr != NULL) {
        free(ptr);
        HelixFootprint_Sub(bucket, size);
    }
}

// Runtime host hardware cache-line probe (lazy, cached once, strictly
// >= HELIX_CACHE_LINE_SIZE and power-of-two in [HELIX_CACHE_LINE_SIZE, 256]).
// Keeps dynamic allocations (HelixMutatorThread, Chase-Lev deque pools, span
// rings) aligned to the real host CPU line even when a generic 64B binary runs
// on a 128B/256B CPU.
HELIX_INTERNAL size_t HelixFootprint_RuntimeCacheLineSize(void);

// Cross-platform cache-line-aligned zeroed allocation & free (POSIX
// `posix_memalign`, Windows `_aligned_malloc`, and zero-OS-symbol over-aligned
// `calloc` under `SCALANATIVE_GC_HELIX_NO_MMU`), accounted identically in
// `HelixFootprint`. Rounds `alignment` up to a power of two in
// `[HELIX_CACHE_LINE_SIZE, 4096]` and fails closed (`NULL`) if `alignment`
// exceeds 4096.
HELIX_INTERNAL void *HelixFootprint_AlignedCalloc(HelixFootprintBucket bucket,
                                                  size_t alignment,
                                                  size_t size);
HELIX_INTERNAL void HelixFootprint_AlignedFree(HelixFootprintBucket bucket,
                                               void *ptr, size_t size);

static inline uint64_t
HelixFootprint_BucketCurrentBytes(HelixFootprintBucket bucket) {
    if ((unsigned)bucket >= (unsigned)HELIX_FOOTPRINT_BUCKET_COUNT) {
        return 0ULL;
    }
    return atomic_load_explicit(&g_helixFootprintCur[bucket],
                                memory_order_acquire);
}

static inline uint64_t
HelixFootprint_BucketPeakBytes(HelixFootprintBucket bucket) {
    if ((unsigned)bucket >= (unsigned)HELIX_FOOTPRINT_BUCKET_COUNT) {
        return 0ULL;
    }
    return atomic_load_explicit(&g_helixFootprintPeak[bucket],
                                memory_order_acquire);
}

static inline uint64_t HelixFootprint_RuntimeCombinedCurrentBytes(void) {
    uint64_t rt = atomic_load_explicit(
        &g_helixFootprintCur[HELIX_FOOTPRINT_RUNTIME_BUFFERS],
        memory_order_acquire);
    uint64_t mut = atomic_load_explicit(
        &g_helixFootprintCur[HELIX_FOOTPRINT_MUTATOR_NODES],
        memory_order_acquire);
    return helixFootprintSatAddU64(rt, mut);
}

static inline uint64_t HelixFootprint_RuntimeCombinedPeakBytes(void) {
    return atomic_load_explicit(&g_helixFootprintRuntimeCombinedPeak,
                                memory_order_acquire);
}

static inline void HelixFootprint_AddThreadStackBytes(size_t bytes) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)bytes;
#else
    if (bytes > 0U) {
        atomic_fetch_add_explicit(&g_helixFootprintThreadStackBytes,
                                  (uint64_t)bytes, memory_order_relaxed);
    }
#endif
}

static inline void HelixFootprint_SubThreadStackBytes(size_t bytes) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)bytes;
#else
    if (bytes == 0U) {
        return;
    }
    uint64_t delta = (uint64_t)bytes;
    uint64_t cur = atomic_load_explicit(&g_helixFootprintThreadStackBytes,
                                        memory_order_relaxed);
    for (;;) {
        uint64_t desired = (cur >= delta) ? (cur - delta) : 0ULL;
        if (atomic_compare_exchange_weak_explicit(
                &g_helixFootprintThreadStackBytes, &cur, desired,
                memory_order_relaxed, memory_order_relaxed)) {
            break;
        }
    }
#endif
}

static inline int64_t HelixFootprint_ThreadStackBytes(void) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    return -1LL;
#else
    uint64_t bytes = atomic_load_explicit(&g_helixFootprintThreadStackBytes,
                                          memory_order_acquire);
    return (bytes > 0ULL && bytes <= (uint64_t)INT64_MAX) ? (int64_t)bytes
                                                          : -1LL;
#endif
}

HELIX_INTERNAL void HelixFootprint_OnHeapInit(void);
HELIX_INTERNAL uint32_t HelixFootprint_OnHeapShutdown(void);
HELIX_INTERNAL void
HelixFootprint_AfterForkChild(uint64_t survivingRuntimeBytes,
                              uint64_t survivingDiagBytes);

// Implemented in HelixHeap.c so HelixFootprint.c never includes HelixHeap.h /
// ThreadUtil.h (avoiding <mach/mach.h> typedef collisions on Apple platforms).
HELIX_INTERNAL void
HelixHeap_ReadGlobalFootprintCore(HelixHeapFootprintCore *outCore);

// Snapshot & zero-allocation stack formatter APIs (exposed via ScalaNativeGC.h
// and usable from OOM/exit/Perfetto slow paths).
HELIX_INTERNAL bool HelixFootprint_GetSummary(int64_t *outFields,
                                              size_t fieldCount,
                                              bool includeExternalProbes);
HELIX_INTERNAL HELIX_COLD size_t HelixFootprint_FormatSummary(
    char *outBuf, size_t outBufLen, bool includeExternalProbes);
HELIX_INTERNAL void HelixFootprint_MaybePrintOnExit(void);
HELIX_INTERNAL bool HelixFootprint_HasPendingExitPrint(void);
HELIX_INTERNAL void HelixFootprint_ResetExitPrintLatch(void);
HELIX_INTERNAL void HelixFootprint_MaybePrintOnOom(void);
HELIX_INTERNAL void HelixFootprint_ResetOomPrintLatch(void);

#endif // HELIX_FOOTPRINT_DISABLED

#endif // defined(SCALANATIVE_GC_HELIX)
#endif // HELIX_FOOTPRINT_H
