#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixHeapInternal.h"
#include "HelixSimd.h"
#include "HelixSynchronizer.h"
#include "shared/Log.h"
#include <stdlib.h>
#include <string.h>
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include "shared/MemoryInfo.h"
#ifndef _WIN32
#include <sys/mman.h>
#else
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#endif
#ifdef __APPLE__
#include <mach/vm_statistics.h>
#endif
#ifdef __linux__
#include "shared/MemoryMap.h"
#include <errno.h>
#endif
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
// Runtime probe for anonymous-page zeroing semantics of Linux MADV_DONTNEED.
// Bare-metal Linux zeroes private anonymous pages on MADV_DONTNEED, allowing
// Helix to reset `r->dirtyLimit = base` and skip user-space re-zeroing on
// reuse. However, Linux translation/sandbox layers (e.g. Rosetta-for-Linux,
// QEMU-user, gVisor) can return 0 from MADV_DONTNEED without discarding page
// contents; clearing `dirtyLimit` there leaves stale object/forwarding words
// across TLAB boundaries and corrupts the heap. Probe a 2-page mapping once
// lazily outside `regionLock` on first decay and fall back to MUZZY semantics
// (preserving `dirtyLimit`) if pages are not actually zeroed.
static bool helixLinuxMadvDontNeedZeroes(void) {
    static _Atomic(int) cached = 0; // 0 = unprobed, 1 = zeroes, -1 = preserves
    int state = atomic_load_explicit(&cached, memory_order_acquire);
    if (LIKELY(state != 0)) {
        return state > 0;
    }
    int savedErrno = errno;
    size_t pageSize = (size_t)getPageSize();
    if (pageSize < sizeof(uint64_t)) {
        pageSize = 4096U;
    }
    size_t probeSize = pageSize * 2U;
    void *probe = (void *)memoryMap(probeSize);
    if (probe == NULL) {
        errno = savedErrno;
        return false; // Fail-closed without caching transient mmap failure.
    }
    volatile uint64_t *words = (volatile uint64_t *)probe;
    size_t pageWords = pageSize / sizeof(uint64_t);
    size_t lastIdx = (probeSize / sizeof(uint64_t)) - 1U;
    words[0] = 0xDEADBEEFCAFEBABEULL;
    words[pageWords - 1U] = 0x0123456789ABCDEFULL;
    words[pageWords] = 0xFEDCBA9876543210ULL;
    words[lastIdx] = 0xCAFEBABEDEADBEEFULL;
    int rc = madvise(probe, probeSize, MADV_DONTNEED);
    bool zeroes =
        (rc == 0 && words[0] == 0ULL && words[pageWords - 1U] == 0ULL &&
         words[pageWords] == 0ULL && words[lastIdx] == 0ULL);
    (void)memoryUnmap(probe, probeSize);
    if (rc != 0) {
        // Transient madvise error (e.g. ENOMEM/EAGAIN): fail-closed without
        // permanently poisoning `cached`.
        errno = savedErrno;
        return false;
    }
    int desired = zeroes ? 1 : -1;
    int expected = 0;
    if (atomic_compare_exchange_strong_explicit(&cached, &expected, desired,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        if (!zeroes) {
            GC_LOG_WARN("Helix GC: MADV_DONTNEED did not zero anonymous pages; "
                        "preserving dirtyLimit for safe reuse");
        }
        errno = savedErrno;
        return zeroes;
    }
    errno = savedErrno;
    return expected > 0;
}
#endif

// =============================================================================
// Two-Stage Physical Page Decay (DIRTY -> MUZZY -> CLEAN) & Tail Shrinking
// =============================================================================
static uint32_t helixComputeDecayWarmFloor(const HelixHeap *heap,
                                           bool aggressive) {
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t minKeep = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    uint32_t usedR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    return HelixPlatform_ComputeDecayWarmFloor(
        heap->platform, heap->powerMode == HELIX_POWER_MODE_ECO, aggressive,
        heap->minHeapSize >= heap->maxHeapSize, committed, minKeep, usedR);
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(_WIN32)
#if !defined(MAP_ANONYMOUS) && defined(MAP_ANON)
#define MAP_ANONYMOUS MAP_ANON
#endif
#endif

static bool helixCanPromoteMuzzyToClean(const HelixHeap *heap) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)heap;
    return false;
#elif defined(__linux__)
    if (heap->backingStore != NULL &&
        (!heap->backingStore->supportsVirtualOvercommit ||
         !heap->backingStore->supportsPageRelease)) {
        return false;
    }
    return helixLinuxMadvDontNeedZeroes();
#elif defined(_WIN32)
    return heap->backingStore != NULL &&
           heap->backingStore->supportsVirtualOvercommit &&
           heap->backingStore->supportsPageRelease &&
           heap->backingStore->commit != NULL;
#elif defined(MAP_FIXED) && defined(MAP_ANONYMOUS)
    return heap->backingStore == NULL ||
           (heap->backingStore->supportsVirtualOvercommit &&
            heap->backingStore->supportsPageRelease);
#else
    (void)heap;
    return false;
#endif
}

static size_t helixRegionReleaseLen(const HelixHeap *heap, uintptr_t base,
                                    uintptr_t dirty, bool wasPretouched) {
    size_t len = wasPretouched ? heap->regionSize : (size_t)(dirty - base);
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#if defined(_WIN32)
    static size_t winPageSize = 0U;
    size_t pageSize = winPageSize;
    if (UNLIKELY(pageSize == 0U)) {
        SYSTEM_INFO info;
        GetSystemInfo(&info);
        pageSize = (size_t)info.dwPageSize;
        winPageSize = pageSize;
    }
#else
    size_t pageSize = (size_t)getPageSize();
#endif
    if (pageSize > 1U && (pageSize & (pageSize - 1U)) == 0U) {
        len = Helix_AlignUp(len, pageSize);
        if (len > heap->regionSize) {
            len = heap->regionSize;
        }
    }
#endif
    return len;
}

typedef enum HelixReleaseMode {
    HELIX_RELEASE_SKIP = 0,
    HELIX_RELEASE_CLEAN = 1,
    HELIX_RELEASE_MUZZY = 2
} HelixReleaseMode;

static HelixReleaseMode helixClassifyRegionRelease(const HelixHeap *heap,
                                                   uint32_t id, bool aggressive,
                                                   bool canPromoteClean) {
    const HelixRegion *r = &heap->regions[id];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, id);
    uintptr_t dirty =
        atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
    bool wasPretouched = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
    if (dirty <= base && !wasPretouched) {
        return HELIX_RELEASE_SKIP;
    }
    if (aggressive || r->decayState == HELIX_REGION_DECAY_MUZZY ||
        (wasPretouched && dirty <= base && canPromoteClean)) {
        if (canPromoteClean) {
            return HELIX_RELEASE_CLEAN;
        }
        return (r->decayState != HELIX_REGION_DECAY_MUZZY || wasPretouched)
                   ? HELIX_RELEASE_MUZZY
                   : HELIX_RELEASE_SKIP;
    }
    return HELIX_RELEASE_MUZZY;
}

static void helixApplyRangeReleaseResult(HelixHeap *heap, uint32_t startId,
                                         uint32_t count, bool released,
                                         bool zeroedClean) {
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t id = startId + k;
        HelixRegion *r = &heap->regions[id];
        if (released) {
            if (zeroedClean) {
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                atomic_store_explicit(&r->dirtyLimit, base,
                                      memory_order_release);
                r->decayState = HELIX_REGION_DECAY_CLEAN;
            } else {
                r->decayState = HELIX_REGION_DECAY_MUZZY;
            }
            HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_PRETOUCHED |
                                         HELIX_REGION_FLAG_THP_COLLAPSED);
        }
        r->idleCycles = 0;
    }
}

static bool helixAdviseRangeOS(void *base, size_t len, HelixReleaseMode mode,
                               bool canPromoteClean, bool *outZeroedClean) {
    *outZeroedClean = false;
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)base;
    (void)len;
    (void)mode;
    (void)canPromoteClean;
    return false;
#elif defined(__linux__)
    if (mode == HELIX_RELEASE_CLEAN) {
        if (madvise(base, len, MADV_DONTNEED) == 0) {
            *outZeroedClean = canPromoteClean;
            return true;
        }
        return false;
    }
#ifdef MADV_FREE
    if (madvise(base, len, MADV_FREE) == 0) {
        return true;
    }
#endif
    if (madvise(base, len, MADV_DONTNEED) == 0) {
        *outZeroedClean = canPromoteClean;
        return true;
    }
    return false;
#elif defined(__APPLE__)
    if (mode == HELIX_RELEASE_CLEAN && canPromoteClean) {
        // Stage-2 CLEAN hard release: atomically replace backing pages with
        // fresh demand-zero anonymous pages without leaving an unmapped hole,
        // preserving `HELIX_VM_TAG_HEAP` (247) for `vmmap` / Instruments.
#if defined(VM_MAKE_TAG) && !defined(__clang_analyzer__)
        int mmapFd = (int)VM_MAKE_TAG(HELIX_VM_TAG_HEAP);
#else
        int mmapFd = -1;
#endif
        if (mmap(base, len, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, mmapFd, 0) == base) {
            *outZeroedClean = true;
            return true;
        }
        return false;
    }
    // Stage-1 MUZZY: MADV_FREE_REUSABLE lowers macOS phys_footprint while
    // keeping zero-fault resident rescue until Stage-2 promotion or pressure.
    return madvise(base, len, MADV_FREE_REUSABLE) == 0;
#elif defined(_WIN32)
    if (mode == HELIX_RELEASE_CLEAN && canPromoteClean) {
        // Stage-2 CLEAN hard decommit: releases Windows Commit Charge; paired
        // with `helix_ensureCleanSpanCommitted` (`MEM_COMMIT`) upon reuse.
        if (VirtualFree(base, len, MEM_DECOMMIT) != 0) {
            *outZeroedClean = true;
            return true;
        }
        return false;
    }
    return VirtualAlloc(base, len, MEM_RESET, PAGE_READWRITE) != NULL;
#elif defined(MAP_FIXED) && defined(MAP_ANONYMOUS)
    if (mode == HELIX_RELEASE_CLEAN && canPromoteClean) {
        if (mmap(base, len, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) == base) {
            *outZeroedClean = true;
            return true;
        }
        return false;
    }
#ifdef MADV_FREE
    return madvise(base, len, MADV_FREE) == 0;
#else
    return true;
#endif
#else
    (void)base;
    (void)len;
    (void)mode;
    (void)canPromoteClean;
    return true;
#endif
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
// Non-unmapping, reader-safe anonymous metadata tail page release for shrunk
// RECLAIMING region ranges `[startId, startId + runLen)`. Always aligns start
// UP and end DOWN to OS page boundaries strictly inside the shrunk range so no
// active `[0, startId)` or `[startId + runLen, maxRegions)` metadata byte is
// ever touched, and preserves Linux `MPOL_INTERLEAVE` VMA policy & Windows
// committed address space.
static void helixAdviseMetadataTailSliceOS(const HelixHeap *heap, void *base,
                                           size_t startByte, size_t endByte,
                                           size_t pageSize) {
    if (base == NULL || endByte <= startByte || pageSize < 4096U ||
        (pageSize & (pageSize - 1U)) != 0U) {
        return;
    }
    if (heap->backingStore == NULL ||
        !heap->backingStore->supportsVirtualOvercommit) {
        return;
    }
    uintptr_t rawStart = (uintptr_t)base + startByte;
    uintptr_t rawEnd = (uintptr_t)base + endByte;
    if (rawEnd <= rawStart) {
        return;
    }
    uintptr_t pageStart = Helix_AlignUp(rawStart, pageSize);
    uintptr_t pageEnd = rawEnd & ~(uintptr_t)(pageSize - 1U);
    if (pageEnd <= pageStart) {
        return;
    }
    size_t len = (size_t)(pageEnd - pageStart);
#if defined(__linux__)
    (void)madvise((void *)pageStart, len, MADV_DONTNEED);
#elif defined(__APPLE__)
    (void)madvise((void *)pageStart, len, MADV_FREE_REUSABLE);
#elif defined(_WIN32)
    (void)VirtualAlloc((void *)pageStart, len, MEM_RESET, PAGE_READWRITE);
#elif defined(MADV_FREE)
    (void)madvise((void *)pageStart, len, MADV_FREE);
#else
    (void)len;
#endif
}
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

static void helixReleaseMetadataTailRange(const HelixHeap *heap,
                                          uint32_t startId, uint32_t runLen) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)heap;
    (void)startId;
    (void)runLen;
#else
    if (heap == NULL || runLen == 0U || heap->backingStore == NULL ||
        !heap->backingStore->supportsVirtualOvercommit) {
        return;
    }
    if (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire)) {
        return;
    }
    size_t pageSize = (size_t)getPageSize();
    if (pageSize < 4096U) {
        pageSize = 4096U;
    }
    uint32_t endId = startId + runLen;
    size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
    size_t cardStart = (size_t)startId * cardsPerRegion;
    size_t cardEnd = (size_t)endId * cardsPerRegion;
    size_t granulesPerRegion =
        heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t granStart = (size_t)startId * granulesPerRegion;
    size_t granEnd = (size_t)endId * granulesPerRegion;

    // Core per-region bitmaps & immutable card-table backing (always mapped).
    helixAdviseMetadataTailSliceOS(heap, heap->allocBitmap.words,
                                   granStart >> 3, granEnd >> 3, pageSize);
    helixAdviseMetadataTailSliceOS(heap, heap->pinBitmap.words, granStart >> 3,
                                   granEnd >> 3, pageSize);
    helixAdviseMetadataTailSliceOS(heap, heap->cardBackingInit, cardStart,
                                   cardEnd, pageSize);

    if (atomic_load_explicit(&heap->youngMetadataReady, memory_order_acquire)) {
        helixAdviseMetadataTailSliceOS(heap, heap->cardBackingYoung, cardStart,
                                       cardEnd, pageSize);
    }
    if (atomic_load_explicit(&heap->youngPinProbeReady, memory_order_acquire)) {
        helixAdviseMetadataTailSliceOS(heap, heap->youngPinLiveBitmap.words,
                                       granStart >> 3, granEnd >> 3, pageSize);
    }
    if (atomic_load_explicit(&heap->oldMetadataReady, memory_order_acquire)) {
        helixAdviseMetadataTailSliceOS(heap, heap->liveBitmap.words,
                                       granStart >> 3, granEnd >> 3, pageSize);
        helixAdviseMetadataTailSliceOS(heap, heap->scannedBitmap.words,
                                       granStart >> 3, granEnd >> 3, pageSize);
        size_t spansPerRegion = heap->regionSize >> HELIX_SPAN_SHIFT;
        size_t spanStart = (size_t)startId * spansPerRegion;
        size_t spanEnd = (size_t)endId * spansPerRegion;
        helixAdviseMetadataTailSliceOS(heap, (void *)heap->spanQueueState,
                                       spanStart * sizeof(uint16_t),
                                       spanEnd * sizeof(uint16_t), pageSize);
        for (int ci = 0; ci < 4; ci++) {
            helixAdviseMetadataTailSliceOS(heap, heap->cardBackingOld[ci],
                                           cardStart, cardEnd, pageSize);
        }
        helixAdviseMetadataTailSliceOS(heap, (void *)heap->crdt.entries,
                                       cardStart * sizeof(uint32_t),
                                       cardEnd * sizeof(uint32_t), pageSize);
        uint32_t readyMask = atomic_load_explicit(&heap->groupRSetReadyMask,
                                                  memory_order_acquire);
        for (uint32_t g = 0U; g < HELIX_MAX_GROUPS; g++) {
            if ((readyMask & (1U << g)) != 0U) {
                helixAdviseMetadataTailSliceOS(heap, heap->groupRSets[g].words,
                                               cardStart >> 3, cardEnd >> 3,
                                               pageSize);
            }
        }
    }
#endif
}

// Level 3 body: release backing physical pages for a contiguous run of
// RECLAIMING regions `[startId, startId + runLen)`. Coalesces adjacent regions
// sharing the same OS release mode into a single `madvise` /
// `VirtualAlloc(MEM_RESET)` call (eliminating Linux 2 MiB THP page splits on
// aligned free blocks and cutting kernel VM-lock syscalls by 2-64x across
// macOS, Linux, and Windows).
static NOINLINE void helixReleaseContiguousRangeBody(HelixHeap *heap,
                                                     uint32_t startId,
                                                     uint32_t runLen,
                                                     bool aggressive,
                                                     bool releaseMetaTail) {
    bool dontNeedZeroes = helixCanPromoteMuzzyToClean(heap);
    uint32_t pos = 0U;
    while (pos < runLen) {
        uint32_t curId = startId + pos;
        HelixReleaseMode mode =
            helixClassifyRegionRelease(heap, curId, aggressive, dontNeedZeroes);
        if (mode == HELIX_RELEASE_SKIP) {
            HelixRegion *r = &heap->regions[curId];
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, curId);
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            bool wasPretouched =
                HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
            if (dirty <= base && !wasPretouched) {
                r->decayState = HELIX_REGION_DECAY_CLEAN;
            }
            r->idleCycles = 0;
            pos++;
            continue;
        }

        uint32_t subEnd = pos + 1U;
        while (subEnd < runLen &&
               helixClassifyRegionRelease(heap, startId + subEnd, aggressive,
                                          dontNeedZeroes) == mode) {
            subEnd++;
        }
        uint32_t subCount = subEnd - pos;
        uintptr_t runBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, curId);
        uint32_t lastId = startId + subEnd - 1U;
        HelixRegion *lastR = &heap->regions[lastId];
        uintptr_t lastBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, lastId);
        uintptr_t lastDirty =
            atomic_load_explicit(&lastR->dirtyLimit, memory_order_acquire);
        bool lastPretouched =
            HelixRegion_HasFlag(lastR, HELIX_REGION_FLAG_PRETOUCHED);
        size_t tailLen =
            helixRegionReleaseLen(heap, lastBase, lastDirty, lastPretouched);
        size_t totalLen = (size_t)(subCount - 1U) * heap->regionSize + tailLen;

        bool zeroedClean = false;
        if (helixAdviseRangeOS((void *)runBase, totalLen, mode, dontNeedZeroes,
                               &zeroedClean)) {
            helixApplyRangeReleaseResult(heap, curId, subCount, true,
                                         zeroedClean);
            if (subCount > 1U) {
                atomic_fetch_add_explicit(&heap->coalescedDecaySyscallsSaved,
                                          (uint64_t)(subCount - 1U),
                                          memory_order_relaxed);
            }
        } else if (subCount > 1U) {
            // Fallback per-region if a coalesced OS advise fails transiently.
            for (uint32_t k = 0U; k < subCount; k++) {
                uint32_t id = curId + k;
                HelixRegion *r = &heap->regions[id];
                uintptr_t b =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                uintptr_t d =
                    atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
                bool pt = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                size_t l = helixRegionReleaseLen(heap, b, d, pt);
                bool zc = false;
                bool ok =
                    helixAdviseRangeOS((void *)b, l, mode, dontNeedZeroes, &zc);
                helixApplyRangeReleaseResult(heap, id, 1U, ok, zc);
            }
        } else {
            helixApplyRangeReleaseResult(heap, curId, 1U, false, false);
        }
        pos = subEnd;
    }
    if (releaseMetaTail) {
        helixReleaseMetadataTailRange(heap, startId, runLen);
    }
}

// Level 2 of the Unmanaged `madvise` / `VirtualAlloc(MEM_RESET)` stack
// boundary (mirroring `helixZeroHumongousSpanBoundary`): keeps Level 3's
// kernel syscall frame (`runBase`, `totalLen`) strictly below `selfT->stackTop`
// so mutator-initiated decay / tail-shrink never blocks concurrent STW TTSP on
// multi-ms kernel TLB shootdowns and never exposes adjacent region bases to
// conservative STW root scanning. Safe because `regionLock` is unlocked and
// every region in `[startId, startId + runLen)` is held in
// `HELIX_REGION_RECLAIMING` state.
static NOINLINE NO_SANITIZE_ADDRESS void
helixReleaseContiguousRangeBoundary(MutatorThread *selfT, HelixHeap *heap,
                                    uint32_t startId, uint32_t runLen,
                                    bool aggressive, bool releaseMetaTail) {
    intptr_t frameTop = HELIX_CURRENT_FRAME_ADDRESS();
    assert((frameTop & HELIX_MUTATOR_ADMITTING_TAG) == 0);
    HelixMutatorThread_CaptureAsanFakeStack(selfT);
    atomic_store_explicit(&selfT->stackTop, frameTop, memory_order_release);
    // Full Fsc Dekker fence ordering BOTH `stackTop` and `state` stores ahead
    // of `HelixSynchronizer_ttspActive` load (paired with coordinator's
    // `fence(seq_cst) -> IsAtSafepoint`, verified under RC11 & ARMv8).
    atomic_store_explicit(&selfT->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_relaxed))) {
        HelixSynchronizer_NotifyMutatorSafepoint(selfT);
    }
    helixReleaseContiguousRangeBody(heap, startId, runLen, aggressive,
                                    releaseMetaTail);
    HelixMutatorThread_Admit(selfT);
    // Prevent sibling/tail-call optimization of `Admit` so Level 2's frame
    // stays live until `selfT->stackTop` is cleared back to Managed (0).
    atomic_signal_fence(memory_order_seq_cst);
}

static NOINLINE void helixReleaseContiguousRangeEx(HelixHeap *heap,
                                                   uint32_t startId,
                                                   uint32_t runLen,
                                                   bool aggressive,
                                                   bool releaseMetaTail) {
    MutatorThread *selfT = currentMutatorThread;
    if (selfT != NULL &&
        atomic_load_explicit(&selfT->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        HelixMutatorThread_PreFlushSatb(selfT);
        SpillCalleeSavedRegisters();
        RegistersCapture(selfT->registersBuffer);
        helixReleaseContiguousRangeBoundary(selfT, heap, startId, runLen,
                                            aggressive, releaseMetaTail);
        // Scrub `registersBuffer` strictly AFTER `Admit` has returned this
        // thread to `Managed` state (so no concurrent STW can read it while
        // zeroing, and preventing tail-call collapse of Level 1 -> Level 2).
        memset(&selfT->registersBuffer, 0, sizeof(selfT->registersBuffer));
    } else {
        helixReleaseContiguousRangeBody(heap, startId, runLen, aggressive,
                                        releaseMetaTail);
    }
}

static NOINLINE void helixReleaseContiguousRange(HelixHeap *heap,
                                                 uint32_t startId,
                                                 uint32_t runLen,
                                                 bool aggressive) {
    helixReleaseContiguousRangeEx(heap, startId, runLen, aggressive, false);
}

static void helixSortRegionBatchAscending(uint32_t *ids, uint32_t count) {
    for (uint32_t i = 1U; i < count; i++) {
        uint32_t key = ids[i];
        uint32_t j = i;
        while (j > 0U && ids[j - 1U] > key) {
            ids[j] = ids[j - 1U];
            j--;
        }
        ids[j] = key;
    }
}

static void helixReleaseBatchCoalesced(HelixHeap *heap, uint32_t *ids,
                                       uint32_t count, bool aggressive) {
    if (count == 0U) {
        return;
    }
    if (count > 1U) {
        helixSortRegionBatchAscending(ids, count);
    }
    uint32_t i = 0U;
    while (i < count) {
        uint32_t j = i + 1U;
        while (j < count && ids[j] == ids[j - 1U] + 1U) {
            j++;
        }
        HelixSynchronizer_YieldIfStwActive();
        helixReleaseContiguousRange(heap, ids[i], j - i, aggressive);
        i = j;
    }
}

bool HelixHeap_HasDecayableFreeRegions(HelixHeap *heap) {
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        return false;
    }
    uint32_t warmFloor = helixComputeDecayWarmFloor(heap, false);
    uint32_t hotCount = 0U;
    bool hasColdDecayable = false;
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    bool checkMuzzy = helixCanPromoteMuzzyToClean(heap);
#endif

    mutex_lock(&heap->regionLock);
    hotCount =
        atomic_load_explicit(&heap->hotFreeMag.count, memory_order_relaxed);
    if (hotCount > warmFloor) {
        mutex_unlock(&heap->regionLock);
        return true;
    }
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
    uint32_t warmSeen = hotCount;
    for (uint32_t w = 0; w < wordLimit && !hasColdDecayable; w++) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        if (checkMuzzy) {
            uint64_t mBits = heap->freeMuzzyBitmap[w];
            if (mBits != 0ULL &&
                ((w << 6) + (uint32_t)__builtin_ctzll(mBits)) < committed) {
                hasColdDecayable = true;
                break;
            }
        }
#endif
        uint64_t bits = heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w];
        while (bits != 0ULL) {
            uint32_t id = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            bits &= bits - 1ULL;
            if (id >= committed) {
                break;
            }
            HelixRegion *r = &heap->regions[id];
            if (r->decayState == HELIX_REGION_DECAY_CLEAN &&
                HelixRegion_HasFlagRelaxed(r, HELIX_REGION_FLAG_PRETOUCHED)) {
                if (warmSeen < warmFloor) {
                    warmSeen++;
                } else {
                    hasColdDecayable = true;
                    break;
                }
            }
        }
    }
    mutex_unlock(&heap->regionLock);
    return hasColdDecayable;
}

// Lazily allocate and seed `heap->decayWheel` on the first non-aggressive
// decay pass (0 bytes allocated on Playdate / NO_MMU or short-lived CLIs that
// never decay).
static void helixEnsureDecayWheel(HelixHeap *heap) {
    mutex_lock(&heap->regionLock);
    if (heap->decayWheel.nodes != NULL || heap->maxRegions == 0U) {
        mutex_unlock(&heap->regionLock);
        return;
    }
    uint32_t maxR = heap->maxRegions;
    mutex_unlock(&heap->regionLock);

    HelixDecayNode *nodes = (HelixDecayNode *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, maxR, sizeof(HelixDecayNode));
    if (nodes == NULL) {
        return; // Fall back cleanly to linear freeHotBitmap scan on OOM.
    }

    mutex_lock(&heap->regionLock);
    if (heap->decayWheel.nodes != NULL) {
        mutex_unlock(&heap->regionLock);
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, nodes,
                            (size_t)maxR * sizeof(HelixDecayNode));
        return;
    }
    uint64_t initNs = helixMonotonicNowNs();
    HelixDecayWheel_Init(&heap->decayWheel, nodes, maxR, initNs);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t wordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t bits = heap->freeHotBitmap[w];
        while (bits != 0ULL) {
            uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(bits);
            bits = HelixSwar_ClearLowestBit64(bits);
            uint32_t id = (w << 6) + bitIdx;
            if (id >= committed) {
                break;
            }
            uint8_t ticks = helixDecayGraceTicksLocked(heap, committed, id);
            uint64_t delayNs = (uint64_t)ticks * HELIX_IDLE_DECAY_INTERVAL_NS;
            uint64_t expireNs = (delayNs > UINT64_MAX - initNs)
                                    ? UINT64_MAX
                                    : (initNs + delayNs);
            HelixDecayWheel_Schedule(&heap->decayWheel, id, expireNs,
                                     ticks > 2U);
        }
    }
    mutex_unlock(&heap->regionLock);
}

// Compute the lowest-address warm-floor cutoff ID strictly from
// `freeHotBitmap` (0 `HelixRegion` descriptor reads; ~80 ns even on 128 GiB).
// Regions with `id < cutoff` are inside the lowest `warmFloor` hot free IDs;
// regions with `id >= cutoff` are excess tail candidates eligible for decay.
static uint32_t helixComputeWarmCutoffIdLocked(const HelixHeap *heap,
                                               uint32_t committed,
                                               uint32_t warmFloor,
                                               uint32_t *outHotCount) {
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t totalHot = 0U;
    uint32_t cutoff = (warmFloor == 0U) ? 0U : committed;
    bool foundCutoff = (warmFloor == 0U);
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t bits = heap->freeHotBitmap[w];
        if (w + 1U == wordLimit && (committed & 63U) != 0U) {
            bits &= ((1ULL << (committed & 63U)) - 1ULL);
        }
        uint32_t pop = (uint32_t)HelixSwar_Popcount64(bits);
        if (!foundCutoff && totalHot + pop > warmFloor) {
            uint32_t rem = warmFloor - totalHot;
            uint64_t b = bits;
            while (rem > 0U && b != 0ULL) {
                b = HelixSwar_ClearLowestBit64(b);
                rem--;
            }
            if (b != 0ULL) {
                cutoff = (w << 6) + (uint32_t)HelixSwar_Ctz64(b);
                foundCutoff = true;
            }
        }
        totalHot += pop;
    }
    if (outHotCount != NULL) {
        *outHotCount = totalHot;
    }
    return cutoff;
}

uint64_t HelixHeap_NextDecayDelayNs(HelixHeap *heap, uint64_t nowNs) {
    if (heap == NULL || (heap->backingStore != NULL &&
                         !heap->backingStore->supportsPageRelease)) {
        return UINT64_MAX;
    }
    uint32_t warmFloor = helixComputeDecayWarmFloor(heap, false);
    mutex_lock(&heap->regionLock);
    uint64_t delayNs = UINT64_MAX;
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t avail =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t baseReserve = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t effMinFree = HelixHeap_EffectiveMutatorMinFree(heap);
    uint32_t minSafeFree =
        (effMinFree > baseReserve ? effMinFree : baseReserve) + 4U;
    uint32_t hotTotalCount = 0U;
    (void)helixComputeWarmCutoffIdLocked(heap, committed, warmFloor,
                                         &hotTotalCount);
    hotTotalCount +=
        atomic_load_explicit(&heap->hotFreeMag.count, memory_order_relaxed);
    if (heap->decayWheel.nodes != NULL &&
        heap->decayWheel.scheduledCount > 0U && hotTotalCount > warmFloor &&
        avail > minSafeFree) {
        delayNs =
            HelixDecayWheel_NextExpirationDelayNs(&heap->decayWheel, nowNs);
        // Never wake faster than 1 logical decay tick (`1.5s`) — preventing
        // 268 ms wakeup storms — and allow sleeping up to `4 * 1.5s` (6.0s)
        // when only hot-protected working-set regions wait in the wheel.
        uint64_t maxWaitNs = 4ULL * HELIX_IDLE_DECAY_INTERVAL_NS;
        if (delayNs < HELIX_IDLE_DECAY_INTERVAL_NS) {
            delayNs = HELIX_IDLE_DECAY_INTERVAL_NS;
        } else if (delayNs > maxWaitNs) {
            delayNs = maxWaitNs;
        }
    }
    mutex_unlock(&heap->regionLock);
    if (delayNs == UINT64_MAX && HelixHeap_HasDecayableFreeRegions(heap)) {
        return HELIX_IDLE_DECAY_INTERVAL_NS;
    }
    return delayNs;
}

static void helixDecayFreeRegionsImpl(HelixHeap *heap, bool aggressive,
                                      bool clearScheduledDue) {
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        atomic_store_explicit(&heap->oldDecayDueNs, 0ULL, memory_order_release);
        return;
    }
    if (!aggressive && !clearScheduledDue &&
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
        return;
    }
    if (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire)) {
        return;
    }
    uint_fast64_t servedDueNs =
        atomic_load_explicit(&heap->oldDecayDueNs, memory_order_acquire);
    if (!aggressive) {
        helixEnsureDecayWheel(heap);
    }
    uint32_t warmFloor = helixComputeDecayWarmFloor(heap, aggressive);
    uint32_t maxBatch = aggressive ? 64U : 16U;
    uint32_t maxPasses =
        aggressive ? (HelixHeap_CommittedRegions(heap) / 64U + 1U) : 1U;
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    bool canPromoteMuzzyToClean = helixCanPromoteMuzzyToClean(heap);
    bool bypassMuzzy = false;
    bool emergencyPressure = false;
    if (!aggressive && canPromoteMuzzyToClean) {
        int muzzyMode = HelixMemoryControl_MuzzyDecayMode(&heap->memCtrl);
        if (muzzyMode == 0) {
            bypassMuzzy = true;
            uint32_t freePm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
            bool hasCg = HelixMemoryControl_HasActiveCgroupMemLimit(heap);
            emergencyPressure =
                HelixMemoryControl_ShouldBypassMuzzyStage(freePm, hasCg);
        } else if (muzzyMode < 0) {
            uint32_t freePm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
            bool hasCg = HelixMemoryControl_HasActiveCgroupMemLimit(heap);
            bypassMuzzy =
                HelixMemoryControl_ShouldBypassMuzzyStage(freePm, hasCg);
            emergencyPressure = bypassMuzzy;
        }
    }
#else
    bool bypassMuzzy = false;
    bool emergencyPressure = false;
#endif
    bool releaseDirectClean = aggressive || bypassMuzzy;

    for (uint32_t pass = 0; pass < maxPasses; pass++) {
        uint32_t batch[64];
        uint32_t batchCount = 0;
        uint32_t hotDirtySeen = 0;

        mutex_lock(&heap->regionLock);
        // Never unlink free regions into RECLAIMING while a Young GC or Old
        // Group Evacuation is concurrently consuming To-Space regions.
        if (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
            atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_acquire)) {
            // A scheduled release stays pending and is tried again.
            mutex_unlock(&heap->regionLock);
            return;
        }
        HelixHeap_DrainHotFreeMagLocked(heap);
        uint32_t baseReserve = HelixHeap_MinFreeReserveRegions(heap);
        uint32_t effMinFree = HelixHeap_EffectiveMutatorMinFree(heap);
        uint32_t minSafeFree =
            (effMinFree > baseReserve ? effMinFree : baseReserve) + 4U;
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t wordLimit = (committed + 63U) >> 6;
        uint32_t avail =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);

        uint32_t hotTotalCount = 0U;
        uint32_t warmCutoffId = helixComputeWarmCutoffIdLocked(
            heap, committed, warmFloor, &hotTotalCount);
        hotDirtySeen = (hotTotalCount < warmFloor) ? hotTotalCount : warmFloor;

        if (!aggressive && !emergencyPressure &&
            heap->decayWheel.nodes != NULL) {
            // Stage 1A: O(expired) hardware-bitmask timing-wheel advance with
            // highest-address-first (HAF) draining so hot/muzzy regions
            // prefix-majorize toward index 0 and maximize contiguous CLEAN tail
            // runs for tail shrinking.
            uint64_t nowNs = helixMonotonicNowNs();
            uint64_t baseNs = (nowNs > heap->decayWheel.currentNs)
                                  ? nowNs
                                  : heap->decayWheel.currentNs;
            uint64_t targetNs =
                (baseNs > UINT64_MAX - HELIX_IDLE_DECAY_INTERVAL_NS)
                    ? UINT64_MAX
                    : (baseNs + HELIX_IDLE_DECAY_INTERVAL_NS);

            if (warmCutoffId < committed && avail > minSafeFree &&
                heap->decayWheel.hotProtectedCount > 0U) {
                atomic_fetch_add_explicit(
                    &heap->decaySketchProtectedSkips,
                    (uint64_t)heap->decayWheel.hotProtectedCount,
                    memory_order_relaxed);
            }

            if (wordLimit <= 128U) {
                uint64_t dueWords[128];
                uint32_t dueWordCount = wordLimit;
                if (dueWordCount > 0U) {
                    memset(dueWords, 0,
                           (size_t)dueWordCount * sizeof(uint64_t));
                }
                bool anyDue = false;
                for (uint32_t round = 0U; round < 8U; round++) {
                    uint32_t expiredIds[64];
                    uint32_t expCount = HelixDecayWheel_Advance(
                        &heap->decayWheel, targetNs, expiredIds, 64U);
                    if (expCount == 0U) {
                        break;
                    }
                    for (uint32_t e = 0U; e < expCount; e++) {
                        uint32_t id = expiredIds[e];
                        if (id >= committed) {
                            continue;
                        }
                        uint32_t w = id >> 6;
                        uint64_t bitMask = 1ULL << (id & 63U);
                        if ((heap->freeHotBitmap[w] & bitMask) == 0ULL) {
                            continue;
                        }
                        dueWords[w] |= bitMask;
                        anyDue = true;
                    }
                    if (expCount < 64U) {
                        break;
                    }
                }
                if (anyDue) {
                    for (uint32_t w = dueWordCount; w-- > 0U;) {
                        uint64_t bits = dueWords[w];
                        while (bits != 0ULL) {
                            uint32_t bit =
                                63U - (uint32_t)HelixSwar_Clz64(bits);
                            uint64_t bitMask = 1ULL << bit;
                            bits &= ~bitMask;
                            uint32_t id = (w << 6) + bit;
                            HelixRegion *r = &heap->regions[id];
                            uintptr_t base = HelixRegion_Base(
                                heap->heapBase, heap->regionShift, id);
                            uintptr_t dirty = atomic_load_explicit(
                                &r->dirtyLimit, memory_order_relaxed);
                            if (dirty <= base &&
                                !HelixRegion_HasFlagRelaxed(
                                    r, HELIX_REGION_FLAG_PRETOUCHED)) {
                                r->decayState = HELIX_REGION_DECAY_CLEAN;
                                r->idleCycles = 0;
                                bool wasClean = ((heap->freeColdBitmap[w] &
                                                  ~heap->freeMuzzyBitmap[w]) &
                                                 bitMask) != 0ULL;
                                bool wasMuzzy = (heap->freeMuzzyBitmap[w] &
                                                 bitMask) != 0ULL;
                                heap->freeHotBitmap[w] &= ~bitMask;
                                heap->freeMuzzyBitmap[w] &= ~bitMask;
                                heap->freeColdBitmap[w] |= bitMask;
                                if (wasMuzzy) {
                                    helixFreeCountAdjustMuzzyLocked(heap, -1);
                                }
                                if (!wasClean) {
                                    helixFreeCountAdjustCleanLocked(heap, 1);
                                }
                                continue;
                            }
                            if (id < warmCutoffId) {
                                uint64_t keepDelay =
                                    2ULL * HELIX_IDLE_DECAY_INTERVAL_NS;
                                uint64_t nextExp =
                                    (keepDelay > UINT64_MAX - targetNs)
                                        ? UINT64_MAX
                                        : (targetNs + keepDelay);
                                HelixDecayWheel_Schedule(&heap->decayWheel, id,
                                                         nextExp, false);
                                continue;
                            }
                            bool canUnlink =
                                (batchCount < maxBatch) &&
                                (avail > minSafeFree) &&
                                (batchCount < (avail - minSafeFree));
                            if (canUnlink) {
                                heap->freeHotBitmap[w] &= ~bitMask;
                                atomic_store_explicit(&r->state,
                                                      HELIX_REGION_RECLAIMING,
                                                      memory_order_release);
                                batch[batchCount++] = id;
                            } else {
                                HelixDecayWheel_Schedule(&heap->decayWheel, id,
                                                         targetNs, false);
                            }
                        }
                    }
                }
            } else {
                for (uint32_t round = 0U;
                     round < 8U && batchCount < maxBatch &&
                     avail > minSafeFree && batchCount < (avail - minSafeFree);
                     round++) {
                    uint32_t expiredIds[64];
                    uint32_t expCount = HelixDecayWheel_Advance(
                        &heap->decayWheel, targetNs, expiredIds, 64U);
                    if (expCount == 0U) {
                        break;
                    }
                    // Sort expired IDs descending (HAF) for huge > 8192-region
                    // heaps without stack bitmap growth.
                    for (uint32_t i = 1U; i < expCount; i++) {
                        uint32_t key = expiredIds[i];
                        uint32_t j = i;
                        while (j > 0U && expiredIds[j - 1U] < key) {
                            expiredIds[j] = expiredIds[j - 1U];
                            j--;
                        }
                        expiredIds[j] = key;
                    }
                    bool hitHeadroomLimit = false;
                    for (uint32_t e = 0U; e < expCount; e++) {
                        uint32_t id = expiredIds[e];
                        if (id >= committed) {
                            continue;
                        }
                        uint32_t w = id >> 6;
                        uint64_t bitMask = 1ULL << (id & 63U);
                        if ((heap->freeHotBitmap[w] & bitMask) == 0ULL) {
                            continue;
                        }
                        HelixRegion *r = &heap->regions[id];
                        uintptr_t base = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, id);
                        uintptr_t dirty = atomic_load_explicit(
                            &r->dirtyLimit, memory_order_relaxed);
                        if (dirty <= base &&
                            !HelixRegion_HasFlagRelaxed(
                                r, HELIX_REGION_FLAG_PRETOUCHED)) {
                            r->decayState = HELIX_REGION_DECAY_CLEAN;
                            r->idleCycles = 0;
                            bool wasClean = ((heap->freeColdBitmap[w] &
                                              ~heap->freeMuzzyBitmap[w]) &
                                             bitMask) != 0ULL;
                            bool wasMuzzy =
                                (heap->freeMuzzyBitmap[w] & bitMask) != 0ULL;
                            heap->freeHotBitmap[w] &= ~bitMask;
                            heap->freeMuzzyBitmap[w] &= ~bitMask;
                            heap->freeColdBitmap[w] |= bitMask;
                            if (wasMuzzy) {
                                helixFreeCountAdjustMuzzyLocked(heap, -1);
                            }
                            if (!wasClean) {
                                helixFreeCountAdjustCleanLocked(heap, 1);
                            }
                            continue;
                        }
                        if (id < warmCutoffId) {
                            uint64_t keepDelay =
                                2ULL * HELIX_IDLE_DECAY_INTERVAL_NS;
                            uint64_t nextExp =
                                (keepDelay > UINT64_MAX - targetNs)
                                    ? UINT64_MAX
                                    : (targetNs + keepDelay);
                            HelixDecayWheel_Schedule(&heap->decayWheel, id,
                                                     nextExp, false);
                            continue;
                        }
                        bool canUnlink = (batchCount < maxBatch) &&
                                         (avail > minSafeFree) &&
                                         (batchCount < (avail - minSafeFree));
                        if (canUnlink) {
                            heap->freeHotBitmap[w] &= ~bitMask;
                            atomic_store_explicit(&r->state,
                                                  HELIX_REGION_RECLAIMING,
                                                  memory_order_release);
                            batch[batchCount++] = id;
                        } else {
                            HelixDecayWheel_Schedule(&heap->decayWheel, id,
                                                     targetNs, false);
                            hitHeadroomLimit = true;
                        }
                    }
                    if (expCount < 64U || hitHeadroomLimit) {
                        break;
                    }
                }
            }
        } else {
            // Stage 1B: Aggressive, anonymous-RSS pressure direct-clean bypass,
            // or wheel-unavailable fallback. First scrub any stale `dirty <=
            // base` pseudo-hot bits in `[0, warmCutoffId)` so genuine DIRTY
            // regions retain their full `warmFloor` quota, then scan
            // `freeHotBitmap` strictly highest-address-first (HAF) above
            // `warmCutoffId`.
            bool immediateStage1 = aggressive || emergencyPressure;
            if (warmCutoffId > 0U && wordLimit > 0U) {
                bool cleanedLowPseudoHot = false;
                uint32_t lowWords = (warmCutoffId + 63U) >> 6;
                if (lowWords > wordLimit) {
                    lowWords = wordLimit;
                }
                for (uint32_t w = 0U; w < lowWords; w++) {
                    uint64_t bits = heap->freeHotBitmap[w];
                    if (w + 1U == lowWords && (warmCutoffId & 63U) != 0U) {
                        bits &= ((1ULL << (warmCutoffId & 63U)) - 1ULL);
                    }
                    while (bits != 0ULL) {
                        uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(bits);
                        uint64_t bitMask = 1ULL << bitIdx;
                        bits &= ~bitMask;
                        uint32_t id = (w << 6) + bitIdx;
                        if (id >= committed) {
                            break;
                        }
                        HelixRegion *r = &heap->regions[id];
                        uintptr_t base = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, id);
                        uintptr_t dirty = atomic_load_explicit(
                            &r->dirtyLimit, memory_order_relaxed);
                        if (dirty <= base &&
                            !HelixRegion_HasFlagRelaxed(
                                r, HELIX_REGION_FLAG_PRETOUCHED)) {
                            r->decayState = HELIX_REGION_DECAY_CLEAN;
                            r->idleCycles = 0;
                            bool wasClean = ((heap->freeColdBitmap[w] &
                                              ~heap->freeMuzzyBitmap[w]) &
                                             bitMask) != 0ULL;
                            bool wasMuzzy =
                                (heap->freeMuzzyBitmap[w] & bitMask) != 0ULL;
                            heap->freeHotBitmap[w] &= ~bitMask;
                            heap->freeMuzzyBitmap[w] &= ~bitMask;
                            heap->freeColdBitmap[w] |= bitMask;
                            if (wasMuzzy) {
                                helixFreeCountAdjustMuzzyLocked(heap, -1);
                            }
                            if (!wasClean) {
                                helixFreeCountAdjustCleanLocked(heap, 1);
                            }
                            if (heap->decayWheel.nodes != NULL) {
                                HelixDecayWheel_Deschedule(&heap->decayWheel,
                                                           id);
                            }
                            cleanedLowPseudoHot = true;
                        }
                    }
                }
                if (cleanedLowPseudoHot) {
                    warmCutoffId = helixComputeWarmCutoffIdLocked(
                        heap, committed, warmFloor, &hotTotalCount);
                    hotDirtySeen =
                        (hotTotalCount < warmFloor) ? hotTotalCount : warmFloor;
                }
            }
            if (warmCutoffId < committed && wordLimit > 0U) {
                uint32_t warmWord = warmCutoffId >> 6;
                uint32_t warmRem = warmCutoffId & 63U;
                for (uint32_t w = wordLimit; w-- > warmWord;) {
                    uint64_t bits = heap->freeHotBitmap[w];
                    if (w + 1U == wordLimit && (committed & 63U) != 0U) {
                        bits &= ((1ULL << (committed & 63U)) - 1ULL);
                    }
                    if (w == warmWord && warmRem != 0U) {
                        bits &= ~((1ULL << warmRem) - 1ULL);
                    }
                    while (bits != 0ULL) {
                        uint32_t bitIdx = 63U - (uint32_t)HelixSwar_Clz64(bits);
                        uint64_t bitMask = 1ULL << bitIdx;
                        bits &= ~bitMask;
                        uint32_t id = (w << 6) + bitIdx;
                        HelixRegion *r = &heap->regions[id];
                        uintptr_t base = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, id);
                        uintptr_t dirty = atomic_load_explicit(
                            &r->dirtyLimit, memory_order_relaxed);
                        if (dirty <= base &&
                            !HelixRegion_HasFlagRelaxed(
                                r, HELIX_REGION_FLAG_PRETOUCHED)) {
                            r->decayState = HELIX_REGION_DECAY_CLEAN;
                            r->idleCycles = 0;
                            bool wasClean = ((heap->freeColdBitmap[w] &
                                              ~heap->freeMuzzyBitmap[w]) &
                                             bitMask) != 0ULL;
                            bool wasMuzzy =
                                (heap->freeMuzzyBitmap[w] & bitMask) != 0ULL;
                            heap->freeHotBitmap[w] &= ~bitMask;
                            heap->freeMuzzyBitmap[w] &= ~bitMask;
                            heap->freeColdBitmap[w] |= bitMask;
                            if (wasMuzzy) {
                                helixFreeCountAdjustMuzzyLocked(heap, -1);
                            }
                            if (!wasClean) {
                                helixFreeCountAdjustCleanLocked(heap, 1);
                            }
                            if (heap->decayWheel.nodes != NULL) {
                                HelixDecayWheel_Deschedule(&heap->decayWheel,
                                                           id);
                            }
                            continue;
                        }
                        if (r->idleCycles < 255U) {
                            r->idleCycles++;
                        }
                        uint8_t requiredIdle = immediateStage1
                                                   ? 1U
                                                   : helixDecayGraceTicksLocked(
                                                         heap, committed, id);
                        bool canUnlink = (batchCount < maxBatch) &&
                                         (avail > minSafeFree) &&
                                         (batchCount < (avail - minSafeFree));
                        if (canUnlink && (immediateStage1 ||
                                          r->idleCycles >= requiredIdle)) {
                            heap->freeHotBitmap[w] &= ~bitMask;
                            if (heap->decayWheel.nodes != NULL) {
                                HelixDecayWheel_Deschedule(&heap->decayWheel,
                                                           id);
                            }
                            atomic_store_explicit(&r->state,
                                                  HELIX_REGION_RECLAIMING,
                                                  memory_order_release);
                            batch[batchCount++] = id;
                        } else if (!immediateStage1 && canUnlink &&
                                   r->idleCycles >= 2U &&
                                   r->idleCycles < requiredIdle) {
                            atomic_fetch_add_explicit(
                                &heap->decaySketchProtectedSkips, 1ULL,
                                memory_order_relaxed);
                        }
                        if (immediateStage1 &&
                            (batchCount >= maxBatch || avail <= minSafeFree ||
                             batchCount >= (avail - minSafeFree))) {
                            break;
                        }
                    }
                    if (immediateStage1 &&
                        (batchCount >= maxBatch || avail <= minSafeFree ||
                         batchCount >= (avail - minSafeFree))) {
                        break;
                    }
                }
            }
        }

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        // Stage 2: promote idle MUZZY regions in `freeMuzzyBitmap` to CLEAN
        // strictly highest-address-first (HAF) so low-address MUZZY regions
        // remain available for zero-fault soft reuse under LAFF allocation.
        // Under anonymous-RSS pressure or explicit `GC_HELIX_MUZZY_DECAY=0`
        // (`releaseDirectClean`), drain MUZZY immediately in the same tick
        // without waiting for the 4-tick delay.
        if (canPromoteMuzzyToClean && wordLimit > 0U) {
            for (uint32_t w = wordLimit; w-- > 0U && batchCount < maxBatch;) {
                uint64_t bits = heap->freeMuzzyBitmap[w];
                if (w + 1U == wordLimit && (committed & 63U) != 0U) {
                    bits &= ((1ULL << (committed & 63U)) - 1ULL);
                }
                while (bits != 0ULL && batchCount < maxBatch) {
                    uint32_t bitIdx = 63U - (uint32_t)HelixSwar_Clz64(bits);
                    uint64_t bitMask = 1ULL << bitIdx;
                    bits &= ~bitMask;
                    uint32_t id = (w << 6) + bitIdx;
                    HelixRegion *r = &heap->regions[id];
                    if (r->decayState != HELIX_REGION_DECAY_MUZZY) {
                        heap->freeMuzzyBitmap[w] &= ~bitMask;
                        helixFreeCountAdjustMuzzyLocked(heap, -1);
                        if ((heap->freeColdBitmap[w] & bitMask) != 0ULL) {
                            helixFreeCountAdjustCleanLocked(heap, 1);
                        }
                        continue;
                    }
                    uintptr_t base =
                        HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                    uintptr_t dirty = atomic_load_explicit(
                        &r->dirtyLimit, memory_order_relaxed);
                    if (dirty <= base && !HelixRegion_HasFlagRelaxed(
                                             r, HELIX_REGION_FLAG_PRETOUCHED)) {
                        r->decayState = HELIX_REGION_DECAY_CLEAN;
                        r->idleCycles = 0;
                        heap->freeMuzzyBitmap[w] &= ~bitMask;
                        helixFreeCountAdjustMuzzyLocked(heap, -1);
                        helixFreeCountAdjustCleanLocked(heap, 1);
                    } else {
                        if (r->idleCycles < 255U) {
                            r->idleCycles++;
                        }
                        bool canUnlink = (avail > minSafeFree) &&
                                         (batchCount < (avail - minSafeFree));
                        if (canUnlink &&
                            (releaseDirectClean || r->idleCycles >= 4U)) {
                            heap->freeMuzzyBitmap[w] &= ~bitMask;
                            heap->freeColdBitmap[w] &= ~bitMask;
                            helixFreeCountAdjustMuzzyLocked(heap, -1);
                            atomic_store_explicit(&r->state,
                                                  HELIX_REGION_RECLAIMING,
                                                  memory_order_release);
                            batch[batchCount++] = id;
                        }
                    }
                }
            }
        }
#endif

        // Stage 3: cross-platform cold pass for non-tail pre-touched CLEAN
        // regions, scanned highest-address-first (HAF) while protecting the
        // lowest `warmFloor - hotDirtySeen` pre-touched regions on
        // non-aggressive ticks.
        uint32_t pretouchCutoffId = 0U;
        if (!aggressive && hotDirtySeen < warmFloor) {
            uint32_t warmNeed = warmFloor - hotDirtySeen;
            uint32_t warmKept = 0U;
            pretouchCutoffId = committed;
            for (uint32_t w = 0U; w < wordLimit && warmKept < warmNeed; w++) {
                uint64_t bits =
                    heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w];
                if (w + 1U == wordLimit && (committed & 63U) != 0U) {
                    bits &= ((1ULL << (committed & 63U)) - 1ULL);
                }
                while (bits != 0ULL && warmKept < warmNeed) {
                    uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(bits);
                    bits = HelixSwar_ClearLowestBit64(bits);
                    uint32_t id = (w << 6) + bitIdx;
                    HelixRegion *r = &heap->regions[id];
                    if (r->decayState == HELIX_REGION_DECAY_CLEAN &&
                        HelixRegion_HasFlagRelaxed(
                            r, HELIX_REGION_FLAG_PRETOUCHED)) {
                        warmKept++;
                        if (warmKept == warmNeed) {
                            pretouchCutoffId = id + 1U;
                        }
                    }
                }
            }
        }
        if (pretouchCutoffId < committed && wordLimit > 0U &&
            batchCount < maxBatch) {
            uint32_t ptWord = pretouchCutoffId >> 6;
            uint32_t ptRem = pretouchCutoffId & 63U;
            for (uint32_t w = wordLimit;
                 w-- > ptWord && batchCount < maxBatch;) {
                uint64_t bits =
                    heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w];
                if (w + 1U == wordLimit && (committed & 63U) != 0U) {
                    bits &= ((1ULL << (committed & 63U)) - 1ULL);
                }
                if (w == ptWord && ptRem != 0U) {
                    bits &= ~((1ULL << ptRem) - 1ULL);
                }
                while (bits != 0ULL && batchCount < maxBatch) {
                    uint32_t bitIdx = 63U - (uint32_t)HelixSwar_Clz64(bits);
                    uint64_t bitMask = 1ULL << bitIdx;
                    bits &= ~bitMask;
                    uint32_t id = (w << 6) + bitIdx;
                    HelixRegion *r = &heap->regions[id];
                    if (r->decayState != HELIX_REGION_DECAY_CLEAN ||
                        !HelixRegion_HasFlagRelaxed(
                            r, HELIX_REGION_FLAG_PRETOUCHED)) {
                        continue;
                    }
                    if (r->idleCycles < 255U) {
                        r->idleCycles++;
                    }
                    bool canUnlink = (avail > minSafeFree) &&
                                     (batchCount < (avail - minSafeFree));
                    if (canUnlink && (aggressive || emergencyPressure ||
                                      r->idleCycles >= 4U)) {
                        heap->freeColdBitmap[w] &= ~bitMask;
                        helixFreeCountAdjustCleanLocked(heap, -1);
                        atomic_store_explicit(&r->state,
                                              HELIX_REGION_RECLAIMING,
                                              memory_order_release);
                        batch[batchCount++] = id;
                    }
                }
            }
        }

        if (batchCount > 0U) {
            atomic_fetch_sub_explicit(&heap->freeRegionCount, batchCount,
                                      memory_order_relaxed);
            heap->reclaimingTransientCount += batchCount;
        }
        mutex_unlock(&heap->regionLock);

        if (batchCount == 0U)
            break;

        helixReleaseBatchCoalesced(heap, batch, batchCount, releaseDirectClean);

        // Return cooled regions to freeColdBitmap (or freeHotBitmap if madvise
        // failed and decayState stayed DIRTY).
        mutex_lock(&heap->regionLock);
        assert(heap->reclaimingTransientCount >= batchCount);
        heap->reclaimingTransientCount =
            (heap->reclaimingTransientCount >= batchCount)
                ? (heap->reclaimingTransientCount - batchCount)
                : 0U;
        for (uint32_t i = 0; i < batchCount; i++) {
            uint32_t id = batch[i];
            HelixRegion *r = &heap->regions[id];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, id);
        }
        atomic_fetch_add_explicit(&heap->freeRegionCount, batchCount,
                                  memory_order_release);
        mutex_unlock(&heap->regionLock);

        if (batchCount < maxBatch)
            break;
    }
    if (clearScheduledDue) {
        // Keep a release that another cycle has scheduled in the meantime.
        atomic_compare_exchange_strong_explicit(
            &heap->oldDecayDueNs, &servedDueNs, 0ULL, memory_order_acq_rel,
            memory_order_relaxed);
    }
}

void HelixHeap_DecayFreeRegionsMode(HelixHeap *heap, bool aggressive) {
    helixDecayFreeRegionsImpl(heap, aggressive, aggressive);
}

void HelixHeap_DecayScheduledSoft(HelixHeap *heap) {
    helixDecayFreeRegionsImpl(heap, false, true);
}

void HelixHeap_DecayAfterOldGC(HelixHeap *heap, bool callerIsMutator,
                               uint64_t startNs, uint64_t endNs) {
    uint64_t prevEndNs =
        atomic_load_explicit(&heap->lastOldGcEndNs, memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldGcEndNs, endNs, memory_order_relaxed);
    bool healthyHost = HelixMemoryControl_QueryFreeHostMemPermille(heap) >=
                       HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE;
    bool fixedCapPerf = (heap->minHeapSize >= heap->maxHeapSize) &&
                        (heap->powerMode != HELIX_POWER_MODE_ECO);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    bool recurring =
        prevEndNs != 0ULL && (startNs <= prevEndNs ||
                              startNs - prevEndNs < HELIX_OLD_GC_RECURRING_NS);
    // Only the old-GC coordinator serves the schedule, right after the cycle
    // that it runs itself. System.gc(), a stalled allocation and low free
    // memory release at once.
    uint64_t dueNs =
        atomic_load_explicit(&heap->oldDecayDueNs, memory_order_acquire);
    bool due = dueNs != 0ULL && endNs >= dueNs;
    bool hasBgCoordinator =
        atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire) &&
        atomic_load_explicit(&heap->oldBgInitState, memory_order_acquire) ==
            HELIX_BG_RUNNING;
    if (recurring && !due && !callerIsMutator && hasBgCoordinator &&
        healthyHost) {
        // Later cycles don't postpone a release that is already scheduled.
        if (dueNs == 0ULL) {
            atomic_store_explicit(&heap->oldDecayDueNs,
                                  endNs + HELIX_OLD_GC_RECURRING_NS,
                                  memory_order_release);
        }
        return;
    }
    // PITFALL: Never fire aggressive `MADV_DONTNEED` (`releaseDirectClean =
    // true`, bypassing `isFixedCap` and `MADV_FREE`) when background Old GCs
    // are still recurring under sustained load (with a live idle coordinator)
    // or on a user-pinned fixed-cap performance heap (`minHeapSize ==
    // maxHeapSize`, non-ECO) with healthy host RAM. Doing so every
    // `HELIX_OLD_GC_RECURRING_NS` purges 50-160 MiB of actively cycling free
    // regions mid-load, triggering 13k-17k minor page faults/s and `mmap_lock`
    // STW/TTSP spikes. Use non-aggressive decay here (honoring `warmFloor` and
    // soft MUZZY timing-wheel decay) while still clearing `oldDecayDueNs`; when
    // load genuinely goes idle on elastic heaps, the idle coordinator reclaims
    // excess regions smoothly.
    if (!callerIsMutator && healthyHost &&
        ((recurring && hasBgCoordinator) || fixedCapPerf)) {
        HelixHeap_DecayScheduledSoft(heap);
        return;
    }
#else
    (void)startNs;
    (void)prevEndNs;
    if (!callerIsMutator && healthyHost && fixedCapPerf) {
        HelixHeap_DecayScheduledSoft(heap);
        return;
    }
#endif
    HelixHeap_DecayFreeRegionsMode(heap, true);
}

void HelixHeap_DecayFreeRegions(HelixHeap *heap) {
    HelixHeap_DecayFreeRegionsMode(heap, false);
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#define HELIX_IDLE_PREZERO_WARM_CAP 16U
#define HELIX_IDLE_PREZERO_SLICE_BYTES ((size_t)65536U)

static inline bool helixIdlePrezeroShouldAbort(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) ||
           atomic_load_explicit(&heap->bgRequestYoung, memory_order_acquire) ||
           atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire) ||
           atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
           atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
           atomic_load_explicit(&heap->oldGroupEvacActive,
                                memory_order_acquire) ||
           atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                memory_order_relaxed);
}

// PITFALL: Unlike memory-releasing decay (which must bypass CPU throttling
// under low host/cgroup RAM so pages are still returned to the OS), idle warm
// pre-zeroing actively touches dirty pages and burns CPU. Passing
// `HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE` (350 permille) directly to
// `HelixPolicy_ShouldDeferBackgroundOverhead` would invert deferral when
// `freeHostPm < 350 permille` and run speculative pre-zeroing during both low
// RAM and CFS throttling. Suppress pre-zeroing whenever host/cgroup RAM is
// below Good-Neighbor (`120 permille`), Linux Memory PSI suppresses THP
// collapse, or CPU throttling / oversubscription deferral is active.
static bool helixIdlePrezeroDeferredForPressure(HelixHeap *heap) {
    uint32_t freeHostPm = atomic_load_explicit(
        &heap->memCtrl.freeHostMemPermille, memory_order_relaxed);
    if (freeHostPm < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
        return true;
    }
    if (HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
            HelixMemoryControl_MemPsiSomePermille(&heap->memCtrl),
            HelixMemoryControl_MemPsiFullPermille(&heap->memCtrl))) {
        return true;
    }
    return HelixPolicy_ShouldDeferBackgroundOverhead(
        HelixMemoryControl_CfsThrottlePermille(&heap->memCtrl),
        HelixMemoryControl_OversubPenaltyPermille(&heap->memCtrl), freeHostPm,
        HELIX_GOOD_NEIGHBOR_FREE_PERMILLE);
}
#endif

bool HelixHeap_HasWarmDirtyPrezeroWork(HelixHeap *heap) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)heap;
    return false;
#else
    if (heap == NULL || !heap->initialized || heap->regionSize == 0U ||
        HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        return false;
    }
    if (heap->powerMode == HELIX_POWER_MODE_ECO &&
        !HelixHeap_IsEcoInteractiveBoostActive(heap, helixMonotonicNowNs())) {
        return false;
    }
    if (helixIdlePrezeroShouldAbort(heap) ||
        helixIdlePrezeroDeferredForPressure(heap)) {
        return false;
    }
    uint32_t baseReserve = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t effMinFree = HelixHeap_EffectiveMutatorMinFree(heap);
    uint32_t minSafeFree =
        (effMinFree > baseReserve ? effMinFree : baseReserve) + 2U;
    if (atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed) <=
        minSafeFree) {
        return false;
    }
    uint32_t warmLimit = helixComputeDecayWarmFloor(heap, false);
    if (warmLimit > HELIX_IDLE_PREZERO_WARM_CAP) {
        warmLimit = HELIX_IDLE_PREZERO_WARM_CAP;
    }
    if (warmLimit == 0U) {
        return false;
    }

    bool found = false;
    mutex_lock(&heap->regionLock);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t avail =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    if (avail > minSafeFree) {
        if (atomic_load_explicit(&heap->hotFreeMag.count,
                                 memory_order_relaxed) > 0U) {
            for (uint32_t s = 0U; s < HELIX_HOT_FREE_MAG_CAP; s++) {
                uint32_t id = atomic_load_explicit(&heap->hotFreeMag.slots[s],
                                                   memory_order_relaxed);
                if (id < committed) {
                    HelixRegion *r = &heap->regions[id];
                    uintptr_t base =
                        HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                    if (r->decayState == HELIX_REGION_DECAY_DIRTY &&
                        atomic_load_explicit(&r->dirtyLimit,
                                             memory_order_relaxed) > base) {
                        found = true;
                        break;
                    }
                }
            }
        }
        uint32_t wordLimit = (committed + 63U) >> 6;
        uint32_t seenHot = 0U;
        for (uint32_t w = 0U; w < wordLimit && seenHot < warmLimit && !found;
             w++) {
            uint64_t bits = heap->freeHotBitmap[w];
            if (w + 1U == wordLimit && (committed & 63U) != 0U) {
                bits &= ((1ULL << (committed & 63U)) - 1ULL);
            }
            while (bits != 0ULL && seenHot < warmLimit) {
                uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(bits);
                bits = HelixSwar_ClearLowestBit64(bits);
                uint32_t id = (w << 6) + bitIdx;
                HelixRegion *r = &heap->regions[id];
                seenHot++;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, id);
                if (r->decayState == HELIX_REGION_DECAY_DIRTY &&
                    atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed) >
                        base) {
                    found = true;
                    break;
                }
            }
        }
    }
    mutex_unlock(&heap->regionLock);
    return found;
#endif
}

uint32_t HelixHeap_IdlePrezeroWarmStep(HelixHeap *heap,
                                       uint32_t maxRegionsPerStep) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)heap;
    (void)maxRegionsPerStep;
    return 0U;
#else
    if (heap == NULL || !heap->initialized || heap->regionSize == 0U ||
        maxRegionsPerStep == 0U ||
        HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        return 0U;
    }
    if (heap->powerMode == HELIX_POWER_MODE_ECO &&
        !HelixHeap_IsEcoInteractiveBoostActive(heap, helixMonotonicNowNs())) {
        return 0U;
    }
    if (helixIdlePrezeroDeferredForPressure(heap)) {
        return 0U;
    }
    if (maxRegionsPerStep > HELIX_IDLE_PREZERO_WARM_CAP) {
        maxRegionsPerStep = HELIX_IDLE_PREZERO_WARM_CAP;
    }
    uint32_t warmLimit = helixComputeDecayWarmFloor(heap, false);
    if (warmLimit > HELIX_IDLE_PREZERO_WARM_CAP) {
        warmLimit = HELIX_IDLE_PREZERO_WARM_CAP;
    }
    if (warmLimit == 0U) {
        return 0U;
    }

    uint32_t baseReserve = HelixHeap_MinFreeReserveRegions(heap);
    uint32_t effMinFree = HelixHeap_EffectiveMutatorMinFree(heap);
    uint32_t minSafeFree =
        (effMinFree > baseReserve ? effMinFree : baseReserve) + 2U;
    uint32_t prezeroed = 0U;
    bool drainedMag = false;

    for (uint32_t step = 0U; step < maxRegionsPerStep; step++) {
        if (helixIdlePrezeroShouldAbort(heap) ||
            helixIdlePrezeroDeferredForPressure(heap)) {
            break;
        }
        uint32_t pickedId = UINT32_MAX;
        mutex_lock(&heap->regionLock);
        if (!helixIdlePrezeroShouldAbort(heap) &&
            !helixIdlePrezeroDeferredForPressure(heap)) {
            if (!drainedMag &&
                atomic_load_explicit(&heap->hotFreeMag.count,
                                     memory_order_relaxed) > 0U) {
                HelixHeap_DrainHotFreeMagLocked(heap);
                drainedMag = true;
            }
            uint32_t committed = atomic_load_explicit(&heap->committedRegions,
                                                      memory_order_relaxed);
            uint32_t avail = atomic_load_explicit(&heap->freeRegionCount,
                                                  memory_order_relaxed);
            if (avail > minSafeFree) {
                uint32_t wordLimit = (committed + 63U) >> 6;
                uint32_t seenHot = 0U;
                for (uint32_t w = 0U; w < wordLimit && seenHot < warmLimit &&
                                      pickedId == UINT32_MAX;
                     w++) {
                    uint64_t bits = heap->freeHotBitmap[w];
                    if (w + 1U == wordLimit && (committed & 63U) != 0U) {
                        bits &= ((1ULL << (committed & 63U)) - 1ULL);
                    }
                    while (bits != 0ULL && seenHot < warmLimit) {
                        uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(bits);
                        uint64_t bitMask = 1ULL << bitIdx;
                        bits &= ~bitMask;
                        uint32_t id = (w << 6) + bitIdx;
                        HelixRegion *r = &heap->regions[id];
                        seenHot++;
                        uintptr_t base = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, id);
                        if (r->decayState == HELIX_REGION_DECAY_DIRTY &&
                            atomic_load_explicit(&r->dirtyLimit,
                                                 memory_order_relaxed) > base) {
                            heap->freeHotBitmap[w] &= ~bitMask;
                            if (heap->decayWheel.nodes != NULL) {
                                HelixDecayWheel_Deschedule(&heap->decayWheel,
                                                           id);
                            }
                            atomic_store_explicit(&r->state,
                                                  HELIX_REGION_RECLAIMING,
                                                  memory_order_release);
                            atomic_fetch_sub_explicit(&heap->freeRegionCount,
                                                      1U, memory_order_relaxed);
                            heap->reclaimingTransientCount++;
                            pickedId = id;
                            break;
                        }
                    }
                }
            }
        }
        mutex_unlock(&heap->regionLock);

        if (pickedId == UINT32_MAX) {
            break;
        }

        HelixRegion *r = &heap->regions[pickedId];
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, pickedId);
        uintptr_t end = base + heap->regionSize;
        uintptr_t dirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
        if (dirty > end) {
            dirty = end;
        }
        uintptr_t zeroEnd = (dirty > base) ? Helix_AlignUp(dirty, 64U) : base;
        if (zeroEnd > end) {
            zeroEnd = end;
        }

        // Zero top-down in 64 KiB SIMD streaming slices (`< 5 us` preemption
        // latency). Shrinking `r->dirtyLimit = curPos` monotonically after each
        // slice preserves `[curPos, end)` as verified zero so even a mid-region
        // abort wastes zero prior work.
        uintptr_t curPos = zeroEnd;
        bool aborted = false;
        while (curPos > base) {
            if (UNLIKELY(helixIdlePrezeroShouldAbort(heap))) {
                aborted = true;
                break;
            }
            uintptr_t chunkStart =
                ((curPos - base) > HELIX_IDLE_PREZERO_SLICE_BYTES)
                    ? (curPos - HELIX_IDLE_PREZERO_SLICE_BYTES)
                    : base;
            HelixSimd_StreamZero64B((void *)chunkStart,
                                    (size_t)(curPos - chunkStart));
            curPos = chunkStart;
            atomic_store_explicit(&r->dirtyLimit, curPos, memory_order_release);
        }

        if (curPos <= base) {
            atomic_store_explicit(&r->dirtyLimit, base, memory_order_release);
            // Mark PRETOUCHED so decay / tail-shrink still issues OS page
            // release (`madvise` / `VirtualAlloc`) if this pre-zeroed hot
            // region later ages past `warmFloor`.
            HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
            prezeroed++;
            atomic_fetch_add_explicit(&heap->idlePrezeroedRegions, 1ULL,
                                      memory_order_relaxed);
        } else if (aborted) {
            atomic_fetch_add_explicit(&heap->idlePrezeroAborts, 1ULL,
                                      memory_order_relaxed);
        }

        mutex_lock(&heap->regionLock);
        assert(heap->reclaimingTransientCount >= 1U);
        heap->reclaimingTransientCount =
            (heap->reclaimingTransientCount >= 1U)
                ? (heap->reclaimingTransientCount - 1U)
                : 0U;
        uint32_t curCommitted =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        if (LIKELY(pickedId < curCommitted)) {
            r->decayState = HELIX_REGION_DECAY_DIRTY;
            if (curPos <= base) {
                // Feed fully pre-zeroed hot DIRTY regions directly into the
                // `PBUF_RING` supply ring when eligible so mutators waking
                // from idle claim zeroed, hot-TLB regions lock-free.
                HelixHeap_ReleaseFreeRegionsBatchLocked(heap, &pickedId, 1U,
                                                        true);
            } else {
                atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                      memory_order_release);
                helixFreeBitmapAddLocked(heap, pickedId);
                atomic_fetch_add_explicit(&heap->freeRegionCount, 1U,
                                          memory_order_release);
            }
        }
        mutex_unlock(&heap->regionLock);

        if (aborted) {
            break;
        }
    }
    return prezeroed;
#endif
}

uint32_t HelixHeap_TryShrinkTail(HelixHeap *heap) {
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        return 0U;
    }
    uint32_t minKeep = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    uint32_t usedR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    uint32_t softCeiling = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl);
    uint32_t curCommHint = HelixHeap_CommittedRegions(heap);
    uint32_t freeHostPm = atomic_load_explicit(
        &heap->memCtrl.freeHostMemPermille, memory_order_relaxed);
    uint32_t target = HelixPlatform_ComputeTailShrinkTarget(
        heap->platform, heap->powerMode == HELIX_POWER_MODE_ECO, usedR, minKeep,
        softCeiling, curCommHint, freeHostPm,
        HELIX_GOOD_NEIGHBOR_FREE_PERMILLE);
    // Preserve warm committed regions across short inter-pulse square-wave
    // valleys while pulseHoldTicks > 0 and host/container RAM is comfortable.
    uint32_t holdFloorPm = HelixMemoryControl_PulseHoldFloorPermille(heap);
    if (HelixMemoryControl_PulseHoldTicks(&heap->memCtrl) > 0U &&
        freeHostPm >= holdFloorPm && heap->powerMode != HELIX_POWER_MODE_ECO) {
        uint32_t holdFloor = atomic_load_explicit(&heap->memCtrl.softMaxRegions,
                                                  memory_order_relaxed);
        if (softCeiling > 0U && holdFloor > softCeiling) {
            holdFloor = softCeiling;
        }
        if (holdFloor > target) {
            target = holdFloor;
        }
    }

    // Phase 1: Unlink contiguous FREE tail regions from freeHot/ColdBitmaps
    // under regionLock and mark them RECLAIMING without lowering
    // committedRegions yet so any concurrent TryGrow cannot re-allocate them
    // while backing pages are being advised.
    mutex_lock(&heap->regionLock);
    // Re-check evacuation activity under regionLock to close the TOCTOU window
    // from idle/post-cycle callers: never unlink tail free regions into
    // RECLAIMING while Young GC or Old Group Evac is consuming To-Space.
    if (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire)) {
        mutex_unlock(&heap->regionLock);
        return 0U;
    }
    uint32_t oldCommitted =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (oldCommitted <= target) {
        mutex_unlock(&heap->regionLock);
        return 0U;
    }
    // Drain staged lock-free magazine slots back into `freeHotBitmap` and
    // quiesce any in-flight poppers BEFORE scanning tail FREE regions or
    // unlinking `[newCommitted, oldCommitted)` from the free bitmaps.
    HelixHeap_DrainHotFreeMagLocked(heap);
    uint32_t newCommitted = oldCommitted;
    while (newCommitted > target) {
        HelixRegion *r = &heap->regions[newCommitted - 1U];
        if ((HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed) != HELIX_REGION_FREE ||
            atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) !=
                0U ||
            atomic_load_explicit(&r->transientPinCount, memory_order_relaxed) !=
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
    helixFreeBitmapRemoveRangeLocked(heap, newCommitted, shrinkCount);
    for (uint32_t i = newCommitted; i < oldCommitted; i++) {
        atomic_store_explicit(&heap->regions[i].state, HELIX_REGION_RECLAIMING,
                              memory_order_release);
    }
    heap->reclaimingTransientCount += shrinkCount;
    mutex_unlock(&heap->regionLock);

    // Phase 2: Release backing physical pages and exclusive shrunk tail
    // metadata pages outside regionLock in a single Unmanaged TTSP-safe pass
    // (zero THP page splitting; returns anonymous metadata RSS on large-to-
    // small container scale-down).
    helixReleaseContiguousRangeEx(heap, newCommitted, shrinkCount, true, true);

    // Phase 3: Lower committedRegions if no concurrent TryGrow intervened;
    // otherwise return the cooled regions safely to freeColdBitmap.
    mutex_lock(&heap->regionLock);
    assert(heap->reclaimingTransientCount >= shrinkCount);
    heap->reclaimingTransientCount =
        (heap->reclaimingTransientCount >= shrinkCount)
            ? (heap->reclaimingTransientCount - shrinkCount)
            : 0U;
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
        // Keep closed-loop softMaxRegions synchronized with the shrunk tail so
        // a past spike does not immediately re-expand the heap on the next low-
        // utilization collection.
        uint32_t curSoft = atomic_load_explicit(&heap->memCtrl.softMaxRegions,
                                                memory_order_acquire);
        while (curSoft > newCommitted) {
            if (atomic_compare_exchange_weak_explicit(
                    &heap->memCtrl.softMaxRegions, &curSoft, newCommitted,
                    memory_order_acq_rel, memory_order_acquire)) {
                break;
            }
        }
        if (softCeiling > 0U && newCommitted <= softCeiling) {
            atomic_store_explicit(&heap->memCtrl.softMaxOldRetryMinRegions, 0U,
                                  memory_order_release);
        }
        uint64_t ptPacked = atomic_load_explicit(
            &heap->memCtrl.pretouchPendingRange, memory_order_relaxed);
        uint32_t ptStart = HelixMemoryControl_PretouchRangeStart(ptPacked);
        uint32_t ptEnd = HelixMemoryControl_PretouchRangeEnd(ptPacked);
        if (ptStart > newCommitted || ptEnd > newCommitted) {
            if (ptStart > newCommitted) {
                ptStart = newCommitted;
            }
            if (ptEnd > newCommitted) {
                ptEnd = newCommitted;
            }
            atomic_store_explicit(
                &heap->memCtrl.pretouchPendingRange,
                HelixMemoryControl_PackPretouchRange(ptStart, ptEnd),
                memory_order_release);
        }
        // Clamp active pool stripe counts to each pool class's new committed
        // tier ceiling using an atomic CAS-min loop (synchronizing cleanly with
        // lock-free contention expansion in HelixActivePool_NoteContention),
        // and sweep retired upper hint slots for non-pinned pools.
        HelixActiveRegionPool *pools[7] = {
            &heap->activeYoungPool,        &heap->activeYoungLeafPool,
            &heap->activeOldCopyPool,      &heap->activeOldLeafCopyPool,
            &heap->activeSurvivorCopyPool, &heap->activeRawPtrPool,
            &heap->activePinnedPool};
        for (int p = 0; p < 7; p++) {
            uint32_t maxTierStripes =
                HelixActivePool_MaxStripesFor(heap, pools[p], newCommitted);
            uint32_t curS = atomic_load_explicit(&pools[p]->stripeCount,
                                                 memory_order_acquire);
            bool shrank = false;
            while (curS > maxTierStripes) {
                if (atomic_compare_exchange_weak_explicit(
                        &pools[p]->stripeCount, &curS, maxTierStripes,
                        memory_order_acq_rel, memory_order_acquire)) {
                    atomic_store_explicit(&pools[p]->contentionCounter, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&pools[p]->contentionActive, 0U,
                                          memory_order_relaxed);
                    atomic_store_explicit(&pools[p]->idleQuietTicks, 0U,
                                          memory_order_relaxed);
                    shrank = true;
                    break;
                }
            }
            if (shrank && pools[p]->poolClass != HELIX_POOL_CLASS_PINNED) {
                (void)HelixActivePool_SweepRetiredSlots(pools[p],
                                                        maxTierStripes);
            }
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
        helixFreeBitmapAddLocked(heap, i);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, shrinkCount,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
    return 0U;
}

#endif // defined(SCALANATIVE_GC_HELIX)
