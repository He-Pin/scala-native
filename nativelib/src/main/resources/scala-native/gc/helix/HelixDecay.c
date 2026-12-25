#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixHeapInternal.h"
#include "HelixSynchronizer.h"
#include "shared/Log.h"
#include <string.h>
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#ifndef _WIN32
#include "shared/MemoryInfo.h"
#include <sys/mman.h>
#else
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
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

static size_t helixRegionReleaseLen(const HelixHeap *heap, uintptr_t base,
                                    uintptr_t dirty, bool wasPretouched) {
    size_t len = wasPretouched ? heap->regionSize : (size_t)(dirty - base);
#if !defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    size_t pageSize = (size_t)getPageSize();
    if (pageSize > 1U) {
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
                                                   bool dontNeedZeroes) {
    const HelixRegion *r = &heap->regions[id];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, id);
    uintptr_t dirty =
        atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
    bool wasPretouched = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
    if (dirty <= base && !wasPretouched) {
        return HELIX_RELEASE_SKIP;
    }
#if defined(__linux__)
    if (aggressive || r->decayState == HELIX_REGION_DECAY_MUZZY ||
        (wasPretouched && dirty <= base && dontNeedZeroes)) {
        if (dontNeedZeroes) {
            return HELIX_RELEASE_CLEAN;
        }
        return (r->decayState != HELIX_REGION_DECAY_MUZZY || wasPretouched)
                   ? HELIX_RELEASE_MUZZY
                   : HELIX_RELEASE_SKIP;
    }
    return HELIX_RELEASE_MUZZY;
#elif defined(__APPLE__) || defined(_WIN32)
    (void)aggressive;
    (void)dontNeedZeroes;
    return (r->decayState != HELIX_REGION_DECAY_MUZZY || wasPretouched)
               ? HELIX_RELEASE_MUZZY
               : HELIX_RELEASE_SKIP;
#else
    (void)aggressive;
    (void)dontNeedZeroes;
    return HELIX_RELEASE_MUZZY;
#endif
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
            HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
        }
        r->idleCycles = 0;
    }
}

static bool helixAdviseRangeOS(void *base, size_t len, HelixReleaseMode mode,
                               bool dontNeedZeroes, bool *outZeroedClean) {
    *outZeroedClean = false;
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)base;
    (void)len;
    (void)mode;
    (void)dontNeedZeroes;
    return false;
#elif defined(__linux__)
    if (mode == HELIX_RELEASE_CLEAN) {
        if (madvise(base, len, MADV_DONTNEED) == 0) {
            *outZeroedClean = dontNeedZeroes;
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
        *outZeroedClean = dontNeedZeroes;
        return true;
    }
    return false;
#elif defined(__APPLE__)
    (void)mode;
    (void)dontNeedZeroes;
    // MADV_FREE_REUSABLE immediately lowers macOS phys_footprint/RSS while
    // preserving dirtyLimit so reuse still zeroes unpurged bytes.
    return madvise(base, len, MADV_FREE_REUSABLE) == 0;
#elif defined(_WIN32)
    (void)mode;
    (void)dontNeedZeroes;
    return VirtualAlloc(base, len, MEM_RESET, PAGE_READWRITE) != NULL;
#else
    (void)base;
    (void)len;
    (void)mode;
    (void)dontNeedZeroes;
    return true;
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
                                                     bool aggressive) {
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    bool dontNeedZeroes = helixLinuxMadvDontNeedZeroes();
#else
    bool dontNeedZeroes = false;
#endif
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
}

// Level 2 of the Unmanaged `madvise` / `VirtualAlloc(MEM_RESET)` stack
// boundary (mirroring `helixZeroHumongousSpanBoundary`): keeps Level 3's
// kernel syscall frame (`runBase`, `totalLen`) strictly below `selfT->stackTop`
// so mutator-initiated decay / tail-shrink never blocks concurrent STW TTSP on
// multi-ms kernel TLB shootdowns and never exposes adjacent region bases to
// conservative STW root scanning. Safe because `regionLock` is unlocked and
// every region in `[startId, startId + runLen)` is held in
// `HELIX_REGION_RECLAIMING` state.
static NOINLINE NO_SANITIZE void
helixReleaseContiguousRangeBoundary(MutatorThread *selfT, HelixHeap *heap,
                                    uint32_t startId, uint32_t runLen,
                                    bool aggressive) {
    volatile word_t stackTopMark = 0;
    stackTopMark = (word_t)&stackTopMark;
    atomic_store_explicit(&selfT->stackTop, (intptr_t)stackTopMark,
                          memory_order_release);
    // Use seq_cst Dekker pairing with `HelixSynchronizer_ttspActive` so a
    // concurrent STW initiator cannot miss this Unmanaged transition while we
    // miss `ttspActive == true` and skip `NotifyMutatorSafepoint()`.
    atomic_store_explicit(&selfT->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_seq_cst))) {
        HelixSynchronizer_NotifyMutatorSafepoint();
    }
    helixReleaseContiguousRangeBody(heap, startId, runLen, aggressive);
    HelixMutatorThread_Admit(selfT);
}

static NOINLINE void helixReleaseContiguousRange(HelixHeap *heap,
                                                 uint32_t startId,
                                                 uint32_t runLen,
                                                 bool aggressive) {
    MutatorThread *selfT = currentMutatorThread;
    if (selfT != NULL &&
        atomic_load_explicit(&selfT->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        SpillCalleeSavedRegisters();
        RegistersCapture(selfT->registersBuffer);
        helixReleaseContiguousRangeBoundary(selfT, heap, startId, runLen,
                                            aggressive);
        // Scrub `registersBuffer` strictly AFTER `Admit` has returned this
        // thread to `Managed` state (so no concurrent STW can read it while
        // zeroing, and preventing tail-call collapse of Level 1 -> Level 2).
        memset(&selfT->registersBuffer, 0, sizeof(selfT->registersBuffer));
    } else {
        helixReleaseContiguousRangeBody(heap, startId, runLen, aggressive);
    }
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
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    bool checkMuzzy = helixLinuxMadvDontNeedZeroes();
#endif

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
    uint32_t warmSeen = hotCount;
    for (uint32_t w = 0; w < wordLimit && !hasColdDecayable; w++) {
        uint64_t bits = heap->freeColdBitmap[w];
        while (bits != 0ULL) {
            uint32_t id = (w << 6) + (uint32_t)__builtin_ctzll(bits);
            bits &= bits - 1ULL;
            if (id >= committed) {
                break;
            }
            HelixRegion *r = &heap->regions[id];
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
            if (checkMuzzy && r->decayState == HELIX_REGION_DECAY_MUZZY) {
                hasColdDecayable = true;
                break;
            }
#endif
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

void HelixHeap_DecayFreeRegionsMode(HelixHeap *heap, bool aggressive) {
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        return;
    }
    if (!aggressive &&
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
        return;
    }
    if (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire)) {
        return;
    }
    uint32_t warmFloor = helixComputeDecayWarmFloor(heap, aggressive);
    uint32_t maxBatch = aggressive ? 64U : 16U;
    uint32_t maxPasses =
        aggressive ? (HelixHeap_CommittedRegions(heap) / 64U + 1U) : 1U;
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    bool canPromoteMuzzyToClean = helixLinuxMadvDontNeedZeroes();
#endif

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
            mutex_unlock(&heap->regionLock);
            break;
        }
        uint32_t baseReserve = HelixHeap_MinFreeReserveRegions(heap);
        uint32_t effMinFree = HelixHeap_EffectiveMutatorMinFree(heap);
        uint32_t minSafeFree =
            (effMinFree > baseReserve ? effMinFree : baseReserve) + 4U;
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t wordLimit = (committed + 63U) >> 6;
        uint32_t avail =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        // Under `heap->regionLock` (acquired above): scale-invariant TinyLFU
        // working-set thresholds comparing each region's 4-bit frequency
        // against BOTH absolute floors (4 / 8) and the uniform mean
        // `sketch.size / committed` (clamped to MAX_FREQ to preclude wrap) so
        // small heaps undergoing uniform round-robin churn do not falsely mark
        // every tail region as hot.
        uint32_t avgChurnFreq =
            (committed > 0U)
                ? (HelixFreqSketch_Size(&heap->decayChurnSketch) / committed)
                : 0U;
        if (avgChurnFreq > HELIX_FREQ_SKETCH_MAX_FREQ) {
            avgChurnFreq = HELIX_FREQ_SKETCH_MAX_FREQ;
        }
        uint32_t warmChurnThresh =
            (avgChurnFreq + 3U > 4U) ? (avgChurnFreq + 3U) : 4U;
        uint32_t hotChurnThresh =
            (avgChurnFreq + 6U > 8U) ? (avgChurnFreq + 6U) : 8U;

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
                    // TinyLFU working-set protection (under `regionLock`):
                    // cold / one-shot burst regions (`freq < 4`) cool at 2 idle
                    // ticks as before; warm working-set regions (`freq 4..7`)
                    // get 4 ticks; hot working-set regions (`freq >= 8`) get 8
                    // ticks before `madvise`, eliminating hard-page-fault
                    // thrash while still releasing truly idle memory and never
                    // blocking `aggressive` Old/Full/Periodic GC decay.
                    uint8_t requiredIdle = 2U;
                    if (!aggressive) {
                        uint32_t churnFreq = HelixFreqSketch_Frequency(
                            &heap->decayChurnSketch, id);
                        if (churnFreq >= hotChurnThresh) {
                            requiredIdle = 8U;
                        } else if (churnFreq >= warmChurnThresh) {
                            requiredIdle = 4U;
                        }
                    }
                    bool canUnlink = batchCount < maxBatch &&
                                     (avail - batchCount > minSafeFree);
                    if (canUnlink &&
                        (aggressive || r->idleCycles >= requiredIdle)) {
                        heap->freeHotBitmap[w] &= ~bitMask;
                        // Mark RECLAIMING while unlocked so
                        // AllocHumongousRegions and TryShrinkTail never claim
                        // a region mid-madvise.
                        atomic_store_explicit(&r->state,
                                              HELIX_REGION_RECLAIMING,
                                              memory_order_release);
                        batch[batchCount++] = id;
                    } else if (!aggressive && canUnlink &&
                               r->idleCycles >= 2U &&
                               r->idleCycles < requiredIdle) {
                        atomic_fetch_add_explicit(
                            &heap->decaySketchProtectedSkips, 1ULL,
                            memory_order_relaxed);
                    }
                }
            }
        }

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        // Second stage on Linux: transition MUZZY (MADV_FREE) regions in
        // freeColdBitmap to CLEAN (MADV_DONTNEED) after sustained idle time
        // (only when MADV_DONTNEED actually zeroes anonymous pages).
        if (canPromoteMuzzyToClean) {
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
                    uintptr_t dirty = atomic_load_explicit(
                        &r->dirtyLimit, memory_order_relaxed);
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
        }
#endif

        // Cross-platform cold pass for non-tail pre-touched CLEAN regions:
        // keep recently pre-touched lookahead regions warm within `warmFloor`
        // during non-aggressive ticks, and release excess / aggressive regions
        // back to the OS so non-tail pre-touched RSS cannot leak indefinitely.
        uint32_t warmUsed = hotDirtySeen;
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
                if (r->decayState != HELIX_REGION_DECAY_CLEAN ||
                    !HelixRegion_HasFlagRelaxed(r,
                                                HELIX_REGION_FLAG_PRETOUCHED)) {
                    continue;
                }
                if (!aggressive && warmUsed < warmFloor) {
                    warmUsed++;
                    continue;
                }
                if (r->idleCycles < 255U)
                    r->idleCycles++;
                bool canUnlink = (avail - batchCount > minSafeFree);
                if (canUnlink && (aggressive || r->idleCycles >= 4U)) {
                    heap->freeColdBitmap[w] &= ~bitMask;
                    atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                                          memory_order_release);
                    batch[batchCount++] = id;
                }
            }
        }

        if (batchCount > 0U) {
            atomic_fetch_sub_explicit(&heap->freeRegionCount, batchCount,
                                      memory_order_relaxed);
        }
        mutex_unlock(&heap->regionLock);

        if (batchCount == 0U)
            break;

        helixReleaseBatchCoalesced(heap, batch, batchCount, aggressive);

        // Return cooled regions to freeColdBitmap (or freeHotBitmap if madvise
        // failed and decayState stayed DIRTY).
        mutex_lock(&heap->regionLock);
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
}

void HelixHeap_DecayFreeRegions(HelixHeap *heap) {
    HelixHeap_DecayFreeRegionsMode(heap, false);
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
    helixFreeBitmapRemoveRangeLocked(heap, newCommitted, shrinkCount);
    for (uint32_t i = newCommitted; i < oldCommitted; i++) {
        atomic_store_explicit(&heap->regions[i].state, HELIX_REGION_RECLAIMING,
                              memory_order_release);
    }
    mutex_unlock(&heap->regionLock);

    // Phase 2: Release backing physical pages outside regionLock in a single
    // coalesced range call per release-mode run (zero THP page splitting).
    helixReleaseContiguousRange(heap, newCommitted, shrinkCount, true);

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
        // lock-free contention expansion in HelixActivePool_NoteContention).
        HelixActiveRegionPool *pools[6] = {
            &heap->activeYoungPool,       &heap->activeOldCopyPool,
            &heap->activeOldLeafCopyPool, &heap->activeSurvivorCopyPool,
            &heap->activeRawPtrPool,      &heap->activePinnedPool};
        for (int p = 0; p < 6; p++) {
            uint32_t maxTierStripes =
                HelixActivePool_MaxStripesFor(heap, pools[p], newCommitted);
            uint32_t curS = atomic_load_explicit(&pools[p]->stripeCount,
                                                 memory_order_acquire);
            while (curS > maxTierStripes) {
                if (atomic_compare_exchange_weak_explicit(
                        &pools[p]->stripeCount, &curS, maxTierStripes,
                        memory_order_acq_rel, memory_order_acquire)) {
                    atomic_store_explicit(&pools[p]->contentionCounter, 0U,
                                          memory_order_relaxed);
                    break;
                }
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
