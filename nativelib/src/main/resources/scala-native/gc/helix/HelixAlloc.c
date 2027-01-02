#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixHeapInternal.h"
#include "HelixAllocProfile.h"
#include "HelixAssist.h"
#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixHeapDump.h"
#include "HelixObject.h"
#include "HelixSynchronizer.h"
#include "HelixTrace.h"
#include "shared/GCConfig.h"
#include "shared/Time.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(TARGET_PLAYDATE) &&      \
    !defined(_WIN32)
#include <time.h>
#endif

extern void *scalanative_createOutOfMemoryError(void);
extern void *scalanative_createAllocStallTimeoutError(void);
__attribute__((noreturn)) extern void scalanative_throw(void *obj);
__attribute__((noreturn)) extern void
scalanative_throwOutOfMemoryErrorFallback(void);
__attribute__((noreturn)) extern void
scalanative_throwAllocStallTimeoutErrorFallback(void);

static void returnUntouchedFreshRegion(HelixHeap *heap, HelixRegion *r,
                                       HelixRegionState oldState);
static void helixReturnSliceTail(HelixHeap *heap, uint32_t regionId,
                                 uintptr_t cursor, uintptr_t limit);

enum {
    HELIX_EMERGENCY_OOM_NONE = 0U,
    HELIX_EMERGENCY_OOM_HEAP_SPACE = 1U,
    HELIX_EMERGENCY_OOM_STALL_TIMEOUT = 2U
};

// Thread-local reentrancy tracker `((uint64_t)kind << 32) | regionId` active
// strictly while constructing an OutOfMemoryError inside the emergency TLAB.
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, uint64_t, helixEmergencyOomState,
                       0ULL);
#define helixEmergencyOomState SN_THREAD_LOCAL(helixEmergencyOomState)

static inline bool helix_isInEmergencyOom(void) {
    return UNLIKELY(helixEmergencyOomState != 0ULL);
}

static void helix_abortIfReentrantEmergencyOom(HelixHeap *heap);

// Per-thread Caffeine StripedBuffer/Striped64 collision probe fallback for GC
// worker threads (mutators use `self->poolProbe` directly in-register with zero
// extra TLS access).
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, uint32_t, helixWorkerPoolProbe,
                       0U);
#define helixWorkerPoolProbe SN_THREAD_LOCAL(helixWorkerPoolProbe)

static atomic_uint_fast32_t s_helixPoolProbeSeq = 1U;

static inline uint32_t *helixCurrentPoolProbePtr(MutatorThread *self) {
    return (self != NULL) ? &self->poolProbe : &helixWorkerPoolProbe;
}

static inline uint32_t helixPoolSelectStripeCount(const HelixHeap *heap,
                                                  uint32_t stripes,
                                                  MutatorThread *self,
                                                  uintptr_t fallbackSalt) {
    if (LIKELY(stripes <= 1U)) {
        return 0U;
    }
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES)) {
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    }
    int cpuId = HelixHeap_CurrentCpuId();
    uint32_t *probePtr = helixCurrentPoolProbePtr(self);
    uint32_t p = *probePtr;
    if (cpuId < 0 && UNLIKELY(p == 0U)) {
        uint32_t seq = atomic_fetch_add_explicit(&s_helixPoolProbeSeq, 1U,
                                                 memory_order_relaxed);
        p = HelixHeap_SeedPoolProbe(fallbackSalt, seq);
        *probePtr = p;
    }
    return HelixHeap_SelectStripeForHeapWithProbe(heap, cpuId, p, fallbackSalt,
                                                  stripes);
}

static inline uint32_t helixPoolSelectStripe(const HelixHeap *heap,
                                             const HelixActiveRegionPool *pool,
                                             MutatorThread *self,
                                             uintptr_t fallbackSalt) {
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    return helixPoolSelectStripeCount(heap, stripes, self, fallbackSalt);
}

static inline void helixPoolRehashOnCollision(const HelixHeap *heap,
                                              const HelixActiveRegionPool *pool,
                                              MutatorThread *self,
                                              uintptr_t fallbackSalt) {
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (stripes <= 1U) {
        return;
    }
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES)) {
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    }
    int cpuId = HelixHeap_CurrentCpuId();
    uint32_t *probePtr = helixCurrentPoolProbePtr(self);
    uint32_t seq = (*probePtr == 0U)
                       ? atomic_fetch_add_explicit(&s_helixPoolProbeSeq, 1U,
                                                   memory_order_relaxed)
                       : 0U;
    HelixHeap_RehashPoolProbeForHeap(heap, probePtr, cpuId, fallbackSalt, seq,
                                     stripes);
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
        uintptr_t prevCur = cur;
        if (atomic_compare_exchange_weak_explicit(&r->top, &cur, cur + take,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed)) {
            if (outRetries != NULL)
                *outRetries = retries;
            if (zeroSlice) {
                uintptr_t dirty =
                    atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
                helixZeroClaimedRange(cur, cur + take, dirty);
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
        // Count only genuine contention where another thread advanced `r->top`
        // (ignoring spurious ARM64 LL/SC weak-CAS failures).
        if (cur != prevCur) {
            retries++;
        }
    }
}

static bool tryRefillFromActivePoolEx(
    HelixHeap *heap, HelixActiveRegionPool *pool, HelixAllocBuffer *buf,
    HelixRegionState targetState, uint8_t targetAge, size_t alignedSize,
    size_t refillSize, bool zeroSlice, uintptr_t threadSalt, bool requireLeaf) {
    if (pool == NULL || buf == NULL)
        return false;
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (UNLIKELY(stripes == 0U))
        stripes = 1U;
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    MutatorThread *self = (stripes > 1U) ? currentMutatorThread : NULL;
    uint32_t start =
        (stripes > 1U)
            ? helixPoolSelectStripeCount(heap, stripes, self, threadSalt)
            : 0U;
    uint32_t mask = stripes - 1U;
    for (uint32_t s = 0; s < stripes; s++) {
        uint32_t idx = (start + s) & mask;
        uint32_t activeId =
            atomic_load_explicit(&pool->slots[idx], memory_order_acquire);
        if (!helixIsRegionEligibleForPoolEx(heap, activeId, targetState,
                                            targetAge, requireLeaf))
            continue;
        uint32_t retries = 0U;
        bool ok = refillBufferFromRegion(heap, buf, &heap->regions[activeId],
                                         alignedSize, refillSize, zeroSlice,
                                         &retries);
        if (UNLIKELY(retries >= 2U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
            helixPoolRehashOnCollision(heap, pool, currentMutatorThread,
                                       threadSalt);
        }
        if (ok) {
            return true;
        }
    }
    return false;
}

static void *allocFromBufferOrNewRegionEx(
    HelixHeap *heap, HelixAllocBuffer *buf, HelixActiveRegionPool *pool,
    uintptr_t threadSalt, HelixRegionState targetState, uint8_t targetAge,
    size_t alignedSize, size_t refillSize, HelixReserveMode reserveMode,
    bool zeroMemory, bool allowGrow, bool isLeaf) {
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
        uint32_t stripeIdx = 0U;
        for (int retry = 0; retry < 4; retry++) {
            stripeIdx = (pool != NULL)
                            ? helixPoolSelectStripe(
                                  heap, pool, currentMutatorThread, threadSalt)
                            : 0U;
            HelixRegion *r = helix_allocRegionForPoolModeEx(
                heap, pool, stripeIdx, targetState, targetAge, alignedSize,
                reserveMode, allowGrow, isLeaf);
            if (r == NULL) {
                return NULL;
            }
            uint32_t casRetries = 0U;
            if (refillBufferFromRegion(heap, buf, r, alignedSize, want,
                                       zeroMemory, &casRetries)) {
                if (UNLIKELY(pool != NULL && casRetries >= 2U)) {
                    HelixActivePool_NoteContention(heap, pool, casRetries);
                    helixPoolRehashOnCollision(heap, pool, currentMutatorThread,
                                               threadSalt);
                }
                uintptr_t ptr = buf->cursor;
                __atomic_store_n(&buf->cursor, ptr + alignedSize,
                                 __ATOMIC_RELAXED);
                return (void *)ptr;
            }
            if (UNLIKELY(pool != NULL && casRetries >= 2U)) {
                HelixActivePool_NoteContention(heap, pool, casRetries);
                helixPoolRehashOnCollision(heap, pool, currentMutatorThread,
                                           threadSalt);
            }
        }
        // All 4 shared-pool attempts returned non-NULL regions but lost the
        // lock-free `r->top` CAS race against concurrent workers/mutators.
        // Pop one private uncontended region (pool == NULL), claim our slice
        // first to eliminate shared-pool CAS loss as a cause of false OOM /
        // evacuation abort under contention, then publish any remainder into
        // `pool->slots[stripeIdx]`.
        HelixRegion *privR = helix_allocRegionModeEx(
            heap, targetState, targetAge, reserveMode, allowGrow, isLeaf);
        if (privR == NULL) {
            return NULL;
        }
        bool claimed = refillBufferFromRegion(heap, buf, privR, alignedSize,
                                              want, zeroMemory, NULL);
        if (UNLIKELY(!claimed)) {
            returnUntouchedFreshRegion(heap, privR, targetState);
            return NULL;
        }
        if (pool != NULL) {
            uintptr_t privEnd =
                HelixRegion_End(heap->heapBase, heap->regionShift, privR->id);
            size_t privRem =
                privEnd > buf->limit ? (size_t)(privEnd - buf->limit) : 0U;
            if (privRem > 0U) {
                for (int pub = 0; pub < 2; pub++) {
                    uint32_t curSlot = atomic_load_explicit(
                        &pool->slots[stripeIdx], memory_order_acquire);
                    bool shouldPublish = !helixIsRegionEligibleForPoolEx(
                        heap, curSlot, targetState, targetAge, isLeaf);
                    if (!shouldPublish) {
                        uintptr_t curEnd = HelixRegion_End(
                            heap->heapBase, heap->regionShift, curSlot);
                        uintptr_t curTop = atomic_load_explicit(
                            &heap->regions[curSlot].top, memory_order_relaxed);
                        size_t curRem =
                            curEnd > curTop ? (size_t)(curEnd - curTop) : 0U;
                        shouldPublish = (privRem > curRem);
                    }
                    if (!shouldPublish) {
                        break;
                    }
                    if (atomic_compare_exchange_strong_explicit(
                            &pool->slots[stripeIdx], &curSlot, privR->id,
                            memory_order_acq_rel, memory_order_relaxed)) {
                        break;
                    }
                }
            }
        }
        uintptr_t ptr = buf->cursor;
        __atomic_store_n(&buf->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
        return (void *)ptr;
    }

    HelixRegion *r = helix_allocRegionModeEx(heap, targetState, targetAge,
                                             reserveMode, allowGrow, isLeaf);
    if (r == NULL) {
        return NULL;
    }
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
    atomic_store_explicit(&r->top, base + alignedSize, memory_order_release);
    if (zeroMemory) {
        uintptr_t dirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
        helixZeroClaimedRange(base, base + alignedSize, dirty);
        HelixBitmap_SetExclusiveRelaxed(&heap->allocBitmap,
                                        HelixHeap_GranuleIndex(heap, base));
    }
    return (void *)base;
}

static inline size_t helixTlabTargetSize(const HelixHeap *heap,
                                         const HelixAllocBuffer *tlab,
                                         bool isLeaf) {
    if (UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                      memory_order_relaxed))) {
        return HELIX_ALLOC_BITMAP_WORD_BYTES;
    }
    size_t maxRefill =
        isLeaf ? heap->leafTlabMaxRefillSize : heap->tlabMaxRefillSize;
    size_t target = heap->tlabMinRefillSize;
    if (tlab != NULL && tlab->nextPlabSize >= heap->tlabMinRefillSize) {
        target = tlab->nextPlabSize;
    }
    if (target > maxRefill) {
        target = maxRefill;
    }
    return target;
}

static inline void helixTlabAdvanceSize(const HelixHeap *heap,
                                        HelixAllocBuffer *tlab,
                                        size_t currentTarget, bool isLeaf) {
    if (tlab == NULL || UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                                      memory_order_relaxed)))
        return;
    size_t maxRefill =
        isLeaf ? heap->leafTlabMaxRefillSize : heap->tlabMaxRefillSize;
    size_t base = currentTarget < heap->tlabMinRefillSize
                      ? heap->tlabMinRefillSize
                      : currentTarget;
    // Double on consecutive refills within a Young cycle up to the pool's
    // refill cap so hot carrier threads cut slow-path r->top CAS traffic.
    size_t next = Helix_AlignUp(base << 1, HELIX_ALLOC_BITMAP_WORD_BYTES);
    if (next > maxRefill) {
        next = maxRefill;
    }
    tlab->nextPlabSize = (uint32_t)next;
}

static inline size_t helixPlabTargetSize(const HelixAllocBuffer *plab,
                                         size_t alignedSize) {
    if (plab != NULL && plab->nextPlabSize == HELIX_ALLOC_BITMAP_WORD_BYTES) {
        // Tiny-PLAB assist mode: keep refill slices to 1 allocBitmap word
        // (512B) so short mutator assist bursts never strand 4-32 KiB
        // unreachable tail holes across shared Survivor/Old copy stripes.
        return alignedSize > HELIX_ALLOC_BITMAP_WORD_BYTES
                   ? alignedSize
                   : HELIX_ALLOC_BITMAP_WORD_BYTES;
    }
    size_t target = HELIX_PLAB_MIN_SIZE;
    if (plab != NULL && plab->nextPlabSize >= HELIX_PLAB_MIN_SIZE) {
        target = plab->nextPlabSize;
    }
    return alignedSize > target ? alignedSize : target;
}

static inline void helixPlabAdvanceSize(const HelixHeap *heap,
                                        HelixAllocBuffer *plab,
                                        size_t currentTarget,
                                        HelixRegionState targetState) {
    if (heap == NULL || plab == NULL ||
        plab->nextPlabSize == HELIX_ALLOC_BITMAP_WORD_BYTES)
        return;
    size_t base = currentTarget < HELIX_PLAB_MIN_SIZE ? HELIX_PLAB_MIN_SIZE
                                                      : currentTarget;
    size_t next =
        Helix_AlignUp(base + (base >> 1), HELIX_ALLOC_BITMAP_WORD_BYTES);
    size_t maxPlab = heap->regionSize >> 3;
    if (maxPlab > HELIX_PLAB_SIZE) {
        maxPlab = HELIX_PLAB_SIZE;
    }
    if (targetState == HELIX_REGION_OLD) {
        uint32_t comm = HelixHeap_CommittedRegions(heap);
        if (comm >= heap->maxRegions) {
            uint32_t freeNow = atomic_load_explicit(&heap->freeRegionCount,
                                                    memory_order_relaxed);
            uint32_t reserveNow = HelixHeap_MinFreeReserveRegions(heap);
            if ((uint64_t)freeNow <= (uint64_t)reserveNow * 2ULL) {
                // Tight fixed-cap Old compaction: cap worker PLAB slices to
                // 4 KiB so 4 workers x 2 copy pools strand <= 32 KiB instead
                // of 256 KiB per group, enabling >96% dense packing.
                maxPlab = HELIX_PLAB_MIN_SIZE;
            }
        }
    }
    if (maxPlab < HELIX_PLAB_MIN_SIZE) {
        maxPlab = HELIX_PLAB_MIN_SIZE;
    }
    if (next > maxPlab) {
        next = maxPlab;
    }
    plab->nextPlabSize = (uint32_t)next;
}

void *helix_allocCopyMode(HelixHeap *heap, HelixAllocBuffer *plab,
                          HelixRegionState targetState, uint8_t targetAge,
                          size_t alignedSize, HelixReserveMode reserveMode,
                          bool isLeaf) {
    bool useLeaf = (isLeaf && targetState == HELIX_REGION_OLD);
    size_t plabTarget = helixPlabTargetSize(plab, alignedSize);
    if (plab != NULL && plab->regionId != UINT32_MAX) {
        // Verify PLAB still belongs to a compatible non-CSet region of
        // targetState, age, and leaf segregation class.
        HelixRegion *curR = &heap->regions[plab->regionId];
        if (atomic_load_explicit(&curR->state, memory_order_acquire) !=
                (int)targetState ||
            atomic_load_explicit(&curR->age, memory_order_relaxed) !=
                targetAge ||
            (targetState == HELIX_REGION_OLD &&
             HelixRegion_HasFlag(curR, HELIX_REGION_FLAG_LEAF) != useLeaf) ||
            atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[plab->regionId],
                memory_order_acquire) != HELIX_CSET_NONE) {
            bool keepTiny =
                (plab->nextPlabSize == HELIX_ALLOC_BITMAP_WORD_BYTES);
            HelixHeap_RetirePlab(heap, plab);
            if (keepTiny) {
                plab->nextPlabSize = HELIX_ALLOC_BITMAP_WORD_BYTES;
            }
            plabTarget = helixPlabTargetSize(plab, alignedSize);
        } else if (plab->cursor + alignedSize <= plab->limit) {
            uintptr_t ptr = plab->cursor;
            plab->cursor += alignedSize;
            return (void *)ptr;
        } else if (refillBufferFromRegion(heap, plab, curR, alignedSize,
                                          plabTarget, false, NULL)) {
            helixPlabAdvanceSize(heap, plab, plabTarget, targetState);
            if (plab->cursor + alignedSize <= plab->limit) {
                uintptr_t ptr = plab->cursor;
                plab->cursor += alignedSize;
                return (void *)ptr;
            }
        }
    }

    size_t want = plabTarget;
    // Reuse shared active Old / Old-Leaf / Survivor To-Space regions before
    // allocating a brand-new region so small promotions and multi-age survivors
    // pack densely across GC cycles and parallel workers.
    HelixActiveRegionPool *activePool = NULL;
    _Atomic(uint32_t) *ageSlot = NULL;
    if (plab != NULL) {
        if (targetState == HELIX_REGION_OLD) {
            activePool = useLeaf ? &heap->activeOldLeafCopyPool
                                 : &heap->activeOldCopyPool;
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
        tryRefillFromActivePoolEx(heap, activePool, plab, targetState,
                                  targetAge, alignedSize, want, false,
                                  threadSalt, useLeaf)) {
        helixPlabAdvanceSize(heap, plab, want, targetState);
        if (plab->cursor + alignedSize <= plab->limit) {
            uintptr_t ptr = plab->cursor;
            plab->cursor += alignedSize;
            return (void *)ptr;
        }
    }
    uint32_t seenAgeId = UINT32_MAX;
    if (ageSlot != NULL && want <= heap->regionSize) {
        seenAgeId = atomic_load_explicit(ageSlot, memory_order_acquire);
        if (helixIsRegionEligibleForPool(heap, seenAgeId, targetState,
                                         targetAge) &&
            refillBufferFromRegion(heap, plab, &heap->regions[seenAgeId],
                                   alignedSize, want, false, NULL)) {
            helixPlabAdvanceSize(heap, plab, want, targetState);
            if (plab->cursor + alignedSize <= plab->limit) {
                uintptr_t ptr = plab->cursor;
                plab->cursor += alignedSize;
                return (void *)ptr;
            }
        }
    }

    void *res = allocFromBufferOrNewRegionEx(
        heap, plab, activePool, threadSalt, targetState, targetAge, alignedSize,
        want, reserveMode, false, true, useLeaf);
    if (res != NULL && plab != NULL) {
        helixPlabAdvanceSize(heap, plab, want, targetState);
        if (ageSlot != NULL && plab->regionId != UINT32_MAX) {
            atomic_compare_exchange_strong_explicit(
                ageSlot, &seenAgeId, plab->regionId, memory_order_acq_rel,
                memory_order_relaxed);
        }
    }
    return res;
}

void *HelixHeap_AllocCopyEx(HelixHeap *heap, HelixAllocBuffer *plab,
                            HelixRegionState targetState, uint8_t targetAge,
                            size_t alignedSize, bool allowReserve,
                            bool isLeaf) {
    return helix_allocCopyMode(
        heap, plab, targetState, targetAge, alignedSize,
        allowReserve ? HELIX_RESERVE_GC : HELIX_RESERVE_NONE, isLeaf);
}

void HelixHeap_UndoCopy(HelixHeap *heap, HelixAllocBuffer *plab, void *copy,
                        size_t alignedSize) {
    if (copy == NULL) {
        return;
    }
    // Called exclusively on TryInstallForwarding CAS loss before
    // allocBitmap publication: scrub the unpublished header and pre-armed
    // 0x7U lockWord before rewinding the PLAB cursor so linear/diagnostic
    // walkers never observe an abandoned half-header in [cursor, limit) or
    // super-regions.
#ifdef GC_ASSERTIONS
    assert(!HelixBitmap_Test(&heap->allocBitmap,
                             HelixHeap_GranuleIndex(heap, (uintptr_t)copy)));
#endif
    HelixObject_StoreHeaderRelaxed((Object *)copy, 0U);
#ifdef USES_SEPARATE_LOCKWORD
    __atomic_store_n(&((Object *)copy)->header.lockWord, 0U, __ATOMIC_RELAXED);
#endif
    if (plab != NULL && plab->cursor == (uintptr_t)copy + alignedSize) {
        if (plab->regionId != UINT32_MAX) {
            helixRegionRaiseDirtyLimit(&heap->regions[plab->regionId],
                                       (uintptr_t)copy + alignedSize);
        }
        plab->cursor = (uintptr_t)copy;
    }
}

// Give the unused tail `[cursor, limit)` of a claimed slice back to its region.
// Only possible while the slice is still the last one of the region: the CAS
// fails, and the tail stays unused, once another thread has claimed the memory
// behind `limit`. Lowering `r->top` below such a claim would hand out (and
// zero) memory that is in use.
static void helixReturnSliceTail(HelixHeap *heap, uint32_t regionId,
                                 uintptr_t cursor, uintptr_t limit) {
    uintptr_t alignedCursor =
        Helix_AlignUp(cursor, HELIX_ALLOC_BITMAP_WORD_BYTES);
    if (alignedCursor >= limit) {
        return;
    }
    HelixRegion *r = &heap->regions[regionId];
    if (atomic_load_explicit(&r->state, memory_order_acquire) ==
        HELIX_REGION_FREE) {
        return;
    }
    uintptr_t minTop = atomic_load_explicit(&r->tams, memory_order_acquire);
    if (atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire) &&
        HelixHeap_HasOldMetadata(heap) &&
        heap->oldPhase4YoungLimitOff != NULL) {
        uintptr_t p4Lim =
            HelixRegion_Base(heap->heapBase, heap->regionShift, regionId) +
            (uintptr_t)atomic_load_explicit(
                &heap->oldPhase4YoungLimitOff[regionId], memory_order_acquire);
        if (p4Lim > minTop) {
            minTop = p4Lim;
        }
    }
    if (alignedCursor < minTop) {
        return;
    }
    // Record the full claimed limit as potentially dirty BEFORE rolling r->top
    // back, so any speculative memcpy rolled back via HelixHeap_UndoCopy is
    // guaranteed to be zeroed if this region is later recycled as
    // HELIX_REGION_YOUNG.
    helixRegionRaiseDirtyLimit(r, limit);
    uintptr_t expected = limit;
    atomic_compare_exchange_strong_explicit(&r->top, &expected, alignedCursor,
                                            memory_order_acq_rel,
                                            memory_order_relaxed);
}

void HelixHeap_RetirePlab(HelixHeap *heap, HelixAllocBuffer *plab) {
    if (plab == NULL)
        return;
    if (plab->regionId != UINT32_MAX && plab->cursor < plab->limit) {
        helixReturnSliceTail(heap, plab->regionId, plab->cursor, plab->limit);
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
        // Pre-dirty cards for non-TLAB (Humongous / pinned Old) reference-
        // bearing fresh allocations so AOT-compiled initializing stores
        // (dynamic-length Arrayalloc, Arrays.copyOf, large Classalloc) safely
        // elide post-write card marks; direct Young allocations return early
        // inside HelixBarrier_MarkCardsRange.
        if (!HelixObject_IsPointerFree(rtti)) {
            HelixBarrier_MarkCardsRange(heap, (uintptr_t)obj, alignedSize);
        }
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
    } else if (alignedSize >= HELIX_YOUNG_LEAF_MIN_BYTES &&
               HelixObject_IsPointerFree(rtti) &&
               HelixRegion_HasFlag(
                   &heap->regions[HelixHeap_RegionIndex(heap, (uintptr_t)obj)],
                   HELIX_REGION_FLAG_LEAF)) {
        // Publish per-object allocBitmap bits strictly for `>= 512 B` Young
        // `LEAF` allocations (after `ArrayHeader_SetDimensions` and
        // `Object_SetRtti`) so `HelixHeap_FindObjectContaining` resolves
        // interior FFI pointers (`pin_raw_ptr` / `pin_scoped` / stack roots)
        // in O(1) without adding release-atomic bitmap traffic on unsegregated
        // non-FFI workloads.
        HelixBitmap_SetExclusiveRelease(&heap->allocBitmap, granule);
    }

    // ObjectTracer owners (virtual-thread SuspendedStacks) register via
    // scalanative_GC_trace_owned before their captured stacks leave global
    // roots; intrinsically pinned BlobArrays require permanent pinning plus
    // specialObjects tracking; non-array objects with conservative raw-pointer
    // fields (e.g. boxed `unsafe.Ptr`) are tracked via lock-free L1 specialBuf
    // (without permanently pinning their own region) so Init-Young /
    // Init-Group-g STW pin any interior-pointer target before evacuation.
    if (HelixObject_IsIntrinsicPinned(rtti)) {
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        // Ensure allocBitmap bit is set for specialObjects so Init-Young STW
        // verifies liveness in O(1) instead of walking Young TLAB slices
        // (already published above whenever `!usedTlab || self == NULL`).
        if (UNLIKELY(usedTlab && self != NULL)) {
            HelixBitmap_SetAtomic(&heap->allocBitmap, granule);
        }
        // Set PIN_BITMAP_DIRTY conservatively BEFORE publishing the pinBitmap
        // granule bit so `pinBitmap[g] == 1 => PIN_BITMAP_DIRTY == 1` holds
        // with zero window.
        HelixRegion_SetFlag(&heap->regions[rIdx],
                            HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
        if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
            HelixHeap_RecordPermanentPin(heap, &heap->regions[rIdx], false);
        }
        // Stage in lock-free L1 `self->specialBuf` + Caffeine MPSC drain
        // instead of contending on global `specialObjectsLock` per BlobArray
        // allocation; every STW root scan flushes all mutator specialBufs.
        HelixHeap_RegisterSpecialObjectFast(heap, self, obj);
    } else if (UNLIKELY(HelixObject_HasRawPtrFields(rtti))) {
        atomic_thread_fence(memory_order_release);
        HelixBitmap_SetAtomic(&heap->allocBitmap, granule);
        HelixHeap_RegisterSpecialObjectFast(heap, self, obj);
    }
    if (UNLIKELY(HelixAllocProfile_IsEnabled())) {
        HelixAllocProfile_OnSlowAlloc(self, obj, rtti, alignedSize, usedTlab);
    }
    if (UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                      memory_order_relaxed))) {
        atomic_fetch_add_explicit(&heap->nocacheSlowAllocs, 1ULL,
                                  memory_order_relaxed);
        if (self != NULL && !helix_isInEmergencyOom() &&
            self->tlab.limit > self->tlab.cursor) {
            if (self->tlabSampleEnd < self->tlab.limit) {
                self->tlabSampleEnd = self->tlab.limit;
            }
            self->tlab.limit = self->tlab.cursor;
        }
    }
}

static inline bool hasFreeRegionCountForMutator(const HelixHeap *heap,
                                                uint32_t minRegionsNeeded) {
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t reserve = HelixHeap_EffectiveMutatorMinFree(heap);
    if (minRegionsNeeded <= 1U) {
        return freeR > reserve;
    }
    return freeR >= minRegionsNeeded && (freeR - minRegionsNeeded) >= reserve;
}

static inline bool hasFreeRegionsForMutator(HelixHeap *heap,
                                            uint32_t minRegionsNeeded) {
    if (minRegionsNeeded <= 1U) {
        return hasFreeRegionCountForMutator(heap, 1U);
    }
    return HelixHeap_HasContiguousFreeRunEx(heap, minRegionsNeeded, false);
}

static inline bool canMutatorDipIntoEvacReserve(const HelixHeap *heap,
                                                int fullGcsObserved) {
    return fullGcsObserved >= 2 &&
           !atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) &&
           !atomic_load_explicit(&heap->oldGroupEvacActive,
                                 memory_order_acquire);
}

static inline void helix_stallEnterUnmanaged(MutatorThread *self,
                                             bool *stallUnmanaged) {
    if (self != NULL && !*stallUnmanaged &&
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(self);
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
        *stallUnmanaged = true;
    }
}

static inline void helix_stallLeaveUnmanaged(MutatorThread *self,
                                             bool *stallUnmanaged) {
    if (self != NULL && *stallUnmanaged) {
        *stallUnmanaged = false;
        HelixMutatorThread_Admit(self);
    }
}

// Caller must already be in `Unmanaged` state (or unattached `self == NULL`).
static void helix_waitBgProgressSliceUnmanaged(HelixHeap *heap, uint64_t waitNs,
                                               uint32_t minRegionsNeeded,
                                               uint32_t targetFreeFloor) {
    if (atomic_load_explicit(&heap->bgInitState, memory_order_acquire) ==
        HELIX_BG_RUNNING) {
        // Check contiguous-run availability strictly outside `bgLock` so we
        // never nest `regionLock` inside `bgLock`.
        bool contigMissing =
            (targetFreeFloor == 0U && minRegionsNeeded > 1U &&
             !HelixHeap_HasContiguousFreeRunEx(heap, minRegionsNeeded, false));
        helix_mutex_lock(&heap->bgLock);
        bool needWait =
            contigMissing ||
            ((targetFreeFloor > 0U)
                 ? (atomic_load_explicit(&heap->freeRegionCount,
                                         memory_order_acquire) <=
                    targetFreeFloor)
                 : !hasFreeRegionCountForMutator(heap, minRegionsNeeded));
        if (needWait &&
            (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
             atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
             atomic_load_explicit(&heap->bgYoungRunning,
                                  memory_order_acquire) ||
             atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire) ||
             atomic_load_explicit(&heap->bgRequestYoung,
                                  memory_order_acquire) ||
             atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire))) {
            uint64_t clampedNs = (waitNs > 0ULL) ? waitNs : 1000000ULL;
            helix_cond_timedwait_ns(&heap->bgDoneCond, &heap->bgLock,
                                    clampedNs);
        }
        helix_mutex_unlock(&heap->bgLock);
    } else {
        HelixMutator_SafeYieldBackoff(false);
    }
}

static void helix_waitBgProgressSliceEx(HelixHeap *heap, uint64_t waitNs,
                                        uint32_t minRegionsNeeded,
                                        uint32_t targetFreeFloor) {
    MutatorThread *self = currentMutatorThread;
    bool switched = false;
    helix_stallEnterUnmanaged(self, &switched);
    helix_waitBgProgressSliceUnmanaged(heap, waitNs, minRegionsNeeded,
                                       targetFreeFloor);
    helix_stallLeaveUnmanaged(self, &switched);
}

void helix_waitBgProgressSlice(HelixHeap *heap, uint64_t waitNs) {
    helix_waitBgProgressSliceEx(heap, waitNs, 1U, 0U);
}

void helix_waitBgProgressSliceForSpan(HelixHeap *heap, uint64_t waitNs,
                                      uint32_t minRegionsNeeded) {
    helix_waitBgProgressSliceEx(
        heap, waitNs, minRegionsNeeded > 0U ? minRegionsNeeded : 1U, 0U);
}

static inline uint64_t helixCurrentThreadCpuNanos(void) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(TARGET_PLAYDATE) &&      \
    !defined(_WIN32) && defined(CLOCK_THREAD_CPUTIME_ID)
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0) {
        return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
    }
#endif
    return 0ULL;
}

// Gap-free check for any active GC or pending async Old GC handoff.
// Reads `bgRequestOld` BEFORE `bgOldRunning` BEFORE `oldGcActive` (all
// `acquire`) to pair with `oldBgThread`'s reverse publication order
// (`bgOldRunning = true (release)` -> `bgRequestOld = false (acq_rel)`),
// preventing a window where a mutator misses an in-flight async Old GC handoff
// and escalates prematurely to Full STW.
static inline bool helix_isGcActiveOrOldPending(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->bgRequestOld, memory_order_acquire) ||
           atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire) ||
           atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
           atomic_load_explicit(&heap->oldGroupEvacActive,
                                memory_order_acquire) ||
           atomic_load_explicit(&heap->youngGcActive, memory_order_acquire);
}

// Compute the `oldGcCount` target representing a fresh Old GC cycle starting
// after slow-path entry. Reads `c0 = oldGcCount` -> `oldActive = oldGcActive
// || bgOldRunning` -> `c1 = oldGcCount` (all `acquire`; `oldGroupEvacActive`
// is strictly nested inside `oldGcActive`, and `HelixOldEvac.c` atomically
// increments `oldGcCount` before clearing `oldGcActive`/`bgOldRunning`): if
// `c1 != c0`, a cycle just published `c1` so `c1 + 1` demands a strictly newer
// cycle; if `oldActive && c1 == c0`, the active cycle has not incremented
// `oldGcCount` yet so `c1 + 2` skips past its completion; otherwise no Old
// cycle was active before `c1` so `c1 + 1` is already post-entry.
static inline uint64_t helix_computeEntryOldTarget(const HelixHeap *heap) {
    uint64_t c0 = atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire);
    uint64_t c1 = atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
    uint64_t delta = (oldActive && c1 == c0) ? 2ULL : 1ULL;
    return (UINT64_MAX - c1 < delta) ? UINT64_MAX : (c1 + delta);
}

static inline bool helix_hasRepeatedZeroReclaimOld(const HelixHeap *heap) {
    return atomic_load_explicit(&heap->consecutiveZeroReclaimOldGcs,
                                memory_order_acquire) >= 2U;
}

static inline bool helix_isStallTimeoutExempt(const MutatorThread *self,
                                              bool forceExempt) {
    if (forceExempt || self == NULL) {
        return true;
    }
    if ((self->allocDeadlineContext & HELIX_ALLOC_CTX_EXEMPT_BIT) != 0ULL) {
        return true;
    }
    return HelixMutator_IsModuleInitActive() ||
           HelixCollector_IsInWeakRefCallback();
}

static inline bool helix_hasDeadlineExpired(uint64_t deadlineNs,
                                            uint64_t *outRemNs) {
    if (LIKELY(deadlineNs == 0ULL)) {
        if (outRemNs != NULL) {
            *outRemNs = UINT64_MAX;
        }
        return false;
    }
    uint64_t nowNs = helixMonotonicNowNs();
    if (UNLIKELY(nowNs == 0ULL)) {
        if (outRemNs != NULL) {
            *outRemNs = UINT64_MAX;
        }
        return false;
    }
    if (nowNs >= deadlineNs) {
        if (outRemNs != NULL) {
            *outRemNs = 0ULL;
        }
        return true;
    }
    if (outRemNs != NULL) {
        *outRemNs = deadlineNs - nowNs;
    }
    return false;
}

#define HELIX_SLOW_DEADLINE_RECORDED_BIT HELIX_ALLOC_CTX_EXEMPT_BIT

static inline uint64_t helix_armSlowAllocDeadline(const HelixHeap *heap,
                                                  MutatorThread *self,
                                                  bool forceExempt,
                                                  bool *outOwned) {
    if (helix_isStallTimeoutExempt(self, forceExempt) ||
        helix_isInEmergencyOom()) {
        return 0ULL;
    }
    uint64_t active =
        self->activeSlowAllocDeadlineNs & HELIX_ALLOC_CTX_DEADLINE_MASK;
    if (active != 0ULL) {
        return active;
    }
    uint64_t reqDeadline =
        self->allocDeadlineContext & HELIX_ALLOC_CTX_DEADLINE_MASK;
    uint64_t maxStallNs =
        atomic_load_explicit(&heap->maxAllocStallNs, memory_order_relaxed);
    if (reqDeadline == 0ULL && maxStallNs == 0ULL) {
        return 0ULL;
    }
    uint64_t deadline = reqDeadline;
    if (maxStallNs > 0ULL) {
        uint64_t nowNs = helixMonotonicNowNs();
        if (nowNs > 0ULL) {
            uint64_t stallDeadline =
                (HELIX_ALLOC_CTX_DEADLINE_MASK - nowNs < maxStallNs)
                    ? HELIX_ALLOC_CTX_DEADLINE_MASK
                    : (nowNs + maxStallNs);
            if (deadline == 0ULL || stallDeadline < deadline) {
                deadline = stallDeadline;
            }
        }
    }
    if (deadline != 0ULL) {
        self->activeSlowAllocDeadlineNs = deadline;
        if (outOwned != NULL) {
            *outOwned = true;
        }
    }
    return deadline;
}

static inline uint64_t
helix_ensureSlowAllocDeadline(const HelixHeap *heap, MutatorThread *self,
                              bool forceExempt, bool *ioArmed,
                              uint64_t *ioDeadlineNs, bool *ioOwned) {
    if (!(*ioArmed)) {
        *ioArmed = true;
        *ioDeadlineNs =
            helix_armSlowAllocDeadline(heap, self, forceExempt, ioOwned);
    }
    return *ioDeadlineNs;
}

static inline void helix_releaseSlowAllocDeadline(MutatorThread *self,
                                                  bool owned) {
    if (UNLIKELY(owned && self != NULL)) {
        self->activeSlowAllocDeadlineNs = 0ULL;
    }
}

static NOINLINE void helix_abortIfReentrantEmergencyOom(HelixHeap *heap) {
    uint64_t emState = helixEmergencyOomState;
    if (LIKELY(emState == 0ULL)) {
        return;
    }
    helixEmergencyOomState = 0ULL;
    uint8_t origKind = (uint8_t)(emState >> 32);
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        self->activeSlowAllocDeadlineNs = 0ULL;
        if (self->tlab.regionId != UINT32_MAX) {
            uintptr_t trueLim = self->tlabSampleEnd > self->tlab.limit
                                    ? self->tlabSampleEnd
                                    : self->tlab.limit;
            helixReturnSliceTail(heap, self->tlab.regionId, self->tlab.cursor,
                                 trueLim);
            HelixMutatorThread_FlushTlabMetrics(self);
            self->tlab.regionId = UINT32_MAX;
        }
        self->tlabSampleEnd = 0U;
        HelixMutatorThread_RetireRawPtrLab(self);
        HelixMutatorThread_RetireLeafTlab(self);
    }
    HelixManagedEntry_Abandon(self);
    if (origKind == HELIX_EMERGENCY_OOM_STALL_TIMEOUT) {
        scalanative_throwAllocStallTimeoutErrorFallback();
    }
    scalanative_throwOutOfMemoryErrorFallback();
}

__attribute__((noreturn)) static NOINLINE void
helix_abortOnStallTimeout(HelixHeap *heap, uint32_t minRegionsNeeded) {
    MutatorThread *self = currentMutatorThread;
    bool alreadyRecorded =
        (self != NULL && (self->activeSlowAllocDeadlineNs &
                          HELIX_SLOW_DEADLINE_RECORDED_BIT) != 0ULL);
    if (!alreadyRecorded) {
        uint64_t nowNs = (uint64_t)Time_current_nanos();
        atomic_fetch_add_explicit(&heap->allocStallCount, 1ULL,
                                  memory_order_relaxed);
        HelixTrace_RecordAllocStall("stall_timeout", nowNs, 0ULL, 0ULL, 0ULL,
                                    minRegionsNeeded);
        bool stallUnmanaged = false;
        helix_stallEnterUnmanaged(self, &stallUnmanaged);
        HelixSynchronizer_RecordAllocStall("stall_timeout", nowNs, 0ULL, 0ULL,
                                           0ULL);
        helix_stallLeaveUnmanaged(self, &stallUnmanaged);
    }
    atomic_fetch_add_explicit(&heap->allocStallTimeoutCount, 1ULL,
                              memory_order_relaxed);
    HelixHeap_ThrowOutOfMemoryReason(heap, HELIX_OOM_STALL_TIMEOUT);
}

static inline void
helix_maybePaceRedlineRefillEx(HelixHeap *heap, size_t allocBytes,
                               bool forceStallExempt, bool *ioDeadlineArmed,
                               uint64_t *ioDeadlineNs, bool *ioOwnedDeadline) {
    if (UNLIKELY(helix_isInEmergencyOom())) {
        return;
    }
    uint32_t commNow = HelixHeap_CommittedRegions(heap);
    uint32_t maxEff = HelixHeap_EffectiveMaxRegions(heap);
    uint32_t growableR = maxEff > commNow ? (maxEff - commNow) : 0U;
    if (growableR != 0U) {
        return;
    }
    uint32_t freeNow =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    if (HelixPolicy_ClassifyPressureZone(freeNow, reserveR, reserveR, 0U) !=
        HELIX_PRESSURE_REDLINE) {
        return;
    }
    MutatorThread *paceCaller = currentMutatorThread;
    if (!helix_isStallTimeoutExempt(paceCaller, forceStallExempt)) {
        uint64_t reqDeadline =
            paceCaller->allocDeadlineContext & HELIX_ALLOC_CTX_DEADLINE_MASK;
        if (UNLIKELY(reqDeadline != 0ULL &&
                     helix_hasDeadlineExpired(reqDeadline, NULL))) {
            // Shed already-expired RPC/request allocations immediately upon
            // entering Redline backpressure so scarce headroom serves live
            // in-budget requests.
            helix_abortOnStallTimeout(heap, 1U);
        }
    }
    uint64_t deadlineNs = helix_ensureSlowAllocDeadline(
        heap, paceCaller, forceStallExempt, ioDeadlineArmed, ioDeadlineNs,
        ioOwnedDeadline);
    if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, NULL))) {
        return;
    }
    uint32_t consMarkPm = 250U;
    if (atomic_load_explicit(&heap->memCtrl.consMarkRingIdx,
                             memory_order_relaxed) > 0U) {
        consMarkPm = HelixPolicy_RollingMax4U32(
            atomic_load_explicit(&heap->memCtrl.consMarkRingPm[0],
                                 memory_order_relaxed),
            atomic_load_explicit(&heap->memCtrl.consMarkRingPm[1],
                                 memory_order_relaxed),
            atomic_load_explicit(&heap->memCtrl.consMarkRingPm[2],
                                 memory_order_relaxed),
            atomic_load_explicit(&heap->memCtrl.consMarkRingPm[3],
                                 memory_order_relaxed));
    }
    uint32_t targetSlices = HelixPolicy_ComputeRedlinePaceSlices(
        allocBytes, freeNow, reserveR, consMarkPm);
    // Bypass the 50% leaky-bucket cap strictly in Redline so bursts pace
    // mutator slow-path refills proportionally with reclaim.
    uint32_t done = HelixAssist_PaceRedlineSlowPath(heap, targetSlices);
    if (done > 0U) {
        return;
    }
    // Single-core / fractional-vCPU (0.25c..1.0c) or inter-gate deep Redline
    // fallback: when Law 5 prohibits concurrent copy-assist on a saturated
    // <= 1c CPU (or GC is between assist windows) and `freeNow` is in the lower
    // half of Redline (`<= 1.5 * reserveR`), yield cleanly in `Unmanaged` state
    // for up to 100 us on `bgDoneCond` (0 us TTSP overhead, wakes immediately
    // on GC progress).
    // PITFALL: Do NOT extend this passive sleep into outer Redline
    // `(1.5 * reserveR, 2 * reserveR]`; when GC is briefly between assist
    // windows, outer-Redline TLAB refills already perform productive work via
    // `HelixAssist_PaceRedlineSlowPath` whenever windows open, whereas an
    // unconditional inter-cycle sleep spikes median allocation latency >100x
    // and cuts tight-heap throughput by >30%.
    uint32_t deepThresh = reserveR + (reserveR >> 1);
    if (freeNow <= deepThresh &&
        !UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                       memory_order_acquire) ||
                  atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                       memory_order_acquire)) &&
        (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
         atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
         atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire))) {
        uint64_t remWaitNs = UINT64_MAX;
        if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, &remWaitNs)) ||
            remWaitNs == 0ULL) {
            return;
        }
        uint64_t waitNs = remWaitNs < 100000ULL ? remWaitNs : 100000ULL;
        MutatorThread *self = currentMutatorThread;
        if (self != NULL &&
            atomic_load_explicit(&self->state, memory_order_relaxed) ==
                GC_MutatorThreadState_Managed) {
            bool paceUnmanaged = false;
            helix_stallEnterUnmanaged(self, &paceUnmanaged);
            helix_waitBgProgressSliceUnmanaged(heap, waitNs, 0U, freeNow + 1U);
            helix_stallLeaveUnmanaged(self, &paceUnmanaged);
        }
    }
}

static inline uint32_t helix_computeProgressBudget(const HelixHeap *heap) {
    uint32_t stripes = atomic_load_explicit(&heap->activeYoungPool.stripeCount,
                                            memory_order_acquire);
    uint32_t procs = (uint32_t)HelixHeap_LiveResolvedNprocs(heap);
    return HelixPolicy_ComputeProgressBudget(stripes, procs);
}

static inline HelixAllocEscalationAction
helix_chooseAllocEscalation(const HelixHeap *heap, uint32_t *ioStalls,
                            uint32_t *ioAttempt, uint64_t *ioLastReclaimEpoch,
                            uint32_t *ioProgressBudget, uint64_t entryOldTarget,
                            bool forcedOldThisAlloc, bool canUseRecycledGaps) {
    uint64_t curReclaimEpoch =
        atomic_load_explicit(&heap->reclaimProgressEpoch, memory_order_acquire);
    uint64_t prevEpoch =
        (ioLastReclaimEpoch != NULL) ? (*ioLastReclaimEpoch) : curReclaimEpoch;
    if (curReclaimEpoch > prevEpoch && ioProgressBudget != NULL &&
        *ioProgressBudget > 0U) {
        (*ioProgressBudget)--;
        *ioLastReclaimEpoch = curReclaimEpoch;
        if (ioStalls != NULL && *ioStalls > 0U) {
            (*ioStalls)--;
        }
        if (ioAttempt != NULL && *ioAttempt > 0U) {
            (*ioAttempt)--;
        }
    }
    bool gcActiveOrPending = helix_isGcActiveOrOldPending(heap);
    uint64_t curOldCnt =
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
    uint32_t eagerR = HelixHeap_YoungEagerLeafRegions(heap);
    uint32_t rawOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_acquire) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_acquire);
    uint32_t oldR = rawOldR > eagerR ? (rawOldR - eagerR) : 0U;
    uint32_t stripes = atomic_load_explicit(&heap->activeYoungPool.stripeCount,
                                            memory_order_acquire);
    HelixAllocEscalationInput in = {
        .entryOldTarget = entryOldTarget,
        .curOldGcCount = curOldCnt,
        .stalls = (ioStalls != NULL) ? (*ioStalls) : 0U,
        .activeStripes = stripes,
        .oldR = oldR,
        .gcActiveOrPending = gcActiveOrPending ? 1U : 0U,
        .forcedOldThisAlloc = forcedOldThisAlloc ? 1U : 0U,
        .hasUsableRecycledGaps =
            (canUseRecycledGaps && HelixHeap_HasUsableRecycledGapHeadroom(heap))
                ? 1U
                : 0U,
        .repeatedZeroReclaimOld =
            helix_hasRepeatedZeroReclaimOld(heap) ? 1U : 0U,
    };
    uint64_t gateEpoch = (ioProgressBudget != NULL && *ioProgressBudget == 0U)
                             ? curReclaimEpoch
                             : prevEpoch;
    return HelixPolicy_ChooseElasticAllocEscalation(&in, gateEpoch,
                                                    curReclaimEpoch);
}

static bool handleAllocationStallEx(HelixHeap *heap, uint32_t minRegionsNeeded,
                                    uint64_t entryFullGcCount,
                                    bool canUseRecycledGaps, bool forceOld,
                                    uint64_t deadlineNs) {
    const uint64_t stallStartNs = (uint64_t)Time_current_nanos();
    const uint64_t stallCpuStartNs = helixCurrentThreadCpuNanos();
    uint64_t youngWaitNs = 0ULL;
    uint64_t oldWaitNs = 0ULL;
    uint64_t assistNs = 0ULL;
    bool sawYoungWait = false;
    bool sawOldMarkWait = false;
    bool sawOldEvacWait = false;
    bool sawSyncOld = false;
    bool timedOut = false;
    MutatorThread *self = currentMutatorThread;
    bool stallUnmanaged = false;

    // Sustained or multi-mutator stalls trigger Chasing Mode (all CPU cores)
    // to burst GC workers across CPU cores while running concurrent Young/Old
    // cycles before ever resorting to Fallback STW Full GC. Defer Chasing Mode
    // on a single-mutator first-step handoff so short ephemeral Young cycles
    // avoid unnecessary thread wakeups and context-switch storms.
    uint64_t prevStalled = atomic_fetch_add_explicit(&heap->stalledMutators, 1,
                                                     memory_order_acq_rel);
    bool enteredChasing = false;
    uint32_t initFreeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t baseReserveR = HelixHeap_MinFreeReserveRegions(heap);
    // Only Old Group Evacuation (not Old Phase 1 Mark) consumes free regions;
    // avoid false chasing-mode wakeups when mutators are solely waiting on an
    // active Young To-Space reserve while Old Mark runs concurrently.
    bool pacedByYoungToSpaceOnly =
        (minRegionsNeeded <= 1U && initFreeR > baseReserveR &&
         atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) &&
         !atomic_load_explicit(&heap->oldGroupEvacActive,
                               memory_order_acquire));
    if (!pacedByYoungToSpaceOnly &&
        (prevStalled > 0U ||
         atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
         atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire))) {
        HelixHeap_EnterChasingMode(heap);
        enteredChasing = true;
    }

    // Ask whether an Old cycle already runs before reading `oldGcCount`, so a
    // pre-stall cycle that finishes with zero reclaimed regions cannot satisfy
    // the zero-progress `lastOldGcCountOnYoungSkip` shortcut and skip a fresh
    // post-stall Old collection.
    const uint64_t entryRunningOld =
        (atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
         atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire))
            ? 1ULL
            : 0ULL;
    const uint64_t minFreshOldGcCount =
        atomic_load_explicit(&heap->oldGcCount, memory_order_acquire) +
        entryRunningOld;
    bool triedFreshOldThisStall = false;
    // When caller forces a fresh concurrent Old GC before Full-STW escalation,
    // immediately publish `bgRequestOld = true` so `oldBgThread` starts (and
    // sibling mutators observe `bgRequestOld` via
    // `helix_isGcActiveOrOldPending`) even if a transient Young GC is currently
    // finishing.
    if (forceOld && (!canUseRecycledGaps ||
                     !HelixHeap_HasUsableRecycledGapHeadroom(heap))) {
        uint32_t forceEagerR = HelixHeap_YoungEagerLeafRegions(heap);
        uint32_t rawForceOldR =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_acquire) +
            atomic_load_explicit(&heap->humongousRegionCount,
                                 memory_order_acquire);
        uint32_t forceOldR =
            rawForceOldR > forceEagerR ? (rawForceOldR - forceEagerR) : 0U;
        if (forceOldR > 0U && !helix_hasRepeatedZeroReclaimOld(heap) &&
            !atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) &&
            HelixHeap_EnsureBgCoordinator(heap)) {
            HelixHeap_RequestAsyncGC(heap, false, true);
        }
    }
    uint32_t lastNoProgressYoungR = UINT32_MAX;
    uint32_t idleSteps = 0U;
    uint32_t youngWaitSteps = 0U;
    uint32_t oldWaitSteps = 0U;
    uint32_t assistSteps = 0U;
    // Wait out genuinely active in-flight Young/Old GC cycles (woken
    // immediately via bgDoneCond on completion, with independent bounded slice
    // budgets: up to 1500 Young slices and 1000 x 2ms = 2s Old slices so
    // multi-GB startup cycles copying 1-2 GB never time out prematurely into a
    // Full STW GC), while keeping non-active stall loops bounded at 96 steps.
    // Non-assisting stalled mutators stay continuously in `Unmanaged` across
    // wait slices so STW handshakes never chase preempted stalled threads.
    while (idleSteps < 96U && youngWaitSteps < 1500U && oldWaitSteps < 1000U &&
           !hasFreeRegionsForMutator(heap, minRegionsNeeded)) {
        if (canUseRecycledGaps &&
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire) !=
                entryFullGcCount &&
            HelixHeap_HasUsableRecycledGapHeadroom(heap)) {
            break;
        }
        if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, NULL))) {
            timedOut = true;
            break;
        }
        bool yActive =
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire);
        bool oActive =
            atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
            atomic_load_explicit(&heap->bgOldRunning, memory_order_acquire);
        uint32_t curFreeR =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
        baseReserveR = HelixHeap_MinFreeReserveRegions(heap);
        bool stillToSpacePaceOnly =
            (minRegionsNeeded <= 1U && curFreeR > baseReserveR && yActive &&
             !atomic_load_explicit(&heap->oldGroupEvacActive,
                                   memory_order_acquire));
        if (!stillToSpacePaceOnly &&
            (idleSteps >= 1U || (youngWaitSteps + oldWaitSteps) >= 4U) &&
            !enteredChasing) {
            HelixHeap_EnterChasingMode(heap);
            enteredChasing = true;
        }

        if (yActive) {
            sawYoungWait = true;
            // PITFALL: A mutator already blocked in `handleAllocationStallEx`
            // cannot run app code; throttling it with the 50% CPU leaky bucket
            // forces a 50/50 sleep-vs-assist split on `bgDoneCond`, doubling
            // stall latency. Bypass only the leaky bucket here while keeping
            // STW/TTSP yield, Law 5 slot caps, and the 128-slice cap (so
            // `youngWaitSteps` can still advance chasing mode on empty queues).
            if (assistSteps < 128U &&
                HelixAssist_CanAcceptStalledMutatorAssist(heap)) {
                if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, NULL))) {
                    timedOut = true;
                    break;
                }
                helix_stallLeaveUnmanaged(self, &stallUnmanaged);
                uint64_t aT0 = (uint64_t)Time_current_nanos();
                bool helped = HelixAssist_TryHelpStalledGC(heap);
                uint64_t aT1 = (uint64_t)Time_current_nanos();
                if (helped) {
                    if (aT1 > aT0) {
                        assistNs += (aT1 - aT0);
                    }
                    assistSteps++;
                    continue;
                }
            }
            uint64_t yRemNs = UINT64_MAX;
            if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, &yRemNs))) {
                timedOut = true;
                break;
            }
            assistSteps = 0U;
            youngWaitSteps++;
            uint64_t ySliceNs = stillToSpacePaceOnly ? 1000000ULL : 2000000ULL;
            if (yRemNs < ySliceNs) {
                ySliceNs = yRemNs;
            }
            helix_stallEnterUnmanaged(self, &stallUnmanaged);
            uint64_t wT0 = (uint64_t)Time_current_nanos();
            helix_waitBgProgressSliceUnmanaged(heap, ySliceNs, minRegionsNeeded,
                                               0U);
            uint64_t wT1 = (uint64_t)Time_current_nanos();
            if (wT1 > wT0) {
                youngWaitNs += (wT1 - wT0);
            }
            continue;
        }

        if (oActive) {
            if (atomic_load_explicit(&heap->oldGroupEvacActive,
                                     memory_order_acquire)) {
                sawOldEvacWait = true;
            } else {
                sawOldMarkWait = true;
            }
            // Co-running & Preemptive Young + Old GC: while Old GC is outside
            // a STW transition (`!youngGcBlocked`) and enough unpinned Young
            // regions exist (`evacY >= 2`, or `evacY >= 1` when critically at
            // `baseReserveR`), run full-core Young GC; otherwise assist Old GC
            // in bounded microsecond slices or wait for Old GC to complete.
            uint32_t oEagerR = HelixHeap_YoungEagerLeafRegions(heap);
            uint32_t yNow = atomic_load_explicit(&heap->youngRegionCount,
                                                 memory_order_acquire) +
                            oEagerR;
            uint32_t yNonEvac = HelixHeap_LastNonEvacuableYoungRegions(heap);
            uint32_t evacY = yNow > yNonEvac ? (yNow - yNonEvac) : 0U;
            // For normal 1-region TLAB stalls, reclaiming even 1 Young region
            // under tight reserve headroom satisfies mutators immediately;
            // multi-region Medium/Humongous stalls wait for enough evacuable
            // Young regions (or 0 free) so Old GC can reclaim contiguous runs.
            uint32_t commNowO = HelixHeap_CommittedRegions(heap);
            uint32_t rawOldNowO =
                atomic_load_explicit(&heap->oldRegionCount,
                                     memory_order_acquire) +
                atomic_load_explicit(&heap->humongousRegionCount,
                                     memory_order_acquire);
            uint32_t oldNowO =
                rawOldNowO > oEagerR ? (rawOldNowO - oEagerR) : 0U;
            bool fixedCapOldGroup =
                atomic_load_explicit(&heap->oldGroupEvacActive,
                                     memory_order_acquire) &&
                (commNowO >= heap->maxRegions);
            uint32_t skipsNow = atomic_load_explicit(
                &heap->consecutiveYoungSkips, memory_order_acquire);
            HelixOldPreemptYoungInput pyIn = {
                .committed = commNowO,
                .oldR = oldNowO,
                .evacY = evacY,
                .freeR = curFreeR,
                .reserveR = baseReserveR,
                .minRegionsNeeded = minRegionsNeeded,
                .skipsNow = skipsNow,
                .fixedCapOldGroup = fixedCapOldGroup ? 1U : 0U,
                .pad = {0U, 0U, 0U},
            };
            bool canPreemptYoung =
                HelixPolicy_ShouldPreemptOldForYoungOnStall(&pyIn);
            if (evacY > 0U && canPreemptYoung && yNow != lastNoProgressYoungR &&
                HelixHeap_HasUnreservedYoungRoom(heap) &&
                !HelixCollector_IsSparseSurvivorPingPong(heap, commNowO, yNow,
                                                         curFreeR)) {
                if (!atomic_load_explicit(&heap->youngGcBlocked,
                                          memory_order_acquire)) {
                    helix_stallLeaveUnmanaged(self, &stallUnmanaged);
                    uint64_t yPreCnt = atomic_load_explicit(
                        &heap->youngGcCount, memory_order_acquire);
                    uint64_t yT0 = (uint64_t)Time_current_nanos();
                    bool ranY = HelixCollector_CollectYoungIfNoFull(
                        heap, true, entryFullGcCount);
                    uint64_t yT1 = (uint64_t)Time_current_nanos();
                    if (yT1 > yT0) {
                        youngWaitNs += (yT1 - yT0);
                    }
                    sawYoungWait = true;
                    if (ranY) {
                        if (hasFreeRegionsForMutator(heap, minRegionsNeeded)) {
                            break;
                        }
                        uint32_t freeAfter = atomic_load_explicit(
                            &heap->freeRegionCount, memory_order_acquire);
                        if (freeAfter > curFreeR) {
                            lastNoProgressYoungR = UINT32_MAX;
                        } else {
                            // Zero-reclaim Young GC (all survivors promoted or
                            // pinned): suppress back-to-back zero-yield STW
                            // spins until Young occupancy changes.
                            lastNoProgressYoungR = yNow;
                        }
                    } else if (!atomic_load_explicit(&heap->youngGcBlocked,
                                                     memory_order_acquire) &&
                               atomic_load_explicit(&heap->youngGcCount,
                                                    memory_order_acquire) >
                                   yPreCnt) {
                        lastNoProgressYoungR = yNow;
                    }
                } else if (atomic_load_explicit(&heap->oldPhase4Preemptible,
                                                memory_order_acquire)) {
                    atomic_store_explicit(&heap->bgRequestYoung, true,
                                          memory_order_release);
                    atomic_store_explicit(&heap->oldPhase4PreemptRequested,
                                          true, memory_order_release);
                }
            }
            // PITFALL: Same as the Young stall branch above — a mutator hard-
            // stalled behind an active Old GC cannot execute application code,
            // so bypass the 50% leaky bucket while keeping STW/TTSP yield, Law
            // 5 slot caps, and deadline expiration checks.
            if (assistSteps < 128U &&
                HelixAssist_CanAcceptStalledMutatorAssist(heap)) {
                if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, NULL))) {
                    timedOut = true;
                    break;
                }
                helix_stallLeaveUnmanaged(self, &stallUnmanaged);
                uint64_t aT0 = (uint64_t)Time_current_nanos();
                bool helped = HelixAssist_TryHelpStalledGC(heap);
                uint64_t aT1 = (uint64_t)Time_current_nanos();
                if (helped) {
                    if (aT1 > aT0) {
                        assistNs += (aT1 - aT0);
                    }
                    assistSteps++;
                    continue;
                }
            }
            uint64_t oRemNs = UINT64_MAX;
            if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, &oRemNs))) {
                timedOut = true;
                break;
            }
            assistSteps = 0U;
            oldWaitSteps++;
            if (oldWaitSteps >= 1000U) {
                break;
            }
            uint64_t oSliceNs = (oRemNs < 2000000ULL) ? oRemNs : 2000000ULL;
            helix_stallEnterUnmanaged(self, &stallUnmanaged);
            uint64_t wT0 = (uint64_t)Time_current_nanos();
            helix_waitBgProgressSliceUnmanaged(heap, oSliceNs, minRegionsNeeded,
                                               0U);
            uint64_t wT1 = (uint64_t)Time_current_nanos();
            if (wT1 > wT0) {
                oldWaitNs += (wT1 - wT0);
            }
            continue;
        }

        idleSteps++;
        // Outside Old GC, pinned Young regions can tenure in-place.
        lastNoProgressYoungR = UINT32_MAX;

        // Neither Young nor Old GC is currently active: when Old regions
        // dominate the heap (>= 50% of committed) and Young holds < 4
        // evacuable regions (e.g. direct Medium/Humongous Old-allocation
        // bursts), reclaim dead Old regions FIRST instead of ping-ponging
        // tiny 1-region Young GCs that return 1 region and defer Old GC.
        uint32_t idleYoungR =
            atomic_load_explicit(&heap->youngRegionCount, memory_order_acquire);
        uint32_t idleEagerR = HelixHeap_YoungEagerLeafRegions(heap);
        uint32_t idleNonEvacR = HelixHeap_LastNonEvacuableYoungRegions(heap);
        uint32_t idleEvacY =
            (idleYoungR > idleNonEvacR ? (idleYoungR - idleNonEvacR) : 0U) +
            idleEagerR;
        uint32_t rawIdleOldR =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_acquire) +
            atomic_load_explicit(&heap->humongousRegionCount,
                                 memory_order_acquire);
        uint32_t idleOldR =
            rawIdleOldR > idleEagerR ? (rawIdleOldR - idleEagerR) : 0U;
        uint32_t idleCommR = HelixHeap_CommittedRegions(heap);
        uint32_t idleFreeR =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
        uint32_t idleStripes = atomic_load_explicit(
            &heap->activeYoungPool.stripeCount, memory_order_relaxed);
        HelixStallOldPreferenceInput prefIn = {
            .committed = idleCommR,
            .maxRegions = heap->maxRegions,
            .oldR = idleOldR,
            .evacYoungR = idleEvacY,
            .freeR = idleFreeR,
            .baseReserveR = baseReserveR,
            .activeStripes = idleStripes,
            .minRegionsNeeded = minRegionsNeeded,
            .forceOld = forceOld ? 1U : 0U,
            .triedFreshOldThisStall = triedFreshOldThisStall ? 1U : 0U,
            .repeatedZeroReclaimOld =
                helix_hasRepeatedZeroReclaimOld(heap) ? 1U : 0U,
            .pad = 0U,
        };
        bool oldDominatesTinyYoung =
            HelixPolicy_ShouldPreferOldOnStall(&prefIn) ||
            HelixPolicy_ShouldSkipIdleYoungOnMultiRunStall(&prefIn) ||
            (!triedFreshOldThisStall &&
             HelixCollector_IsSparseSurvivorPingPong(
                 heap, idleCommR, idleYoungR + idleEagerR, idleFreeR));
        if (!oldDominatesTinyYoung && (idleYoungR + idleEagerR) > 0U &&
            (idleEvacY > 0U ||
             atomic_load_explicit(&heap->consecutiveYoungSkips,
                                  memory_order_acquire) == 0U)) {
            helix_stallLeaveUnmanaged(self, &stallUnmanaged);
            uint64_t yT0 = (uint64_t)Time_current_nanos();
            HelixCollector_CollectYoungIfNoFull(heap, true, entryFullGcCount);
            uint64_t yT1 = (uint64_t)Time_current_nanos();
            if (yT1 > yT0) {
                youngWaitNs += (yT1 - yT0);
            }
            sawYoungWait = true;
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
            uint32_t freeBeforeOld = atomic_load_explicit(
                &heap->freeRegionCount, memory_order_acquire);
            uint64_t curOldCnt =
                atomic_load_explicit(&heap->oldGcCount, memory_order_acquire);
            if ((freeBeforeOld == 0U && curOldCnt > minFreshOldGcCount &&
                 atomic_load_explicit(&heap->lastOldGcCountOnYoungSkip,
                                      memory_order_acquire) == curOldCnt) ||
                (freeBeforeOld <= baseReserveR &&
                 helix_hasRepeatedZeroReclaimOld(heap))) {
                break;
            }
            triedFreshOldThisStall = true;
            // Hand off Old GC asynchronously to `oldBgThread` whenever the
            // background coordinator is available so a stalled mutator enters
            // the `oActive` wait/preempt loop and resumes as soon as
            // Finish-Mark or Group 0 restores mutator headroom, rather than
            // being hijacked synchronously across all Old evacuation groups.
            if (!HelixHeap_HasUsableRecycledGapHeadroom(heap) &&
                !atomic_load_explicit(&heap->bgShutdown,
                                      memory_order_acquire) &&
                HelixHeap_EnsureBgCoordinator(heap)) {
                HelixHeap_RequestAsyncGC(heap, false, true);
                // Acquire-load `bgRequestOld` BEFORE `bgOldRunning` /
                // `oldGcActive` / `oldGcCount` to pair with the coordinator's
                // `bgOldRunning = true` -> `bgRequestOld = false` release
                // sequence.
                for (uint32_t kick = 0U;
                     kick < 256U &&
                     !hasFreeRegionsForMutator(heap, minRegionsNeeded) &&
                     atomic_load_explicit(&heap->bgRequestOld,
                                          memory_order_acquire) &&
                     !atomic_load_explicit(&heap->bgOldRunning,
                                           memory_order_acquire) &&
                     !atomic_load_explicit(&heap->oldGcActive,
                                           memory_order_acquire) &&
                     atomic_load_explicit(&heap->oldGcCount,
                                          memory_order_acquire) == curOldCnt;
                     kick++) {
                    uint64_t kRemNs = UINT64_MAX;
                    if (UNLIKELY(
                            helix_hasDeadlineExpired(deadlineNs, &kRemNs))) {
                        timedOut = true;
                        break;
                    }
                    uint64_t kSliceNs =
                        (kRemNs < 1000000ULL) ? kRemNs : 1000000ULL;
                    helix_stallEnterUnmanaged(self, &stallUnmanaged);
                    uint64_t wT0 = (uint64_t)Time_current_nanos();
                    helix_waitBgProgressSliceUnmanaged(heap, kSliceNs,
                                                       minRegionsNeeded, 0U);
                    uint64_t wT1 = (uint64_t)Time_current_nanos();
                    if (wT1 > wT0) {
                        oldWaitNs += (wT1 - wT0);
                    }
                    sawOldMarkWait = true;
                }
                if (UNLIKELY(timedOut)) {
                    break;
                }
                bool reqStillPending = atomic_load_explicit(
                    &heap->bgRequestOld, memory_order_acquire);
                bool oldNowRunning =
                    atomic_load_explicit(&heap->bgOldRunning,
                                         memory_order_acquire) ||
                    atomic_load_explicit(&heap->oldGcActive,
                                         memory_order_acquire);
                bool oldCompleted =
                    atomic_load_explicit(&heap->oldGcCount,
                                         memory_order_acquire) > curOldCnt;
                if (hasFreeRegionsForMutator(heap, minRegionsNeeded) ||
                    reqStillPending || oldNowRunning || oldCompleted) {
                    continue;
                }
            }
            if (UNLIKELY(helix_hasDeadlineExpired(deadlineNs, NULL))) {
                timedOut = true;
                break;
            }
            helix_stallLeaveUnmanaged(self, &stallUnmanaged);
            sawSyncOld = true;
            uint64_t oT0 = (uint64_t)Time_current_nanos();
            HelixCollector_CollectOldIfNoFull(heap, true, entryFullGcCount);
            uint64_t oT1 = (uint64_t)Time_current_nanos();
            if (oT1 > oT0) {
                oldWaitNs += (oT1 - oT0);
            }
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
        (enteredChasing ||
         atomic_load_explicit(&heap->chasingMode, memory_order_acquire))) {
        HelixHeap_LeaveChasingMode(heap);
    }

    const uint64_t stallEndNs = (uint64_t)Time_current_nanos();
    const uint64_t stallCpuEndNs = helixCurrentThreadCpuNanos();
    const uint64_t stallWallNs =
        (stallEndNs > stallStartNs) ? (stallEndNs - stallStartNs) : 0ULL;
    const uint64_t stallCpuNs = (stallCpuEndNs > stallCpuStartNs)
                                    ? (stallCpuEndNs - stallCpuStartNs)
                                    : 0ULL;

    atomic_fetch_add_explicit(&heap->allocStallCount, 1ULL,
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&heap->allocStallTotalNs, stallWallNs,
                              memory_order_relaxed);
    uint64_t prevMax =
        atomic_load_explicit(&heap->allocStallMaxNs, memory_order_relaxed);
    while (stallWallNs > prevMax &&
           !atomic_compare_exchange_weak_explicit(
               &heap->allocStallMaxNs, &prevMax, stallWallNs,
               memory_order_relaxed, memory_order_relaxed)) {
    }
    if (stallCpuNs > 0ULL) {
        atomic_fetch_add_explicit(&heap->allocStallTotalCpuNs, stallCpuNs,
                                  memory_order_relaxed);
    }
    if (youngWaitNs > 0ULL) {
        atomic_fetch_add_explicit(&heap->allocStallYoungWaitNs, youngWaitNs,
                                  memory_order_relaxed);
    }
    if (oldWaitNs > 0ULL) {
        atomic_fetch_add_explicit(&heap->allocStallOldWaitNs, oldWaitNs,
                                  memory_order_relaxed);
    }
    if (assistNs > 0ULL) {
        atomic_fetch_add_explicit(&heap->allocStallAssistNs, assistNs,
                                  memory_order_relaxed);
    }

    const char *cause = "alloc_stall";
    if (UNLIKELY(timedOut &&
                 !hasFreeRegionsForMutator(heap, minRegionsNeeded))) {
        cause = "stall_timeout";
        if (self != NULL && self->activeSlowAllocDeadlineNs != 0ULL) {
            self->activeSlowAllocDeadlineNs |= HELIX_SLOW_DEADLINE_RECORDED_BIT;
        }
    } else if (sawSyncOld) {
        cause = "sync_old";
    } else if (sawOldEvacWait && oldWaitNs >= youngWaitNs) {
        cause = "old_evac";
    } else if (sawOldMarkWait && oldWaitNs >= youngWaitNs) {
        cause = "old_mark";
    } else if (sawYoungWait) {
        cause = "young_gc";
    }

    HelixTrace_RecordAllocStall(cause, stallStartNs, stallWallNs, stallCpuNs,
                                assistNs, minRegionsNeeded);

    uint64_t slowStallThreshNs = HelixSynchronizer_DiagSlowStallNs();
    bool wantDiagStall =
        UNLIKELY(slowStallThreshNs > 0ULL && stallWallNs >= slowStallThreshNs);
    // Stay (or enter) Unmanaged before optional CSV / stderr stdio locks so
    // slow disk or pipe flushes never delay a concurrent STW safepoint
    // handshake.
    helix_stallEnterUnmanaged(self, &stallUnmanaged);
    HelixSynchronizer_RecordAllocStall(cause, stallStartNs, stallCpuNs,
                                       assistNs, stallWallNs);
    if (UNLIKELY(wantDiagStall)) {
        uint32_t freeExit =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        uint32_t commExit = HelixHeap_CommittedRegions(heap);
        fprintf(stderr,
                "[HELIX_DIAG_STALL] cause=%s wall=%.3fms cpu=%.3fms "
                "youngWait=%.3fms oldWait=%.3fms assist=%.3fms minReg=%u "
                "free=%u/%u\n",
                cause, (double)stallWallNs / 1e6, (double)stallCpuNs / 1e6,
                (double)youngWaitNs / 1e6, (double)oldWaitNs / 1e6,
                (double)assistNs / 1e6, (unsigned)minRegionsNeeded,
                (unsigned)freeExit, (unsigned)commExit);
    }
    helix_stallLeaveUnmanaged(self, &stallUnmanaged);
    return timedOut;
}

static inline bool handleAllocationStall(HelixHeap *heap,
                                         uint32_t minRegionsNeeded,
                                         uint64_t entryFullGcCount,
                                         bool canUseRecycledGaps,
                                         uint64_t deadlineNs) {
    return handleAllocationStallEx(heap, minRegionsNeeded, entryFullGcCount,
                                   canUseRecycledGaps, false, deadlineNs);
}

// =============================================================================
// Emergency OOM Reserve & Recoverable OutOfMemoryError Throwing
// =============================================================================
// Return a freshly allocated, completely untouched region (zero objects and
// zero metadata writes since HelixHeap_AllocRegion) directly to the free
// bitmap under regionLock. Avoids HelixHeap_FreeRegion's non-atomic metadata
// memsets, which would data-race with concurrent workerOldMergeCards outside
// STW and spuriously mark heap->hasRecycledRegions.
static void returnUntouchedFreshRegion(HelixHeap *heap, HelixRegion *r,
                                       HelixRegionState oldState) {
    mutex_lock(&heap->regionLock);
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
    uintptr_t curDirty =
        atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
    r->decayState =
        (curDirty > base) ? HELIX_REGION_DECAY_DIRTY : HELIX_REGION_DECAY_CLEAN;
    atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL, memory_order_relaxed);
    HelixRegion_ResetLifecycleFlags(r, HELIX_REGION_FLAG_NONE,
                                    memory_order_relaxed);
    atomic_store_explicit(&r->state, HELIX_REGION_FREE, memory_order_release);
    helixUpdateRegionBitmaps(heap, r->id, HELIX_REGION_FREE,
                             HELIX_REGION_FLAG_NONE);
    HelixHeap_AccountRegionStateChange(heap, oldState, HELIX_REGION_FREE);
    helixFreeBitmapAddLocked(heap, r->id);
    atomic_fetch_add_explicit(&heap->freeRegionCount, 1, memory_order_release);
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_RefillEmergencyReserve(HelixHeap *heap) {
    if (atomic_load_explicit(&heap->emergencyRegionId, memory_order_acquire) !=
        UINT32_MAX) {
        return;
    }
    atomic_fetch_add_explicit(&heap->reservedRefillInFlight, 1U,
                              memory_order_acq_rel);
    HelixRegion *r =
        HelixHeap_AllocRegion(heap, HELIX_REGION_RESERVED, 0, false);
    if (r == NULL) {
        atomic_fetch_sub_explicit(&heap->reservedRefillInFlight, 1U,
                                  memory_order_release);
        return;
    }
    uint32_t expected = UINT32_MAX;
    if (!atomic_compare_exchange_strong_explicit(
            &heap->emergencyRegionId, &expected, r->id, memory_order_acq_rel,
            memory_order_relaxed)) {
        // Another concurrent GC cycle already installed a fresh emergency
        // reserve; return our untouched RESERVED region directly under
        // regionLock so zero regions leak and no non-atomic metadata memsets
        // race with concurrent Old GC phases.
        returnUntouchedFreshRegion(heap, r, HELIX_REGION_RESERVED);
        atomic_fetch_sub_explicit(&heap->reservedRefillInFlight, 1U,
                                  memory_order_release);
        return;
    }
    atomic_store_explicit(&heap->emergencyClaimed, false, memory_order_release);
    atomic_fetch_sub_explicit(&heap->reservedRefillInFlight, 1U,
                              memory_order_release);
}

static bool HelixHeap_BeginEmergencyAllocation(HelixHeap *heap,
                                               HelixOomReason reason) {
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
    if (HelixHeap_HasOldMetadata(heap) &&
        heap->oldPhase4YoungLimitOff != NULL) {
        atomic_store_explicit(&heap->oldPhase4YoungLimitOff[rId], 0U,
                              memory_order_release);
    }
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, 0, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    HelixRegion_ResetLifecycleFlags(r, HELIX_REGION_FLAG_NONE,
                                    memory_order_relaxed);
    atomic_store_explicit(&r->bitmapState, HELIX_BM_ANCHORS_ONLY,
                          memory_order_relaxed);
    // Publish bitmap BEFORE state transition (Inactive -> Active) so Fast Gear
    // scanners never leap over a freshly activated region.
    helixUpdateRegionBitmaps(heap, rId, HELIX_REGION_YOUNG,
                             HELIX_REGION_FLAG_NONE);
    atomic_store_explicit(&r->state, HELIX_REGION_YOUNG, memory_order_release);
    atomic_fetch_add_explicit(&heap->youngRegionCount, 1, memory_order_relaxed);
    helixZeroClaimedRange(
        base, end, atomic_load_explicit(&r->dirtyLimit, memory_order_acquire));
    HelixBitmap_SetExclusiveRelaxed(&heap->allocBitmap,
                                    HelixHeap_GranuleIndex(heap, base));

    HelixMutatorThread_FlushTlabMetrics(self);
    HelixMutatorThread_RetireRawPtrLab(self);
    HelixMutatorThread_RetireLeafTlab(self);
    __atomic_store_n(&self->tlab.cursor, base, __ATOMIC_RELAXED);
    __atomic_store_n(&self->tlab.spanStart, base, __ATOMIC_RELAXED);
    self->tlab.limit = end;
    self->tlab.regionId = rId;
    self->tlabSampleEnd = 0U;
    uint64_t kindTag = (reason == HELIX_OOM_STALL_TIMEOUT)
                           ? (uint64_t)HELIX_EMERGENCY_OOM_STALL_TIMEOUT
                           : (uint64_t)HELIX_EMERGENCY_OOM_HEAP_SPACE;
    helixEmergencyOomState = (kindTag << 32) | (uint64_t)rId;
    return true;
}

__attribute__((noreturn)) void
HelixHeap_ThrowOutOfMemoryReason(HelixHeap *heap, HelixOomReason reason) {
    HelixLockdep_AssertNoLocksHeld("HelixHeap_ThrowOutOfMemory");
    helix_abortIfReentrantEmergencyOom(heap);
    MutatorThread *preSelf = currentMutatorThread;
    const bool isStallTimeout = (reason == HELIX_OOM_STALL_TIMEOUT);
    if (preSelf != NULL) {
        preSelf->activeSlowAllocDeadlineNs = 0ULL;
        if (isStallTimeout) {
            // One-shot auto-disarm of request-scoped deadline so catch/finally
            // unwinding and cleanup never trigger a secondary timeout OOM.
            preSelf->allocDeadlineContext &= HELIX_ALLOC_CTX_EXEMPT_BIT;
        } else {
            uint64_t reqDeadline =
                preSelf->allocDeadlineContext & HELIX_ALLOC_CTX_DEADLINE_MASK;
            if (reqDeadline != 0ULL &&
                helix_hasDeadlineExpired(reqDeadline, NULL)) {
                preSelf->allocDeadlineContext &= HELIX_ALLOC_CTX_EXEMPT_BIT;
            }
        }
    }
    if (!isStallTimeout) {
        HelixFootprint_MaybePrintOnOom();
    }
    // Managed code runs below this frame from here on.
    if (preSelf != NULL)
        HelixManagedEntry_KeepFrames(preSelf);
    HelixHeapDump_MaybeDumpOnOomEx(heap, isStallTimeout);
    if (!HelixHeap_BeginEmergencyAllocation(heap, reason)) {
        HelixManagedEntry_Abandon(preSelf);
        if (isStallTimeout) {
            scalanative_throwAllocStallTimeoutErrorFallback();
        }
        scalanative_throwOutOfMemoryErrorFallback();
    }
    uint32_t rId = currentMutatorThread->tlab.regionId;
    void *error = isStallTimeout ? scalanative_createAllocStallTimeoutError()
                                 : scalanative_createOutOfMemoryError();
    helixEmergencyOomState = 0ULL;
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && self->tlab.regionId == rId && rId != UINT32_MAX) {
        // Creating the error can run a collection, after which this region is
        // an ordinary young region that other threads allocate from too.
        uintptr_t trueLim = self->tlabSampleEnd > self->tlab.limit
                                ? self->tlabSampleEnd
                                : self->tlab.limit;
        helixReturnSliceTail(heap, rId, self->tlab.cursor, trueLim);
        HelixMutatorThread_FlushTlabMetrics(self);
        self->tlab.regionId = UINT32_MAX;
    }
    if (self != NULL) {
        HelixMutatorThread_RetireRawPtrLab(self);
        HelixMutatorThread_RetireLeafTlab(self);
    }
    // The throw unwinds past the runtime entries on this stack without
    // running their scope exits, so drop their frame record here.
    HelixManagedEntry_Abandon(self);
    scalanative_throw(error);
}

__attribute__((noreturn)) void HelixHeap_ThrowOutOfMemory(HelixHeap *heap) {
    HelixHeap_ThrowOutOfMemoryReason(heap, HELIX_OOM_HEAP_SPACE);
}

static void *tryDirectAllocFromYoungRegionEx(HelixHeap *heap, uint32_t regionId,
                                             size_t alignedSize,
                                             size_t skipZeroPrefixBytes,
                                             uint32_t *outRetries,
                                             bool requireLeaf) {
    if (!helixIsRegionEligibleForPoolEx(heap, regionId, HELIX_REGION_YOUNG, 0U,
                                        requireLeaf)) {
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
        uintptr_t prevCur = cur;
        if (atomic_compare_exchange_weak_explicit(&r->top, &cur, cur + take,
                                                  memory_order_acq_rel,
                                                  memory_order_relaxed)) {
            if (outRetries != NULL)
                *outRetries = retries;
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            size_t skip =
                skipZeroPrefixBytes < take ? skipZeroPrefixBytes : take;
            if (skip < take) {
                helixZeroClaimedRange(cur + skip, cur + take, dirty);
            }
            return (void *)cur;
        }
        if (cur != prevCur) {
            retries++;
        }
    }
}

static inline void *tryDirectAllocFromYoungRegion(HelixHeap *heap,
                                                  uint32_t regionId,
                                                  size_t alignedSize,
                                                  uint32_t *outRetries,
                                                  bool requireLeaf) {
    return tryDirectAllocFromYoungRegionEx(heap, regionId, alignedSize, 0U,
                                           outRetries, requireLeaf);
}

static void *tryDirectAllocFromActiveYoungPoolEx(
    HelixHeap *heap, HelixActiveRegionPool *pool, size_t alignedSize,
    size_t skipZeroPrefixBytes, uintptr_t threadSalt, bool requireLeaf) {
    uint32_t stripes =
        atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
    if (UNLIKELY(stripes == 0U))
        stripes = 1U;
    if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
        stripes = HELIX_ACTIVE_REGION_STRIPES;
    MutatorThread *self = (stripes > 1U) ? currentMutatorThread : NULL;
    uint32_t start =
        (stripes > 1U)
            ? helixPoolSelectStripeCount(heap, stripes, self, threadSalt)
            : 0U;
    uint32_t mask = stripes - 1U;
    for (uint32_t s = 0; s < stripes; s++) {
        uint32_t idx = (start + s) & mask;
        uint32_t sharedId =
            atomic_load_explicit(&pool->slots[idx], memory_order_acquire);
        uint32_t retries = 0U;
        void *mem = tryDirectAllocFromYoungRegionEx(heap, sharedId, alignedSize,
                                                    skipZeroPrefixBytes,
                                                    &retries, requireLeaf);
        if (UNLIKELY(retries >= 2U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
            helixPoolRehashOnCollision(heap, pool, currentMutatorThread,
                                       threadSalt);
        }
        if (mem != NULL)
            return mem;
    }
    return NULL;
}

static inline void *
tryDirectAllocFromActiveYoungPool(HelixHeap *heap, HelixActiveRegionPool *pool,
                                  size_t alignedSize, uintptr_t threadSalt,
                                  bool requireLeaf) {
    return tryDirectAllocFromActiveYoungPoolEx(heap, pool, alignedSize, 0U,
                                               threadSalt, requireLeaf);
}

static void *
allocDirectFromNewYoungRegionEx(HelixHeap *heap, HelixActiveRegionPool *pool,
                                size_t alignedSize, size_t skipZeroPrefixBytes,
                                uintptr_t threadSalt,
                                HelixReserveMode reserveMode, bool isLeaf) {
    size_t take = Helix_AlignUp(alignedSize, HELIX_ALLOC_BITMAP_WORD_BYTES);
    if (take > heap->regionSize)
        return NULL;
    for (int retry = 0; retry < 3; retry++) {
        uint32_t stripeIdx =
            helixPoolSelectStripe(heap, pool, currentMutatorThread, threadSalt);
        HelixRegion *r = helix_allocRegionForPoolModeEx(
            heap, pool, stripeIdx, HELIX_REGION_YOUNG, 0U, take, reserveMode,
            true, isLeaf);
        if (r == NULL)
            return NULL;
        uint32_t casRetries = 0U;
        void *mem = tryDirectAllocFromYoungRegionEx(
            heap, r->id, alignedSize, skipZeroPrefixBytes, &casRetries, isLeaf);
        if (UNLIKELY(casRetries >= 2U)) {
            HelixActivePool_NoteContention(heap, pool, casRetries);
            helixPoolRehashOnCollision(heap, pool, currentMutatorThread,
                                       threadSalt);
        }
        if (mem != NULL)
            return mem;
    }
    return NULL;
}

static inline void *
allocDirectFromNewYoungRegion(HelixHeap *heap, HelixActiveRegionPool *pool,
                              size_t alignedSize, uintptr_t threadSalt,
                              HelixReserveMode reserveMode, bool isLeaf) {
    return allocDirectFromNewYoungRegionEx(heap, pool, alignedSize, 0U,
                                           threadSalt, reserveMode, isLeaf);
}

static void *
tryRefillFromSharedYoungRegionEx(HelixHeap *heap, HelixActiveRegionPool *pool,
                                 HelixAllocBuffer *tlab, size_t alignedSize,
                                 size_t refillSize, uintptr_t threadSalt,
                                 bool requireLeaf) {
    if (tlab == NULL)
        return NULL;
    if (tryRefillFromActivePoolEx(heap, pool, tlab, HELIX_REGION_YOUNG, 0U,
                                  alignedSize, refillSize, true, threadSalt,
                                  requireLeaf) &&
        tlab->cursor + alignedSize <= tlab->limit) {
        uintptr_t ptr = tlab->cursor;
        __atomic_store_n(&tlab->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
        return (void *)ptr;
    }
    return NULL;
}

void HelixHeap_ClearRecycledGaps(HelixHeap *heap) {
    // Fast path for STW callers (`Init-Young`, `Init-Old-Mark`, `Full-GC`):
    // all mutators (the sole non-STW consumers of `recycledGaps`) are paused,
    // so when all three atomic gap indicators are already zero, skip acquiring
    // `regionLock` and avoid blocking STW behind concurrent background decay
    // or deferred-reclaim holders.
    if (LIKELY(atomic_load_explicit(&heap->recycledGapHint,
                                    memory_order_acquire) == 0U &&
               atomic_load_explicit(&heap->recycledGapBytes,
                                    memory_order_acquire) == 0U &&
               atomic_load_explicit(&heap->recycledGapMisses,
                                    memory_order_acquire) == 0U)) {
        return;
    }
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
        struct HelixRecycledGap *grown =
            (struct HelixRecycledGap *)HelixFootprint_Realloc(
                HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->recycledGaps,
                (size_t)heap->recycledGapCapacity * sizeof(*grown),
                (size_t)newCap * sizeof(*grown));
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

static inline bool helix_shouldUseYoungLeafPool(const HelixHeap *heap) {
    if (LIKELY(!atomic_load_explicit(&heap->youngLeafSegregationActive,
                                     memory_order_relaxed))) {
        return false;
    }
    uint32_t comm = HelixHeap_CommittedRegions(heap);
    uint32_t freeR =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t resR = HelixHeap_MinFreeReserveForCommitted(heap, comm);
    uint32_t stripes = atomic_load_explicit(&heap->activeYoungPool.stripeCount,
                                            memory_order_relaxed);
    return HelixPolicy_ShouldUseYoungLeafPool(true, freeR, resR, stripes);
}

static void *allocRawMemoryExBody(HelixHeap *heap, size_t alignedSize,
                                  bool isLeaf, bool allowMediumSuper,
                                  bool forceStallExempt, bool *ioOwnedDeadline,
                                  bool *outUsedTlab) {
    if (UNLIKELY(alignedSize > heap->regionSize / 2)) {
        *outUsedTlab = false;
        if (UNLIKELY(alignedSize > heap->heapMaxBytes)) {
            if (!HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
                HelixCollector_CollectFullSTW(heap, true, true);
            }
            HelixHeap_ThrowOutOfMemory(heap);
        }
        const bool trySuper =
            allowMediumSuper &&
            HelixHeap_IsMediumSuperEligibleSize(heap, alignedSize);
        uint32_t span = (uint32_t)((alignedSize + heap->regionSize - 1) >>
                                   heap->regionShift);
        if (UNLIKELY(span > heap->maxRegions)) {
            if (!HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
                HelixCollector_CollectFullSTW(heap, true, true);
            }
            HelixHeap_ThrowOutOfMemory(heap);
        }
        if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
            if (trySuper) {
                void *epsMed = helix_allocMediumObjectMode(
                    heap, alignedSize, isLeaf, HELIX_RESERVE_GC);
                if (epsMed != NULL) {
                    return epsMed;
                }
            }
            HelixRegion *epsHead = helix_allocHumongousRegionsModeEx(
                heap, span, HELIX_RESERVE_GC, isLeaf);
            if (epsHead != NULL) {
                return (void *)HelixRegion_Base(heap->heapBase,
                                                heap->regionShift, epsHead->id);
            }
            HelixHeap_ThrowOutOfMemory(heap);
        }
        if (UNLIKELY(atomic_load_explicit(&heap->recycledGapBytes,
                                          memory_order_acquire) >=
                     heap->tlabMinRefillSize)) {
            // Humongous/medium allocations (> regionSize/2) cannot consume
            // small-TLAB recycled gaps; count toward unfit misses so proactive
            // GC resumes instead of suppressing triggers on pin-swept heaps.
            atomic_fetch_add_explicit(&heap->recycledGapMisses, 1U,
                                      memory_order_acq_rel);
        }
        // Fast path for `(regionSize/2, 2*regionSize]` medium objects: pack
        // bump-pointer style into an active 4x Logical Medium Super-Region
        // (~80-94% density vs ~50-63% Humongous). When concurrent Old GC is
        // actively running and free headroom is tightening, pay bounded
        // proportional mutator pacing/assist before allocating directly into
        // Old so multi-GB/s medium bursts never outrun concurrent Old Mark
        // into a Full-STW collapse.
        MutatorThread *humSelf = currentMutatorThread;
        uint64_t humDeadlineNs = 0ULL;
        bool humDeadlineArmed = false;
        if (trySuper) {
            uint32_t commNow = HelixHeap_CommittedRegions(heap);
            uint32_t freeNow = atomic_load_explicit(&heap->freeRegionCount,
                                                    memory_order_acquire);
            uint32_t minFreeNow = HelixHeap_EffectiveMutatorMinFree(heap);
            uint32_t paceBand = commNow >> 3;
            if (paceBand < 4U) {
                paceBand = 4U;
            }
            if (!helix_isInEmergencyOom() &&
                atomic_load_explicit(&heap->oldGcActive,
                                     memory_order_acquire)) {
                if (freeNow <= minFreeNow + paceBand) {
                    helix_ensureSlowAllocDeadline(
                        heap, humSelf, forceStallExempt, &humDeadlineArmed,
                        &humDeadlineNs, ioOwnedDeadline);
                    if (!helix_hasDeadlineExpired(humDeadlineNs, NULL) &&
                        HelixAssist_CanAcceptMutatorAssist(heap)) {
                        bool assisted = HelixAssist_TryHelpActiveGC(heap);
                        if (assisted &&
                            !helix_hasDeadlineExpired(humDeadlineNs, NULL) &&
                            atomic_load_explicit(&heap->oldGcActive,
                                                 memory_order_acquire) &&
                            HelixAssist_CanAcceptMutatorAssist(heap)) {
                            (void)HelixAssist_TryHelpActiveGC(heap);
                        }
                    }
                    uint32_t critBand = paceBand >> 1;
                    if (critBand < 4U) {
                        critBand = 4U;
                    }
                    bool paceUnmanaged = false;
                    for (uint32_t ps = 0U; ps < 4U; ps++) {
                        if (!atomic_load_explicit(&heap->oldGcActive,
                                                  memory_order_acquire)) {
                            break;
                        }
                        uint32_t curF = atomic_load_explicit(
                            &heap->freeRegionCount, memory_order_acquire);
                        if (curF > minFreeNow + critBand) {
                            break;
                        }
                        uint64_t psRemNs = UINT64_MAX;
                        if (UNLIKELY(helix_hasDeadlineExpired(humDeadlineNs,
                                                              &psRemNs)) ||
                            psRemNs == 0ULL) {
                            break;
                        }
                        if (HelixAssist_CanAcceptMutatorAssist(heap)) {
                            helix_stallLeaveUnmanaged(humSelf, &paceUnmanaged);
                            if (HelixAssist_TryHelpActiveGC(heap)) {
                                continue;
                            }
                        }
                        uint64_t psWaitNs =
                            psRemNs < 250000ULL ? psRemNs : 250000ULL;
                        helix_stallEnterUnmanaged(humSelf, &paceUnmanaged);
                        helix_waitBgProgressSliceUnmanaged(
                            heap, psWaitNs, 0U, minFreeNow + critBand);
                    }
                    helix_stallLeaveUnmanaged(humSelf, &paceUnmanaged);
                }
            } else if (!helix_isInEmergencyOom() &&
                       freeNow <= minFreeNow + (paceBand << 1) &&
                       commNow > 0U) {
                uint32_t eagerNow = HelixHeap_YoungEagerLeafRegions(heap);
                uint32_t rawOldNow =
                    atomic_load_explicit(&heap->oldRegionCount,
                                         memory_order_relaxed) +
                    atomic_load_explicit(&heap->humongousRegionCount,
                                         memory_order_relaxed);
                uint32_t oldNow =
                    rawOldNow > eagerNow ? (rawOldNow - eagerNow) : 0U;
                if (oldNow * 2U >= commNow &&
                    HelixHeap_EnsureBgCoordinator(heap)) {
                    HelixHeap_RequestAsyncGC(heap, false, true);
                }
            }
        }
        uint64_t humEntryFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        uint64_t humEntryOldTarget = helix_computeEntryOldTarget(heap);
        uint64_t humLastReclaimEpoch = atomic_load_explicit(
            &heap->reclaimProgressEpoch, memory_order_acquire);
        uint32_t humProgressBudget = helix_computeProgressBudget(heap);
        // Before any memory is claimed: a collection that starts in here has
        // no way to see a block that only this C frame knows about.
        HelixCollector_CheckTriggers(heap);
        helix_maybePaceRedlineRefillEx(heap, alignedSize, forceStallExempt,
                                       &humDeadlineArmed, &humDeadlineNs,
                                       ioOwnedDeadline);
        uint32_t humMaxActiveStalls =
            HelixPolicy_ComputeMaxActiveStalls(atomic_load_explicit(
                &heap->activeYoungPool.stripeCount, memory_order_acquire));
        if (humMaxActiveStalls < 10U) {
            humMaxActiveStalls = 10U;
        }
        uint32_t humMaxAttempts = humMaxActiveStalls + 6U;
        uint32_t activeGcStalls = 0U;
        uint32_t idleStalls = 0U;
        bool humForcedOld = false;
        int humFullsObserved = 0;
        bool humTimedOut = false;
        for (uint32_t attempt = 0U; attempt < humMaxAttempts; attempt++) {
            if (trySuper) {
                void *med = helix_allocMediumObjectMode(
                    heap, alignedSize, isLeaf, HELIX_RESERVE_NONE);
                if (med != NULL) {
                    return med;
                }
            } else {
                HelixRegion *head = helix_allocHumongousRegionsModeEx(
                    heap, span, HELIX_RESERVE_NONE, isLeaf);
                if (head != NULL) {
                    return (void *)HelixRegion_Base(
                        heap->heapBase, heap->regionShift, head->id);
                }
            }
            helix_abortIfReentrantEmergencyOom(heap);
            helix_ensureSlowAllocDeadline(heap, humSelf, forceStallExempt,
                                          &humDeadlineArmed, &humDeadlineNs,
                                          ioOwnedDeadline);
            if (UNLIKELY(helix_hasDeadlineExpired(humDeadlineNs, NULL))) {
                humTimedOut = true;
                break;
            }
            uint64_t curHumReclaimEpoch = atomic_load_explicit(
                &heap->reclaimProgressEpoch, memory_order_acquire);
            if (curHumReclaimEpoch > humLastReclaimEpoch &&
                humProgressBudget > 0U) {
                humProgressBudget--;
                humLastReclaimEpoch = curHumReclaimEpoch;
                if (activeGcStalls > 0U) {
                    activeGcStalls--;
                }
                if (attempt > 0U) {
                    attempt--;
                }
            }
            bool gcRunning = helix_isGcActiveOrOldPending(heap);
            uint32_t waitSpan = trySuper ? HELIX_MEDIUM_SUPER_SPAN : span;
            if (gcRunning && activeGcStalls < humMaxActiveStalls) {
                activeGcStalls++;
                if (handleAllocationStall(heap, waitSpan, humEntryFull, false,
                                          humDeadlineNs)) {
                    humTimedOut = true;
                    break;
                }
            } else if (!gcRunning && idleStalls < 2U) {
                // Always allow up to 2 fresh concurrent Old GC cycles when no
                // GC is currently running (reclaiming Yuasa SATB floating
                // garbage concurrently before ever escalating to Full-STW).
                idleStalls++;
                uint32_t humEagerR = HelixHeap_YoungEagerLeafRegions(heap);
                uint32_t rawHumOldR =
                    atomic_load_explicit(&heap->oldRegionCount,
                                         memory_order_acquire) +
                    atomic_load_explicit(&heap->humongousRegionCount,
                                         memory_order_acquire);
                uint32_t humOldR =
                    rawHumOldR > humEagerR ? (rawHumOldR - humEagerR) : 0U;
                bool wantForceOld = (idleStalls >= 2U) && !humForcedOld &&
                                    humOldR > 0U &&
                                    !helix_hasRepeatedZeroReclaimOld(heap);
                if (wantForceOld) {
                    humForcedOld = true;
                }
                if (handleAllocationStallEx(heap, waitSpan, humEntryFull, false,
                                            wantForceOld, humDeadlineNs)) {
                    humTimedOut = true;
                    break;
                }
            } else if (!humForcedOld &&
                       atomic_load_explicit(&heap->oldGcCount,
                                            memory_order_acquire) <
                           humEntryOldTarget &&
                       !helix_hasRepeatedZeroReclaimOld(heap) &&
                       ((atomic_load_explicit(&heap->oldRegionCount,
                                              memory_order_acquire) +
                         atomic_load_explicit(&heap->humongousRegionCount,
                                              memory_order_acquire)) >
                        HelixHeap_YoungEagerLeafRegions(heap))) {
                humForcedOld = true;
                idleStalls++;
                if (handleAllocationStallEx(heap, waitSpan, humEntryFull, false,
                                            true, humDeadlineNs)) {
                    humTimedOut = true;
                    break;
                }
            } else {
                if (trySuper) {
                    // Concurrent Young/Old GC stalls exhausted without
                    // producing a 4-region Super-Region run: fall back to a
                    // standard `span` = 1 or 2 Humongous allocation before
                    // escalating to a Full-STW collection.
                    HelixRegion *fbHead = helix_allocHumongousRegionsModeEx(
                        heap, span, HELIX_RESERVE_NONE, isLeaf);
                    if (fbHead != NULL) {
                        atomic_fetch_add_explicit(
                            &heap->mediumSuperFallbackHumongous, 1ULL,
                            memory_order_relaxed);
                        return (void *)HelixRegion_Base(
                            heap->heapBase, heap->regionShift, fbHead->id);
                    }
                }
                if (UNLIKELY(helix_hasDeadlineExpired(humDeadlineNs, NULL))) {
                    humTimedOut = true;
                    break;
                }
                uint64_t seenFull = atomic_load_explicit(&heap->fullGcCount,
                                                         memory_order_acquire);
                bool ranFull = HelixCollector_CollectFullSTWOnOOMForSpan(
                    heap, seenFull, span);
                uint64_t afterFull = atomic_load_explicit(&heap->fullGcCount,
                                                          memory_order_acquire);
                if (ranFull || afterFull != seenFull) {
                    humFullsObserved++;
                    if (humFullsObserved >= 2) {
                        break;
                    }
                } else {
                    HelixMutator_SafeYieldBackoff(true);
                }
            }
        }
        if (trySuper) {
            void *medLast = helix_allocMediumObjectMode(
                heap, alignedSize, isLeaf, HELIX_RESERVE_NONE);
            if (medLast != NULL) {
                return medLast;
            }
        }
        // Seamless fallback to standard Humongous (`span` = 1 or 2) if heap
        // fragmentation prevents finding a 4-region contiguous free run.
        HelixRegion *lastTry = helix_allocHumongousRegionsModeEx(
            heap, span, HELIX_RESERVE_NONE, isLeaf);
        if (UNLIKELY(humTimedOut)) {
            if (lastTry != NULL) {
                if (trySuper) {
                    atomic_fetch_add_explicit(
                        &heap->mediumSuperFallbackHumongous, 1ULL,
                        memory_order_relaxed);
                }
                return (void *)HelixRegion_Base(heap->heapBase,
                                                heap->regionShift, lastTry->id);
            }
            helix_abortOnStallTimeout(heap, span);
        }
        int humExtraFulls = 0;
        while (lastTry == NULL && humFullsObserved < 2 && humExtraFulls < 2) {
            if (UNLIKELY(helix_hasDeadlineExpired(humDeadlineNs, NULL))) {
                humTimedOut = true;
                break;
            }
            humExtraFulls++;
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            bool ranFull =
                HelixCollector_CollectFullSTWOnOOMForSpan(heap, seenFull, span);
            uint64_t afterFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (ranFull || afterFull != seenFull) {
                humFullsObserved++;
            } else {
                HelixMutator_SafeYieldBackoff(true);
            }
            lastTry = helix_allocHumongousRegionsModeEx(
                heap, span, HELIX_RESERVE_NONE, isLeaf);
        }
        for (int waitRound = 0;
             !humTimedOut && waitRound < 8 && lastTry == NULL; waitRound++) {
            if (canMutatorDipIntoEvacReserve(heap, humFullsObserved)) {
                lastTry = helix_allocHumongousRegionsModeEx(
                    heap, span, HELIX_RESERVE_MUTATOR_DIP, isLeaf);
                if (lastTry != NULL) {
                    break;
                }
            }
            if (waitRound >= 4 &&
                canMutatorDipIntoEvacReserve(heap, humFullsObserved)) {
                break;
            }
            if (UNLIKELY(helix_hasDeadlineExpired(humDeadlineNs, NULL))) {
                humTimedOut = true;
                break;
            }
            uint64_t curFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (handleAllocationStall(heap, span, curFull, false,
                                      humDeadlineNs)) {
                humTimedOut = true;
                lastTry = helix_allocHumongousRegionsModeEx(
                    heap, span, HELIX_RESERVE_NONE, isLeaf);
                break;
            }
            lastTry = helix_allocHumongousRegionsModeEx(
                heap, span, HELIX_RESERVE_NONE, isLeaf);
        }
        if (!humTimedOut && lastTry == NULL &&
            canMutatorDipIntoEvacReserve(heap, humFullsObserved)) {
            lastTry = helix_allocHumongousRegionsModeEx(
                heap, span, HELIX_RESERVE_MUTATOR_DIP, isLeaf);
        }
        if (lastTry != NULL) {
            if (trySuper) {
                atomic_fetch_add_explicit(&heap->mediumSuperFallbackHumongous,
                                          1ULL, memory_order_relaxed);
            }
            return (void *)HelixRegion_Base(heap->heapBase, heap->regionShift,
                                            lastTry->id);
        }
        if (UNLIKELY(humTimedOut)) {
            helix_abortOnStallTimeout(heap, span);
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }

    MutatorThread *self = currentMutatorThread;
    const bool leafEligible =
        (isLeaf && alignedSize >= HELIX_YOUNG_LEAF_MIN_BYTES &&
         !UNLIKELY(helix_isInEmergencyOom()));
    const bool leafBypassActive =
        leafEligible && (UNLIKELY(HelixAllocProfile_IsEnabled()) ||
                         UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                                       memory_order_relaxed)));
    // Drain any already-open non-CSet `leafTlab` slice even if free headroom
    // temporarily dipped near `reserveR` (zero new regions claimed, zero
    // abandoned tail); otherwise delegate to demand-activated + headroom-gated
    // `HelixPolicy_ShouldUseYoungLeafPool`.
    const bool canUseExistingLeafTlab =
        (leafEligible && self != NULL && !leafBypassActive &&
         self->leafTlab.limit > self->leafTlab.cursor &&
         alignedSize <=
             (size_t)(self->leafTlab.limit - self->leafTlab.cursor) &&
         (self->leafTlab.regionId == UINT32_MAX ||
          atomic_load_explicit(
              (_Atomic(uint8_t) *)&heap->csetTable[self->leafTlab.regionId],
              memory_order_relaxed) == HELIX_CSET_NONE));
    const bool useYoungLeaf =
        canUseExistingLeafTlab ||
        (leafEligible && helix_shouldUseYoungLeafPool(heap));
    const bool bypassLeafTlab = useYoungLeaf && leafBypassActive;
    HelixActiveRegionPool *youngPool =
        useYoungLeaf ? &heap->activeYoungLeafPool : &heap->activeYoungPool;
    HelixAllocBuffer *tlab =
        (self != NULL && !bypassLeafTlab)
            ? (useYoungLeaf ? &self->leafTlab : &self->tlab)
            : NULL;
    uintptr_t threadSalt =
        (self != NULL) ? (uintptr_t)self : (uintptr_t)&threadSalt;

    // Fast path: bump pointer inside current thread-local Young TLAB (or
    // Young `LEAF` TLAB for `>= HELIX_YOUNG_LEAF_MIN_BYTES` pointer-free
    // allocations, including recycled-gap slices whose regionId is UINT32_MAX).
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
        if (useYoungLeaf) {
            HelixMutatorThread_FlushLeafTlabMetrics(self);
        } else {
            HelixMutatorThread_FlushTlabMetrics(self);
        }
        tlab->regionId = UINT32_MAX;
    }

    // Wave K3: Zero-fast-path-cost ragged SATB soft-handshake poll on TLAB
    // refill / clamped slow path. Active Managed mutators drain their local
    // SATB buffer without global STW / mprotect traps.
    HelixBarrier_PollSatbHandshake(heap, self);

    if (UNLIKELY(!useYoungLeaf && self != NULL &&
                 self->tlabSampleEnd > tlab->limit)) {
        if (HelixAllocProfile_IsEnabled()) {
            void *sampledPtr = HelixAllocProfile_TryAdvanceClampedTlab(
                heap, self, alignedSize);
            if (sampledPtr != NULL) {
                if (UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                                  memory_order_relaxed))) {
                    HelixCollector_CheckTriggers(heap);
                }
                *outUsedTlab = true;
                return sampledPtr;
            }
        } else {
            uintptr_t cur = __atomic_load_n(&tlab->cursor, __ATOMIC_RELAXED);
            uintptr_t realEnd = self->tlabSampleEnd;
            bool regionOk =
                (tlab->regionId == UINT32_MAX) ||
                (atomic_load_explicit(
                     (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                     memory_order_relaxed) == HELIX_CSET_NONE);
            if (!regionOk || cur == 0U || realEnd <= cur) {
                self->tlabSampleEnd = 0U;
            } else if (alignedSize <= (size_t)(realEnd - cur)) {
                uintptr_t nextCur = cur + alignedSize;
                __atomic_store_n(&tlab->cursor, nextCur, __ATOMIC_RELAXED);
                if (UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                                  memory_order_relaxed))) {
                    tlab->limit = nextCur;
                    self->tlabSampleEnd = realEnd > nextCur ? realEnd : 0U;
                    HelixCollector_CheckTriggers(heap);
                } else {
                    tlab->limit = realEnd;
                    self->tlabSampleEnd = 0U;
                }
                *outUsedTlab = true;
                return (void *)cur;
            }
        }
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
    // (>= baseRefill / 4), or when `bypassLeafTlab` forces slow-path sampling/
    // nocache auditing on Young `LEAF` allocations, claim a 512B-aligned slice
    // directly from the matching Young region's `r->top` while keeping the
    // thread's small-object TLAB intact.
    if (UNLIKELY(bypassLeafTlab || alignedSize >= (baseRefill >> 1) ||
                 tlabRemaining >= (baseRefill >> 2))) {
        void *directMem = NULL;
        if (tlabValid) {
            directMem = tryDirectAllocFromYoungRegion(
                heap, tlab->regionId, alignedSize, NULL, useYoungLeaf);
        }
        if (directMem == NULL) {
            directMem = tryDirectAllocFromActiveYoungPool(
                heap, youngPool, alignedSize, threadSalt, useYoungLeaf);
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

        if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
            directMem = allocDirectFromNewYoungRegion(
                heap, youngPool, alignedSize, threadSalt, HELIX_RESERVE_GC,
                useYoungLeaf);
            if (directMem != NULL) {
                *outUsedTlab = false;
                return directMem;
            }
            HelixHeap_ThrowOutOfMemory(heap);
        }

        uint64_t medEntryOldTarget = helix_computeEntryOldTarget(heap);
        uint64_t medLastReclaimEpoch = atomic_load_explicit(
            &heap->reclaimProgressEpoch, memory_order_acquire);
        uint32_t medProgressBudget = helix_computeProgressBudget(heap);
        uint64_t medDeadlineNs = 0ULL;
        bool medDeadlineArmed = false;
        HelixCollector_CheckTriggers(heap);
        helix_maybePaceRedlineRefillEx(heap, alignedSize, forceStallExempt,
                                       &medDeadlineArmed, &medDeadlineNs,
                                       ioOwnedDeadline);
        uint32_t medStalls = 0U;
        bool medForcedOld = false;
        int medFullsObserved = 0;
        bool medTimedOut = false;
        uint32_t medMaxAttempts =
            HelixPolicy_ComputeMaxActiveStalls(atomic_load_explicit(
                &youngPool->stripeCount, memory_order_acquire)) +
            4U;
        for (uint32_t attempt = 0U; attempt < medMaxAttempts; attempt++) {
            directMem = tryDirectAllocFromActiveYoungPool(
                heap, youngPool, alignedSize, threadSalt, useYoungLeaf);
            if (directMem == NULL) {
                directMem = allocDirectFromNewYoungRegion(
                    heap, youngPool, alignedSize, threadSalt,
                    HELIX_RESERVE_NONE, useYoungLeaf);
            }
            if (directMem == NULL) {
                directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                     alignedSize, false);
            }
            if (directMem != NULL) {
                *outUsedTlab = false;
                return directMem;
            }
            helix_abortIfReentrantEmergencyOom(heap);
            helix_ensureSlowAllocDeadline(heap, self, forceStallExempt,
                                          &medDeadlineArmed, &medDeadlineNs,
                                          ioOwnedDeadline);
            if (UNLIKELY(helix_hasDeadlineExpired(medDeadlineNs, NULL))) {
                medTimedOut = true;
                break;
            }
            HelixAllocEscalationAction act = helix_chooseAllocEscalation(
                heap, &medStalls, &attempt, &medLastReclaimEpoch,
                &medProgressBudget, medEntryOldTarget, medForcedOld, true);
            if (act == HELIX_ESCALATE_STALL_NORMAL) {
                medStalls++;
                if (handleAllocationStall(heap, 1U, medEntryFull, true,
                                          medDeadlineNs)) {
                    medTimedOut = true;
                    break;
                }
            } else if (act == HELIX_ESCALATE_STALL_FORCE_OLD) {
                medForcedOld = true;
                medStalls++;
                if (handleAllocationStallEx(heap, 1U, medEntryFull, true, true,
                                            medDeadlineNs)) {
                    medTimedOut = true;
                    break;
                }
            } else {
                if (UNLIKELY(helix_hasDeadlineExpired(medDeadlineNs, NULL))) {
                    medTimedOut = true;
                    break;
                }
                uint64_t seenFull = atomic_load_explicit(&heap->fullGcCount,
                                                         memory_order_acquire);
                bool ranFull =
                    HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
                uint64_t afterFull = atomic_load_explicit(&heap->fullGcCount,
                                                          memory_order_acquire);
                if (ranFull || afterFull != seenFull) {
                    medFullsObserved++;
                    if (medFullsObserved >= 2) {
                        break;
                    }
                } else {
                    HelixMutator_SafeYieldBackoff(true);
                }
            }
        }
        directMem = allocDirectFromNewYoungRegion(
            heap, youngPool, alignedSize, threadSalt, HELIX_RESERVE_NONE,
            useYoungLeaf);
        if (directMem == NULL) {
            directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                 alignedSize, false);
        }
        if (UNLIKELY(medTimedOut)) {
            if (directMem != NULL) {
                *outUsedTlab = false;
                return directMem;
            }
            helix_abortOnStallTimeout(heap, 1U);
        }
        int medExtraFulls = 0;
        while (directMem == NULL && medFullsObserved < 2 && medExtraFulls < 2) {
            if (UNLIKELY(helix_hasDeadlineExpired(medDeadlineNs, NULL))) {
                medTimedOut = true;
                break;
            }
            medExtraFulls++;
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            bool ranFull = HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
            uint64_t afterFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (ranFull || afterFull != seenFull) {
                medFullsObserved++;
            } else {
                HelixMutator_SafeYieldBackoff(true);
            }
            directMem = allocDirectFromNewYoungRegion(
                heap, youngPool, alignedSize, threadSalt, HELIX_RESERVE_NONE,
                useYoungLeaf);
            if (directMem == NULL) {
                directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                     alignedSize, false);
            }
        }
        for (int waitRound = 0;
             !medTimedOut && waitRound < 4 && directMem == NULL &&
             !canMutatorDipIntoEvacReserve(heap, medFullsObserved);
             waitRound++) {
            if (UNLIKELY(helix_hasDeadlineExpired(medDeadlineNs, NULL))) {
                medTimedOut = true;
                break;
            }
            uint64_t curFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (handleAllocationStall(heap, 1U, curFull, true, medDeadlineNs)) {
                medTimedOut = true;
                directMem = allocDirectFromNewYoungRegion(
                    heap, youngPool, alignedSize, threadSalt,
                    HELIX_RESERVE_NONE, useYoungLeaf);
                if (directMem == NULL) {
                    directMem = tryAllocFromRecycledGaps(
                        heap, NULL, alignedSize, alignedSize, false);
                }
                break;
            }
            directMem = allocDirectFromNewYoungRegion(
                heap, youngPool, alignedSize, threadSalt, HELIX_RESERVE_NONE,
                useYoungLeaf);
            if (directMem == NULL) {
                directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                     alignedSize, false);
            }
        }
        if (!medTimedOut && directMem == NULL &&
            canMutatorDipIntoEvacReserve(heap, medFullsObserved)) {
            directMem = allocDirectFromNewYoungRegion(
                heap, youngPool, alignedSize, threadSalt,
                HELIX_RESERVE_MUTATOR_DIP, useYoungLeaf);
        }
        if (directMem == NULL) {
            directMem = tryAllocFromRecycledGaps(heap, NULL, alignedSize,
                                                 alignedSize, false);
        }
        if (directMem != NULL) {
            *outUsedTlab = false;
            return directMem;
        }
        if (UNLIKELY(medTimedOut)) {
            helix_abortOnStallTimeout(heap, 1U);
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }

    // Flush current TLAB span into allocatedBytes before refilling or switching
    // regions so `allocatedBytes + (cursor - spanStart)` stays byte-exact.
    if (self != NULL) {
        if (useYoungLeaf) {
            HelixMutatorThread_FlushLeafTlabMetrics(self);
        } else {
            HelixMutatorThread_FlushTlabMetrics(self);
        }
    }

    size_t tlabTarget = helixTlabTargetSize(heap, tlab, useYoungLeaf);
    size_t refillSize = alignedSize > tlabTarget ? alignedSize : tlabTarget;
    if (refillSize > heap->regionSize)
        refillSize = heap->regionSize;

    // Refill another TLAB slice from the mutator's current active Young region
    // BEFORE checking region-level GC triggers so synchronous Young GC does not
    // prematurely retire a mostly-empty 1MB Young region after its first slice.
    if (tlab != NULL && tlab->regionId != UINT32_MAX) {
        HelixRegion *r = &heap->regions[tlab->regionId];
        uint32_t casRetries = 0U;
        if (helixIsRegionEligibleForPoolEx(
                heap, tlab->regionId, HELIX_REGION_YOUNG, 0U, useYoungLeaf) &&
            refillBufferFromRegion(heap, tlab, r, alignedSize, refillSize, true,
                                   &casRetries)) {
            if (UNLIKELY(casRetries >= 2U)) {
                HelixActivePool_NoteContention(heap, youngPool, casRetries);
                helixPoolRehashOnCollision(heap, youngPool, self, threadSalt);
            }
            helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
            if (tlab->cursor + alignedSize <= tlab->limit) {
                uintptr_t ptr = tlab->cursor;
                __atomic_store_n(&tlab->cursor, ptr + alignedSize,
                                 __ATOMIC_RELAXED);
                *outUsedTlab = true;
                return (void *)ptr;
            }
        }
        if (useYoungLeaf) {
            HelixMutatorThread_FlushLeafTlabMetrics(self);
        } else {
            HelixMutatorThread_FlushTlabMetrics(self);
        }
        tlab->regionId = UINT32_MAX;
    }

    // Try claiming a slice from the striped active Young region pool so N
    // concurrent mutators pack densely into 1..4 Young regions instead of
    // grabbing and cycle-pinning N separate Young regions.
    void *sharedMem =
        tryRefillFromSharedYoungRegionEx(heap, youngPool, tlab, alignedSize,
                                         refillSize, threadSalt, useYoungLeaf);
    if (sharedMem != NULL) {
        helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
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
        helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
        *outUsedTlab = (tlab != NULL);
        return gapMem;
    }

    if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
        void *epsMem = allocFromBufferOrNewRegionEx(
            heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0,
            alignedSize, refillSize, HELIX_RESERVE_GC, true, true,
            useYoungLeaf);
        if (epsMem != NULL) {
            helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
            *outUsedTlab = (tlab != NULL);
            return epsMem;
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }

    uint64_t smallEntryOldTarget = helix_computeEntryOldTarget(heap);
    uint64_t smallLastReclaimEpoch =
        atomic_load_explicit(&heap->reclaimProgressEpoch, memory_order_acquire);
    uint32_t smallProgressBudget = helix_computeProgressBudget(heap);
    uint64_t smallDeadlineNs = 0ULL;
    bool smallDeadlineArmed = false;
    HelixCollector_CheckTriggers(heap);
    helix_maybePaceRedlineRefillEx(heap, baseRefill, forceStallExempt,
                                   &smallDeadlineArmed, &smallDeadlineNs,
                                   ioOwnedDeadline);

    uint32_t smallStalls = 0U;
    bool smallForcedOld = false;
    int smallFullsObserved = 0;
    bool smallTimedOut = false;
    uint32_t smallMaxAttempts =
        HelixPolicy_ComputeMaxActiveStalls(atomic_load_explicit(
            &youngPool->stripeCount, memory_order_acquire)) +
        4U;
    for (uint32_t attempt = 0U; attempt < smallMaxAttempts; attempt++) {
        sharedMem = tryRefillFromSharedYoungRegionEx(heap, youngPool, tlab,
                                                     alignedSize, refillSize,
                                                     threadSalt, useYoungLeaf);
        if (sharedMem != NULL) {
            helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
            *outUsedTlab = true;
            return sharedMem;
        }
        // Keep HELIX_RESERVE_NONE for mutator TLABs so
        // HELIX_MIN_FREE_RESERVE_REGIONS remain available for
        // evacuation/compaction when the heap fills up.
        void *mem = allocFromBufferOrNewRegionEx(
            heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0,
            alignedSize, refillSize, HELIX_RESERVE_NONE, true, true,
            useYoungLeaf);
        if (mem == NULL) {
            mem = tryAllocFromRecycledGaps(heap, tlab, alignedSize, refillSize,
                                           false);
        }
        if (mem != NULL) {
            helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
            *outUsedTlab = (tlab != NULL);
            return mem;
        }
        helix_abortIfReentrantEmergencyOom(heap);
        helix_ensureSlowAllocDeadline(heap, self, forceStallExempt,
                                      &smallDeadlineArmed, &smallDeadlineNs,
                                      ioOwnedDeadline);
        if (UNLIKELY(helix_hasDeadlineExpired(smallDeadlineNs, NULL))) {
            smallTimedOut = true;
            break;
        }

        HelixAllocEscalationAction act = helix_chooseAllocEscalation(
            heap, &smallStalls, &attempt, &smallLastReclaimEpoch,
            &smallProgressBudget, smallEntryOldTarget, smallForcedOld, true);
        if (act == HELIX_ESCALATE_STALL_NORMAL) {
            smallStalls++;
            if (handleAllocationStall(heap, 1U, smallEntryFull, true,
                                      smallDeadlineNs)) {
                smallTimedOut = true;
                break;
            }
        } else if (act == HELIX_ESCALATE_STALL_FORCE_OLD) {
            smallForcedOld = true;
            smallStalls++;
            if (handleAllocationStallEx(heap, 1U, smallEntryFull, true, true,
                                        smallDeadlineNs)) {
                smallTimedOut = true;
                break;
            }
        } else {
            if (UNLIKELY(helix_hasDeadlineExpired(smallDeadlineNs, NULL))) {
                smallTimedOut = true;
                break;
            }
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            bool ranFull = HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
            uint64_t afterFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (ranFull || afterFull != seenFull) {
                smallFullsObserved++;
                if (smallFullsObserved >= 2) {
                    break;
                }
            } else {
                HelixMutator_SafeYieldBackoff(true);
            }
        }
    }

    // Try once more respecting the evacuation reserve, then recycled pin-swept
    // gaps, then (STRICTLY after >= 2 actual Full STW GCs have failed to lift
    // freeRegionCount above the reserve and while no concurrent Young/Old
    // evacuation is relying on the reserve) allow dipping into the reserve so
    // mutators on tightly stack-pinned heaps can allocate, unwind their frames,
    // and release transient pins instead of false-OOMing. `emergencyRegionId`
    // stays separately reserved in HELIX_REGION_RESERVED for true OOM recovery.
    void *finalMem = allocFromBufferOrNewRegionEx(
        heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0, alignedSize,
        refillSize, HELIX_RESERVE_NONE, true, true, useYoungLeaf);
    if (finalMem == NULL) {
        finalMem = tryAllocFromRecycledGaps(heap, tlab, alignedSize, refillSize,
                                            false);
    }
    if (UNLIKELY(smallTimedOut)) {
        if (finalMem != NULL) {
            helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
            *outUsedTlab = (tlab != NULL);
            return finalMem;
        }
        helix_abortOnStallTimeout(heap, 1U);
    }
    int smallExtraFulls = 0;
    while (finalMem == NULL && smallFullsObserved < 2 && smallExtraFulls < 2) {
        if (UNLIKELY(helix_hasDeadlineExpired(smallDeadlineNs, NULL))) {
            smallTimedOut = true;
            break;
        }
        smallExtraFulls++;
        uint64_t seenFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        bool ranFull = HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
        uint64_t afterFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        if (ranFull || afterFull != seenFull) {
            smallFullsObserved++;
        } else {
            HelixMutator_SafeYieldBackoff(true);
        }
        finalMem = allocFromBufferOrNewRegionEx(
            heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0,
            alignedSize, refillSize, HELIX_RESERVE_NONE, true, true,
            useYoungLeaf);
        if (finalMem == NULL) {
            finalMem = tryAllocFromRecycledGaps(heap, tlab, alignedSize,
                                                refillSize, false);
        }
    }
    for (int waitRound = 0;
         !smallTimedOut && waitRound < 4 && finalMem == NULL &&
         !canMutatorDipIntoEvacReserve(heap, smallFullsObserved);
         waitRound++) {
        if (UNLIKELY(helix_hasDeadlineExpired(smallDeadlineNs, NULL))) {
            smallTimedOut = true;
            break;
        }
        uint64_t curFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        if (handleAllocationStall(heap, 1U, curFull, true, smallDeadlineNs)) {
            smallTimedOut = true;
            finalMem = allocFromBufferOrNewRegionEx(
                heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0,
                alignedSize, refillSize, HELIX_RESERVE_NONE, true, true,
                useYoungLeaf);
            if (finalMem == NULL) {
                finalMem = tryAllocFromRecycledGaps(heap, tlab, alignedSize,
                                                    refillSize, false);
            }
            break;
        }
        finalMem = allocFromBufferOrNewRegionEx(
            heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0,
            alignedSize, refillSize, HELIX_RESERVE_NONE, true, true,
            useYoungLeaf);
        if (finalMem == NULL) {
            finalMem = tryAllocFromRecycledGaps(heap, tlab, alignedSize,
                                                refillSize, false);
        }
    }
    if (!smallTimedOut && finalMem == NULL &&
        canMutatorDipIntoEvacReserve(heap, smallFullsObserved)) {
        finalMem = allocFromBufferOrNewRegionEx(
            heap, tlab, youngPool, threadSalt, HELIX_REGION_YOUNG, 0,
            alignedSize, refillSize, HELIX_RESERVE_MUTATOR_DIP, true, true,
            useYoungLeaf);
    }
    if (finalMem == NULL) {
        finalMem = tryAllocFromRecycledGaps(heap, tlab, alignedSize, refillSize,
                                            false);
    }
    if (finalMem != NULL) {
        helixTlabAdvanceSize(heap, tlab, tlabTarget, useYoungLeaf);
        *outUsedTlab = (tlab != NULL);
        return finalMem;
    }
    if (UNLIKELY(smallTimedOut)) {
        helix_abortOnStallTimeout(heap, 1U);
    }

    HelixHeap_ThrowOutOfMemory(heap);
}

static void *allocRawMemoryEx(HelixHeap *heap, size_t alignedSize, bool isLeaf,
                              bool allowMediumSuper, bool forceStallExempt,
                              bool *outUsedTlab) {
    bool ownedDeadline = false;
    void *res =
        allocRawMemoryExBody(heap, alignedSize, isLeaf, allowMediumSuper,
                             forceStallExempt, &ownedDeadline, outUsedTlab);
    if (UNLIKELY(ownedDeadline)) {
        helix_releaseSlowAllocDeadline(currentMutatorThread, true);
    }
    return res;
}

static inline void *allocRawMemory(HelixHeap *heap, size_t alignedSize,
                                   bool isLeaf, bool allowMediumSuper,
                                   bool *outUsedTlab) {
    return allocRawMemoryEx(heap, alignedSize, isLeaf, allowMediumSuper, false,
                            outUsedTlab);
}

static void *tryBumpInPinnedRegion(HelixHeap *heap, uint32_t rId,
                                   size_t alignedSize, uint32_t *outRetries) {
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
    uint32_t retries = 0U;
    while (cur <= end && alignedSize <= (size_t)(end - cur)) {
        uintptr_t prevCur = cur;
        if (atomic_compare_exchange_weak_explicit(
                &r->top, &cur, cur + alignedSize, memory_order_acq_rel,
                memory_order_relaxed)) {
            if (outRetries != NULL) {
                *outRetries = retries;
            }
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            helixZeroClaimedRange(cur, cur + alignedSize, dirty);
            return (void *)cur;
        }
        if (cur != prevCur) {
            retries++;
        }
    }
    if (outRetries != NULL) {
        *outRetries = retries;
    }
    return NULL;
}

static void *tryAllocFromOrInstallPinnedRegion(
    HelixHeap *heap, size_t alignedSize, HelixReserveMode reserveMode,
    MutatorThread *self, uintptr_t threadSalt, bool forceStripe0) {
    HelixActiveRegionPool *pool = &heap->activePinnedPool;
    for (int casTry = 0; casTry < 3; casTry++) {
        uint32_t stripes = forceStripe0
                               ? 1U
                               : atomic_load_explicit(&pool->stripeCount,
                                                      memory_order_acquire);
        if (UNLIKELY(stripes == 0U))
            stripes = 1U;
        if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
            stripes = HELIX_ACTIVE_REGION_STRIPES;
        uint32_t stripeIdx =
            forceStripe0
                ? 0U
                : helixPoolSelectStripeCount(heap, stripes, self, threadSalt);
        uint32_t curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        uint32_t retries = 0U;
        void *ptr = tryBumpInPinnedRegion(heap, curId, alignedSize, &retries);
        if (!forceStripe0 && UNLIKELY(retries > 0U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
            if (retries >= 2U) {
                helixPoolRehashOnCollision(heap, pool, self, threadSalt);
            }
        }
        if (ptr != NULL) {
            return ptr;
        }
        HelixRegion *r =
            helix_allocRegionMode(heap, HELIX_REGION_OLD, 0, reserveMode, true);
        if (r == NULL) {
            // Probe sibling active pinned stripes before stalling/OOMing so
            // free tail bytes in other stripes are never wasted on tight or
            // Epsilon heaps.
            if (!forceStripe0 && stripes > 1U) {
                uint32_t mask = stripes - 1U;
                for (uint32_t s = 1U; s < stripes; s++) {
                    uint32_t altIdx = (stripeIdx + s) & mask;
                    uint32_t altId = atomic_load_explicit(&pool->slots[altIdx],
                                                          memory_order_acquire);
                    void *altPtr =
                        tryBumpInPinnedRegion(heap, altId, alignedSize, NULL);
                    if (altPtr != NULL) {
                        helixPoolRehashOnCollision(heap, pool, self,
                                                   threadSalt);
                        return altPtr;
                    }
                }
            }
            return NULL;
        }
        // CAS-install if slot still holds `curId` (anti-orphan install). On
        // CAS loss, return our completely empty fresh region `r` directly to
        // the free pool and try bumping from the winner region.
        uint32_t expected = curId;
        if (!atomic_compare_exchange_strong_explicit(
                &pool->slots[stripeIdx], &expected, r->id, memory_order_acq_rel,
                memory_order_acquire)) {
            returnUntouchedFreshRegion(heap, r, HELIX_REGION_OLD);
            if (!forceStripe0) {
                HelixActivePool_NoteContention(heap, pool, 2U);
                helixPoolRehashOnCollision(heap, pool, self, threadSalt);
            }
            uint32_t lossRetries = 0U;
            ptr = tryBumpInPinnedRegion(heap, expected, alignedSize,
                                        &lossRetries);
            if (!forceStripe0 && UNLIKELY(lossRetries > 0U)) {
                HelixActivePool_NoteContention(heap, pool, lossRetries);
            }
            if (ptr != NULL) {
                return ptr;
            }
            continue;
        }
        // `r` is now published; if peers fill `r` before our bump completes,
        // `r` holds live pinned objects (not empty) and we retry cleanly.
        uint32_t winRetries = 0U;
        ptr = tryBumpInPinnedRegion(heap, r->id, alignedSize, &winRetries);
        if (!forceStripe0 && UNLIKELY(winRetries > 0U)) {
            HelixActivePool_NoteContention(heap, pool, winRetries);
        }
        if (ptr != NULL) {
            return ptr;
        }
    }
    return NULL;
}

static void *allocPinnedMemoryBody(HelixHeap *heap, size_t alignedSize,
                                   bool forceStripe0, bool *ioOwnedDeadline) {
    if (alignedSize > heap->regionSize / 2) {
        bool dummy = false;
        return allocRawMemoryEx(heap, alignedSize, false, false, forceStripe0,
                                &dummy);
    }
    HelixActiveRegionPool *pool = &heap->activePinnedPool;
    MutatorThread *self = currentMutatorThread;
    uintptr_t threadSalt =
        (self != NULL) ? (uintptr_t)self : (uintptr_t)&helixWorkerPoolProbe;
    uint32_t stripeIdx =
        forceStripe0 ? 0U : helixPoolSelectStripe(heap, pool, self, threadSalt);
    uint32_t activeId =
        atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
    uint32_t retries = 0U;
    void *ptr = tryBumpInPinnedRegion(heap, activeId, alignedSize, &retries);
    if (!forceStripe0 && UNLIKELY(retries > 0U)) {
        HelixActivePool_NoteContention(heap, pool, retries);
        if (retries >= 2U) {
            helixPoolRehashOnCollision(heap, pool, self, threadSalt);
        }
    }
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
    if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
        for (int attempt = 0; attempt < 8; attempt++) {
            ptr = tryAllocFromOrInstallPinnedRegion(heap, alignedSize,
                                                    HELIX_RESERVE_GC, self,
                                                    threadSalt, forceStripe0);
            if (ptr != NULL) {
                return ptr;
            }
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }
    uint64_t pinEntryFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    uint64_t pinEntryOldTarget = helix_computeEntryOldTarget(heap);
    uint64_t pinLastReclaimEpoch =
        atomic_load_explicit(&heap->reclaimProgressEpoch, memory_order_acquire);
    uint32_t pinProgressBudget = helix_computeProgressBudget(heap);
    uint64_t pinDeadlineNs = 0ULL;
    bool pinDeadlineArmed = false;
    HelixCollector_CheckTriggers(heap);
    helix_maybePaceRedlineRefillEx(heap, alignedSize, forceStripe0,
                                   &pinDeadlineArmed, &pinDeadlineNs,
                                   ioOwnedDeadline);
    uint32_t pinStalls = 0U;
    bool pinForcedOld = false;
    int pinFullsObserved = 0;
    bool pinTimedOut = false;
    uint32_t pinMaxAttempts =
        HelixPolicy_ComputeMaxActiveStalls(atomic_load_explicit(
            &heap->activeYoungPool.stripeCount, memory_order_acquire)) +
        4U;
    for (uint32_t attempt = 0U; attempt < pinMaxAttempts; attempt++) {
        ptr = tryAllocFromOrInstallPinnedRegion(heap, alignedSize,
                                                HELIX_RESERVE_NONE, self,
                                                threadSalt, forceStripe0);
        if (ptr != NULL) {
            return ptr;
        }
        helix_abortIfReentrantEmergencyOom(heap);
        helix_ensureSlowAllocDeadline(heap, self, forceStripe0,
                                      &pinDeadlineArmed, &pinDeadlineNs,
                                      ioOwnedDeadline);
        if (UNLIKELY(helix_hasDeadlineExpired(pinDeadlineNs, NULL))) {
            pinTimedOut = true;
            break;
        }

        HelixAllocEscalationAction act = helix_chooseAllocEscalation(
            heap, &pinStalls, &attempt, &pinLastReclaimEpoch,
            &pinProgressBudget, pinEntryOldTarget, pinForcedOld, false);
        if (act == HELIX_ESCALATE_STALL_NORMAL) {
            pinStalls++;
            if (handleAllocationStall(heap, 1U, pinEntryFull, false,
                                      pinDeadlineNs)) {
                pinTimedOut = true;
                break;
            }
        } else if (act == HELIX_ESCALATE_STALL_FORCE_OLD) {
            pinForcedOld = true;
            pinStalls++;
            if (handleAllocationStallEx(heap, 1U, pinEntryFull, false, true,
                                        pinDeadlineNs)) {
                pinTimedOut = true;
                break;
            }
        } else {
            if (UNLIKELY(helix_hasDeadlineExpired(pinDeadlineNs, NULL))) {
                pinTimedOut = true;
                break;
            }
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            bool ranFull = HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
            uint64_t afterFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (ranFull || afterFull != seenFull) {
                pinFullsObserved++;
                if (pinFullsObserved >= 2) {
                    break;
                }
            } else {
                HelixMutator_SafeYieldBackoff(true);
            }
        }
    }
    ptr = tryAllocFromOrInstallPinnedRegion(
        heap, alignedSize, HELIX_RESERVE_NONE, self, threadSalt, forceStripe0);
    if (ptr != NULL) {
        return ptr;
    }
    if (UNLIKELY(pinTimedOut)) {
        helix_abortOnStallTimeout(heap, 1U);
    }
    int pinExtraFulls = 0;
    while (ptr == NULL && pinFullsObserved < 2 && pinExtraFulls < 2) {
        if (UNLIKELY(helix_hasDeadlineExpired(pinDeadlineNs, NULL))) {
            pinTimedOut = true;
            break;
        }
        pinExtraFulls++;
        uint64_t seenFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        bool ranFull = HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
        uint64_t afterFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        if (ranFull || afterFull != seenFull) {
            pinFullsObserved++;
        } else {
            HelixMutator_SafeYieldBackoff(true);
        }
        ptr = tryAllocFromOrInstallPinnedRegion(heap, alignedSize,
                                                HELIX_RESERVE_NONE, self,
                                                threadSalt, forceStripe0);
        if (ptr != NULL) {
            return ptr;
        }
    }
    for (int waitRound = 0;
         !pinTimedOut && waitRound < 4 && ptr == NULL &&
         !canMutatorDipIntoEvacReserve(heap, pinFullsObserved);
         waitRound++) {
        if (UNLIKELY(helix_hasDeadlineExpired(pinDeadlineNs, NULL))) {
            pinTimedOut = true;
            break;
        }
        uint64_t curFull =
            atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
        if (handleAllocationStall(heap, 1U, curFull, false, pinDeadlineNs)) {
            pinTimedOut = true;
            ptr = tryAllocFromOrInstallPinnedRegion(heap, alignedSize,
                                                    HELIX_RESERVE_NONE, self,
                                                    threadSalt, forceStripe0);
            if (ptr != NULL) {
                return ptr;
            }
            break;
        }
        ptr = tryAllocFromOrInstallPinnedRegion(heap, alignedSize,
                                                HELIX_RESERVE_NONE, self,
                                                threadSalt, forceStripe0);
        if (ptr != NULL) {
            return ptr;
        }
    }
    if (!pinTimedOut && canMutatorDipIntoEvacReserve(heap, pinFullsObserved)) {
        ptr = tryAllocFromOrInstallPinnedRegion(heap, alignedSize,
                                                HELIX_RESERVE_MUTATOR_DIP, self,
                                                threadSalt, forceStripe0);
        if (ptr != NULL) {
            return ptr;
        }
    }
    if (UNLIKELY(pinTimedOut)) {
        helix_abortOnStallTimeout(heap, 1U);
    }
    HelixHeap_ThrowOutOfMemory(heap);
}

static void *allocPinnedMemory(HelixHeap *heap, size_t alignedSize,
                               bool forceStripe0) {
    bool ownedDeadline = false;
    void *res =
        allocPinnedMemoryBody(heap, alignedSize, forceStripe0, &ownedDeadline);
    if (UNLIKELY(ownedDeadline)) {
        helix_releaseSlowAllocDeadline(currentMutatorThread, true);
    }
    return res;
}

static bool tryRefillRawPtrLabInRegion(HelixHeap *heap, HelixAllocBuffer *lab,
                                       uint32_t rId, size_t minSize,
                                       size_t targetSlice,
                                       uint32_t *outRetries) {
    if (lab == NULL || rId == UINT32_MAX ||
        rId >= HelixHeap_CommittedRegions(heap)) {
        return false;
    }
    HelixRegion *r = &heap->regions[rId];
    if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            HELIX_REGION_YOUNG ||
        atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
            HELIX_BM_FULL ||
        !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR) ||
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rId],
                             memory_order_acquire) != HELIX_CSET_NONE) {
        return false;
    }
    uintptr_t end = HelixRegion_End(heap->heapBase, heap->regionShift, rId);
    uintptr_t cur = atomic_load_explicit(&r->top, memory_order_relaxed);
    uint32_t retries = 0U;
    for (;;) {
        uintptr_t sliceStart =
            Helix_AlignUp(cur, HELIX_ALLOC_BITMAP_WORD_BYTES);
        if (sliceStart < cur || sliceStart >= end ||
            minSize > (size_t)(end - sliceStart)) {
            if (outRetries != NULL) {
                *outRetries = retries;
            }
            return false;
        }
        size_t avail = (size_t)(end - sliceStart);
        size_t take =
            avail < targetSlice
                ? (avail & ~(size_t)(HELIX_ALLOC_BITMAP_WORD_BYTES - 1U))
                : targetSlice;
        if (take < minSize) {
            take = avail;
        }
        uintptr_t prevCur = cur;
        if (atomic_compare_exchange_weak_explicit(
                &r->top, &cur, sliceStart + take, memory_order_acq_rel,
                memory_order_relaxed)) {
            if (outRetries != NULL) {
                *outRetries = retries;
            }
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            helixZeroClaimedRange(cur, sliceStart + take, dirty);
            __atomic_store_n(&lab->cursor, sliceStart, __ATOMIC_RELAXED);
            __atomic_store_n(&lab->spanStart, sliceStart, __ATOMIC_RELAXED);
            lab->limit = sliceStart + take;
            lab->regionId = rId;
            return true;
        }
        if (cur != prevCur) {
            retries++;
        }
    }
}

static void *tryAllocFromRawPtrLabRefill(HelixHeap *heap, MutatorThread *self,
                                         size_t alignedSize) {
    if (self == NULL || alignedSize > HELIX_RAW_PTR_LAB_MAX_OBJ_BYTES ||
        UNLIKELY(HelixAllocProfile_IsEnabled()) ||
        UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                      memory_order_relaxed)) ||
        UNLIKELY(helix_isInEmergencyOom())) {
        return NULL;
    }
    HelixAllocBuffer *lab = &self->rawPtrLab;
    if (lab->regionId != UINT32_MAX &&
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[lab->regionId],
            memory_order_relaxed) == HELIX_CSET_NONE &&
        alignedSize <= lab->limit - lab->cursor) {
        uintptr_t ptr = lab->cursor;
        __atomic_store_n(&lab->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
        return (void *)ptr;
    }
    HelixMutatorThread_RetireRawPtrLab(self);

    size_t targetSlice = (heap->regionSize <= ((size_t)256U * 1024U))
                             ? HELIX_RAW_PTR_LAB_COMPACT_REFILL
                             : HELIX_RAW_PTR_LAB_REFILL_BYTES;
    if (targetSlice < alignedSize) {
        targetSlice = Helix_AlignUp(alignedSize, HELIX_ALLOC_BITMAP_WORD_BYTES);
    }
    HelixActiveRegionPool *pool = &heap->activeRawPtrPool;
    uintptr_t threadSalt = (uintptr_t)self;
    uint32_t stripeIdx = helixPoolSelectStripe(heap, pool, self, threadSalt);
    uint32_t activeId =
        atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
    uint32_t retries = 0U;
    if (tryRefillRawPtrLabInRegion(heap, lab, activeId, alignedSize,
                                   targetSlice, &retries)) {
        if (UNLIKELY(retries > 0U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
            if (retries >= 2U) {
                helixPoolRehashOnCollision(heap, pool, self, threadSalt);
            }
        }
        uintptr_t ptr = lab->cursor;
        __atomic_store_n(&lab->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
        return (void *)ptr;
    }
    if (UNLIKELY(retries > 0U)) {
        HelixActivePool_NoteContention(heap, pool, retries);
        if (retries >= 2U) {
            helixPoolRehashOnCollision(heap, pool, self, threadSalt);
        }
    }

    // Do not block or pop fresh regions here if an explicit request deadline
    // already expired; let `allocRawPtrBoxMemoryBody` handle 0ms shedding.
    if (!helix_isStallTimeoutExempt(self, false)) {
        uint64_t reqDeadline =
            self->allocDeadlineContext & HELIX_ALLOC_CTX_DEADLINE_MASK;
        if (UNLIKELY(reqDeadline != 0ULL &&
                     helix_hasDeadlineExpired(reqDeadline, NULL))) {
            return NULL;
        }
    }

    const bool isEpsilon = HelixMemoryControl_IsEpsilon(&heap->memCtrl);
    if (!isEpsilon) {
        HelixCollector_CheckTriggers(heap);
    }
    HelixReserveMode reserveMode =
        isEpsilon ? HELIX_RESERVE_GC : HELIX_RESERVE_NONE;
    for (int casTry = 0; casTry < 2; casTry++) {
        uint32_t stripes =
            atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
        if (UNLIKELY(stripes == 0U))
            stripes = 1U;
        if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
            stripes = HELIX_ACTIVE_REGION_STRIPES;
        stripeIdx = helixPoolSelectStripeCount(heap, stripes, self, threadSalt);
        uint32_t curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        uint32_t curRetries = 0U;
        if (tryRefillRawPtrLabInRegion(heap, lab, curId, alignedSize,
                                       targetSlice, &curRetries)) {
            uintptr_t ptr = lab->cursor;
            __atomic_store_n(&lab->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
            return (void *)ptr;
        }
        HelixRegion *r = helix_allocRegionMode(heap, HELIX_REGION_YOUNG, 0,
                                               reserveMode, true);
        if (r == NULL) {
            return NULL;
        }
        HelixRegion_SetFlag(r, HELIX_REGION_FLAG_RAW_PTR);
        helixMarkRawPtrRegionBitmap(heap, r->id);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_release);
        uint32_t expected = curId;
        if (!atomic_compare_exchange_strong_explicit(
                &pool->slots[stripeIdx], &expected, r->id, memory_order_acq_rel,
                memory_order_acquire)) {
            returnUntouchedFreshRegion(heap, r, HELIX_REGION_YOUNG);
            HelixActivePool_NoteContention(heap, pool, 2U);
            helixPoolRehashOnCollision(heap, pool, self, threadSalt);
            if (tryRefillRawPtrLabInRegion(heap, lab, expected, alignedSize,
                                           targetSlice, NULL)) {
                uintptr_t ptr = lab->cursor;
                __atomic_store_n(&lab->cursor, ptr + alignedSize,
                                 __ATOMIC_RELAXED);
                return (void *)ptr;
            }
            continue;
        }
        if (tryRefillRawPtrLabInRegion(heap, lab, r->id, alignedSize,
                                       targetSlice, NULL)) {
            uintptr_t ptr = lab->cursor;
            __atomic_store_n(&lab->cursor, ptr + alignedSize, __ATOMIC_RELAXED);
            return (void *)ptr;
        }
    }
    return NULL;
}

static void *tryBumpInRawPtrRegion(HelixHeap *heap, uint32_t rId,
                                   size_t alignedSize, uint32_t *outRetries) {
    if (rId == UINT32_MAX || rId >= HelixHeap_CommittedRegions(heap))
        return NULL;
    HelixRegion *r = &heap->regions[rId];
    if (atomic_load_explicit(&r->state, memory_order_acquire) !=
            HELIX_REGION_YOUNG ||
        atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
            HELIX_BM_FULL ||
        !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_RAW_PTR) ||
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rId],
                             memory_order_acquire) != HELIX_CSET_NONE) {
        return NULL;
    }
    uintptr_t end = HelixRegion_End(heap->heapBase, heap->regionShift, rId);
    uintptr_t cur = atomic_load_explicit(&r->top, memory_order_relaxed);
    uint32_t retries = 0U;
    while (cur <= end && alignedSize <= (size_t)(end - cur)) {
        uintptr_t prevCur = cur;
        if (atomic_compare_exchange_weak_explicit(
                &r->top, &cur, cur + alignedSize, memory_order_acq_rel,
                memory_order_relaxed)) {
            if (outRetries != NULL) {
                *outRetries = retries;
            }
            uintptr_t dirty =
                atomic_load_explicit(&r->dirtyLimit, memory_order_acquire);
            helixZeroClaimedRange(cur, cur + alignedSize, dirty);
            return (void *)cur;
        }
        // Count only genuine contention where another thread advanced `r->top`
        // (ignoring spurious ARM64 LL/SC weak-CAS failures).
        if (cur != prevCur) {
            retries++;
        }
    }
    if (outRetries != NULL) {
        *outRetries = retries;
    }
    return NULL;
}

static void *tryAllocFromOrInstallRawPtrRegion(HelixHeap *heap,
                                               size_t alignedSize,
                                               HelixReserveMode reserveMode,
                                               MutatorThread *self,
                                               uintptr_t threadSalt) {
    HelixActiveRegionPool *pool = &heap->activeRawPtrPool;
    for (int casTry = 0; casTry < 3; casTry++) {
        uint32_t stripes =
            atomic_load_explicit(&pool->stripeCount, memory_order_acquire);
        if (UNLIKELY(stripes == 0U))
            stripes = 1U;
        if (UNLIKELY(stripes > HELIX_ACTIVE_REGION_STRIPES))
            stripes = HELIX_ACTIVE_REGION_STRIPES;
        uint32_t stripeIdx =
            helixPoolSelectStripeCount(heap, stripes, self, threadSalt);
        uint32_t curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        uint32_t retries = 0U;
        void *ptr = tryBumpInRawPtrRegion(heap, curId, alignedSize, &retries);
        if (UNLIKELY(retries > 0U)) {
            HelixActivePool_NoteContention(heap, pool, retries);
            if (retries >= 2U) {
                helixPoolRehashOnCollision(heap, pool, self, threadSalt);
            }
        }
        if (ptr != NULL) {
            return ptr;
        }
        HelixRegion *r = helix_allocRegionMode(heap, HELIX_REGION_YOUNG, 0,
                                               reserveMode, true);
        if (r == NULL) {
            // No free region available right now (Epsilon mode or tight heap):
            // probe sibling active RAW_PTR stripes before stalling or falling
            // back outside RAW_PTR segregation so free tail bytes in other
            // stripes are never wasted.
            if (stripes > 1U) {
                uint32_t mask = stripes - 1U;
                for (uint32_t s = 1U; s < stripes; s++) {
                    uint32_t altIdx = (stripeIdx + s) & mask;
                    uint32_t altId = atomic_load_explicit(&pool->slots[altIdx],
                                                          memory_order_acquire);
                    void *altPtr =
                        tryBumpInRawPtrRegion(heap, altId, alignedSize, NULL);
                    if (altPtr != NULL) {
                        helixPoolRehashOnCollision(heap, pool, self,
                                                   threadSalt);
                        return altPtr;
                    }
                }
            }
            return NULL;
        }
        // `r` is completely empty (`top == base`) and unpublished; tag as a
        // dedicated `RAW_PTR` region with `HELIX_BM_FULL` before installing
        // into `activeRawPtrPool.slots[stripeIdx]` so every bumped `BoxedPtr`
        // publishes its exact `allocBitmap` start bit and surviving copies are
        // detected in O(1).
        HelixRegion_SetFlag(r, HELIX_REGION_FLAG_RAW_PTR);
        helixMarkRawPtrRegionBitmap(heap, r->id);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_release);
        uint32_t expected = curId;
        if (!atomic_compare_exchange_strong_explicit(
                &pool->slots[stripeIdx], &expected, r->id, memory_order_acq_rel,
                memory_order_acquire)) {
            returnUntouchedFreshRegion(heap, r, HELIX_REGION_YOUNG);
            HelixActivePool_NoteContention(heap, pool, 2U);
            helixPoolRehashOnCollision(heap, pool, self, threadSalt);
            uint32_t lossRetries = 0U;
            ptr = tryBumpInRawPtrRegion(heap, expected, alignedSize,
                                        &lossRetries);
            if (UNLIKELY(lossRetries > 0U)) {
                HelixActivePool_NoteContention(heap, pool, lossRetries);
            }
            if (ptr != NULL) {
                return ptr;
            }
            continue;
        }
        uint32_t winRetries = 0U;
        ptr = tryBumpInRawPtrRegion(heap, r->id, alignedSize, &winRetries);
        if (UNLIKELY(winRetries > 0U)) {
            HelixActivePool_NoteContention(heap, pool, winRetries);
        }
        if (ptr != NULL) {
            return ptr;
        }
    }
    return NULL;
}

static void *allocRawPtrBoxMemoryBody(HelixHeap *heap, size_t alignedSize,
                                      bool *ioOwnedDeadline,
                                      bool *outUsedTlab) {
    *outUsedTlab = false;
    if (alignedSize > heap->regionSize / 2) {
        return allocRawMemory(heap, alignedSize, false, false, outUsedTlab);
    }
    HelixActiveRegionPool *pool = &heap->activeRawPtrPool;
    MutatorThread *self = currentMutatorThread;
    uintptr_t threadSalt =
        (self != NULL) ? (uintptr_t)self : (uintptr_t)&threadSalt;
    uint32_t stripeIdx = helixPoolSelectStripe(heap, pool, self, threadSalt);
    uint32_t activeId =
        atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
    uint32_t retries = 0U;
    void *ptr = tryBumpInRawPtrRegion(heap, activeId, alignedSize, &retries);
    if (UNLIKELY(retries > 0U)) {
        HelixActivePool_NoteContention(heap, pool, retries);
        if (retries >= 2U) {
            helixPoolRehashOnCollision(heap, pool, self, threadSalt);
        }
    }
    if (LIKELY(ptr != NULL))
        return ptr;

    if (UNLIKELY(HelixMemoryControl_IsEpsilon(&heap->memCtrl))) {
        for (int attempt = 0; attempt < 8; attempt++) {
            ptr = tryAllocFromOrInstallRawPtrRegion(
                heap, alignedSize, HELIX_RESERVE_GC, self, threadSalt);
            if (ptr != NULL) {
                return ptr;
            }
        }
        HelixHeap_ThrowOutOfMemory(heap);
    }
    if (UNLIKELY(helix_isInEmergencyOom())) {
        ptr = tryAllocFromOrInstallRawPtrRegion(
            heap, alignedSize, HELIX_RESERVE_NONE, self, threadSalt);
        if (ptr != NULL) {
            return ptr;
        }
        return allocRawMemory(heap, alignedSize, false, true, outUsedTlab);
    }
    // Under an already-expired request deadline on a tight/Redline heap where
    // `activeRawPtrPool` has no open slot, satisfy small `RawPtrBox`
    // allocations from the mutator's already-open Young TLAB before entering
    // Redline admission shedding or stalling for a new RAW_PTR region.
    if (self != NULL && !helix_isStallTimeoutExempt(self, false)) {
        uint64_t reqDeadline =
            self->allocDeadlineContext & HELIX_ALLOC_CTX_DEADLINE_MASK;
        if (UNLIKELY(reqDeadline != 0ULL &&
                     helix_hasDeadlineExpired(reqDeadline, NULL))) {
            HelixAllocBuffer *tlab = &self->tlab;
            if (tlab->cursor + alignedSize <= tlab->limit &&
                (tlab->regionId == UINT32_MAX ||
                 atomic_load_explicit(
                     (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                     memory_order_relaxed) == HELIX_CSET_NONE)) {
                uintptr_t fastPtr = tlab->cursor;
                __atomic_store_n(&tlab->cursor, fastPtr + alignedSize,
                                 __ATOMIC_RELAXED);
                *outUsedTlab = true;
                return (void *)fastPtr;
            }
        }
    }
    uint64_t entryFull =
        atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
    uint64_t rawEntryOldTarget = helix_computeEntryOldTarget(heap);
    uint64_t rawLastReclaimEpoch =
        atomic_load_explicit(&heap->reclaimProgressEpoch, memory_order_acquire);
    uint32_t rawProgressBudget = helix_computeProgressBudget(heap);
    uint64_t rawDeadlineNs = 0ULL;
    bool rawDeadlineArmed = false;
    HelixCollector_CheckTriggers(heap);
    helix_maybePaceRedlineRefillEx(heap, alignedSize, false, &rawDeadlineArmed,
                                   &rawDeadlineNs, ioOwnedDeadline);
    uint32_t stalls = 0U;
    bool rawForcedOld = false;
    int fullsObserved = 0;
    bool rawTimedOut = false;
    uint32_t rawMaxAttempts =
        HelixPolicy_ComputeMaxActiveStalls(atomic_load_explicit(
            &heap->activeYoungPool.stripeCount, memory_order_acquire)) +
        4U;
    for (uint32_t attempt = 0U; attempt < rawMaxAttempts; attempt++) {
        ptr = tryAllocFromOrInstallRawPtrRegion(
            heap, alignedSize, HELIX_RESERVE_NONE, self, threadSalt);
        if (ptr != NULL) {
            return ptr;
        }
        helix_ensureSlowAllocDeadline(heap, self, false, &rawDeadlineArmed,
                                      &rawDeadlineNs, ioOwnedDeadline);
        if (UNLIKELY(helix_hasDeadlineExpired(rawDeadlineNs, NULL))) {
            rawTimedOut = true;
            break;
        }

        HelixAllocEscalationAction act = helix_chooseAllocEscalation(
            heap, &stalls, &attempt, &rawLastReclaimEpoch, &rawProgressBudget,
            rawEntryOldTarget, rawForcedOld, false);
        if (act == HELIX_ESCALATE_STALL_NORMAL) {
            stalls++;
            if (handleAllocationStall(heap, 1U, entryFull, false,
                                      rawDeadlineNs)) {
                rawTimedOut = true;
                break;
            }
        } else if (act == HELIX_ESCALATE_STALL_FORCE_OLD) {
            rawForcedOld = true;
            stalls++;
            if (handleAllocationStallEx(heap, 1U, entryFull, false, true,
                                        rawDeadlineNs)) {
                rawTimedOut = true;
                break;
            }
        } else {
            if (UNLIKELY(helix_hasDeadlineExpired(rawDeadlineNs, NULL))) {
                rawTimedOut = true;
                break;
            }
            uint64_t seenFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            bool ranFull = HelixCollector_CollectFullSTWOnOOM(heap, seenFull);
            uint64_t afterFull =
                atomic_load_explicit(&heap->fullGcCount, memory_order_acquire);
            if (ranFull || afterFull != seenFull) {
                fullsObserved++;
                if (fullsObserved >= 2) {
                    break;
                }
            } else {
                HelixMutator_SafeYieldBackoff(true);
            }
        }
    }
    ptr = tryAllocFromOrInstallRawPtrRegion(
        heap, alignedSize, HELIX_RESERVE_NONE, self, threadSalt);
    if (ptr != NULL) {
        return ptr;
    }
    if (!rawTimedOut && canMutatorDipIntoEvacReserve(heap, fullsObserved)) {
        ptr = tryAllocFromOrInstallRawPtrRegion(
            heap, alignedSize, HELIX_RESERVE_MUTATOR_DIP, self, threadSalt);
        if (ptr != NULL) {
            return ptr;
        }
    }
    // Fall back to `allocRawMemory` (keeping `activeSlowAllocDeadlineNs` armed
    // when `rawTimedOut` is true): satisfies small `RawPtrBox` allocations in
    // 0ms if the mutator's Young TLAB, active Young pool, or recycled gaps have
    // room, and sheds immediately without stalling twice if all are exhausted.
    return allocRawMemory(heap, alignedSize, false, true, outUsedTlab);
}

static void *allocRawPtrBoxMemory(HelixHeap *heap, size_t alignedSize,
                                  bool *outUsedTlab) {
    bool ownedDeadline = false;
    void *res = allocRawPtrBoxMemoryBody(heap, alignedSize, &ownedDeadline,
                                         outUsedTlab);
    if (UNLIKELY(ownedDeadline)) {
        helix_releaseSlowAllocDeadline(currentMutatorThread, true);
    }
    return res;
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
                      ? (Object *)allocPinnedMemory(heap, alignedSize, false)
                      : (Object *)allocRawMemory(
                            heap, alignedSize, HelixObject_IsPointerFree(rtti),
                            true, &usedTlab);
    recordAllocationPublish(heap, currentMutatorThread, obj, rtti, alignedSize,
                            usedTlab);
    return (void *)obj;
}

NOINLINE void *HelixHeap_AllocRawPtrBox(HelixHeap *heap, Rtti *rtti,
                                        size_t alignedSize) {
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        HelixCollector_InvokePendingWeakRefCallback(heap, true);
    }
    MutatorThread *fastSelf = currentMutatorThread;
    Object *fastObj =
        (Object *)tryAllocFromRawPtrLabRefill(heap, fastSelf, alignedSize);
    if (LIKELY(fastObj != NULL)) {
        Object_SetRtti(fastObj, rtti);
        size_t fastGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)fastObj);
        HelixBitmap_SetExclusiveRelease(&heap->allocBitmap, fastGranule);
        return (void *)fastObj;
    }
    bool usedTlab = false;
    Object *obj = (Object *)allocRawPtrBoxMemory(heap, alignedSize, &usedTlab);
    Object_SetRtti(obj, rtti);
    size_t granule = HelixHeap_GranuleIndex(heap, (uintptr_t)obj);
    // `obj` is a freshly bumped unique granule whose `allocBitmap` bit is 0;
    // `HelixBitmap_SetExclusiveRelease` performs an atomic release OR (`ldsetl`
    // on ARM64) publishing `Object_SetRtti` without an extra fence or pre-load.
    HelixBitmap_SetExclusiveRelease(&heap->allocBitmap, granule);
    // If tight-OOM or oversize fallback placed `obj` outside a dedicated
    // `HELIX_REGION_FLAG_RAW_PTR` region, register it eagerly so unescaped
    // stack-only `BoxedPtr`s still get conservatively scanned at STW without
    // relying on `HelixRoots.c`'s `HELIX_REGION_FLAG_RAW_PTR` root follow.
    uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    if (UNLIKELY(objRIdx >= HelixHeap_CommittedRegions(heap) ||
                 !HelixRegion_HasFlag(&heap->regions[objRIdx],
                                      HELIX_REGION_FLAG_RAW_PTR))) {
        HelixHeap_RegisterSpecialObjectFast(heap, currentMutatorThread, obj);
    }
#if GC_METRICS_ENABLED
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && !usedTlab) {
        uint64_t prev =
            atomic_load_explicit(&self->allocatedBytes, memory_order_relaxed);
        atomic_store_explicit(&self->allocatedBytes, prev + alignedSize,
                              memory_order_relaxed);
    }
#else
    (void)alignedSize;
#endif
    // Note: Scala codegen emits a 2-instruction inline in-heap range check at
    // `BoxedPtr.rawptr` `Op.Fieldstore` calling
    // `scalanative_GC_helix_register_raw_ptr_owner(obj)` ONLY when `rawptr`
    // points inside `[heapBase, heapBase + heapMaxBytes)`. Off-heap `Ptr`s
    // (`malloc`, `stackalloc`, `Zone`, `kqueue`, `NULL`) register zero entries!
    if (UNLIKELY(HelixAllocProfile_IsEnabled())) {
        HelixAllocProfile_OnSlowAlloc(currentMutatorThread, obj, rtti,
                                      alignedSize, false);
    }
    if (UNLIKELY(atomic_load_explicit(&heap->nocacheEnabled,
                                      memory_order_relaxed))) {
        atomic_fetch_add_explicit(&heap->nocacheSlowAllocs, 1ULL,
                                  memory_order_relaxed);
    }
    return (void *)obj;
}

static NOINLINE void *allocPinnedObject(HelixHeap *heap, Rtti *rtti,
                                        size_t alignedSize, bool forceStripe0) {
    if (UNLIKELY(atomic_load_explicit(&heap->weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        HelixCollector_InvokePendingWeakRefCallback(heap, true);
    }
    Object *obj = (Object *)allocPinnedMemory(heap, alignedSize, forceStripe0);
    // Pin-before-publish: mark pinBitmap & increment permanentPinCount BEFORE
    // publishing RTTI/allocBitmap so activePinnedPool stays pinned across
    // Old GC Final-Mark and Phase 2 Grouping skips it in O(1); when an object
    // becomes unreachable (e.g. closed handle or lost module-init CAS race),
    // Final-Mark `helix_recomputeRegionPermanentPinsSTW` ignores unmarked dead
    // objects and reclaims the pin automatically.
    if (LIKELY(alignedSize <= heap->regionSize / 2 &&
               !HelixObject_IsIntrinsicPinned(rtti))) {
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        size_t granule = HelixHeap_GranuleIndex(heap, (uintptr_t)obj);
        HelixRegion_SetFlag(&heap->regions[rIdx],
                            HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
        if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
            HelixHeap_RecordPermanentPin(heap, &heap->regions[rIdx], true);
        }
    }
    recordAllocationPublish(heap, currentMutatorThread, obj, rtti, alignedSize,
                            false);
    return (void *)obj;
}

NOINLINE void *HelixHeap_AllocImmortal(HelixHeap *heap, Rtti *rtti,
                                       size_t alignedSize) {
    // Pack immortal Scala `object` singletons (rooted forever in __sn_globals)
    // densely into stripe 0 of `activePinnedPool` (Old) instead of scattering
    // them across multiple permanently non-compactable pinned regions or
    // ephemeral Young TLAB regions.
    return allocPinnedObject(heap, rtti, alignedSize, true);
}

NOINLINE void *HelixHeap_AllocPinned(HelixHeap *heap, Rtti *rtti,
                                     size_t alignedSize) {
    // Pack concrete off-heap-escaping handle objects (e.g. epoll/kqueue
    // userdata handles) densely into `activePinnedPool` (Old) instead of
    // pinning individual ephemeral Young TLAB regions in-place.
    return allocPinnedObject(heap, rtti, alignedSize, false);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocSmallSlow(Rtti *rtti, size_t alignedSize) {
#if HELIX_HAS_MUSTTAIL
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
#endif
    return HelixHeap_AllocSmall(&helixHeap, rtti, alignedSize);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocSmallArraySlow(Rtti *rtti, size_t alignedSize, size_t length,
                              size_t stride) {
#if HELIX_HAS_MUSTTAIL
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
#endif
    return HelixHeap_AllocArray(&helixHeap, rtti, length, stride, alignedSize);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *HelixHeap_AllocSlow(Rtti *rtti,
                                                         size_t alignedSize) {
#if HELIX_HAS_MUSTTAIL
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
#endif
    if (alignedSize > helixHeap.regionSize / 2) {
        return HelixHeap_AllocLarge(&helixHeap, rtti, alignedSize);
    }
    return HelixHeap_AllocSmall(&helixHeap, rtti, alignedSize);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocArrayRecorded(Rtti *rtti, size_t length, size_t stride) {
    size_t size;
    if (UNLIKELY(__builtin_mul_overflow(length, stride, &size) ||
                 __builtin_add_overflow(size, (size_t)rtti->size, &size) ||
                 size > helixHeap.heapMaxBytes)) {
        if (!HelixMemoryControl_IsEpsilon(&helixHeap.memCtrl)) {
            HelixCollector_CollectFullSTW(&helixHeap, true, true);
        }
        HelixHeap_ThrowOutOfMemory(&helixHeap);
    }
    size = Helix_AlignUp(size, HELIX_ALLOC_ALIGNMENT);
    return HelixHeap_AllocArray(&helixHeap, rtti, length, stride, size);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_AllocArraySlow(Rtti *rtti, size_t length, size_t stride) {
#if HELIX_HAS_MUSTTAIL
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
#endif
    return HelixHeap_AllocArrayRecorded(rtti, length, stride);
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_CopyOfRefsSlow(Rtti *arrcls, void *srcObj, size_t srcPos,
                         size_t copyLen, size_t newLen) {
#if HELIX_HAS_MUSTTAIL
    HELIX_MANAGED_ENTRY(currentMutatorThread);
#endif
    // Keep srcObj on the C stack across HelixHeap_AllocArraySlow (which may
    // trigger a Young or Full GC) so conservative stack scanning pins srcObj's
    // region, and resolve any prior forwarding word afterward.
    volatile Object *pinnedSrc = (Object *)srcObj;
    ArrayHeader *arr = (ArrayHeader *)HelixHeap_AllocArraySlow(
        arrcls, newLen, sizeof(HelixRef_t));
    if (UNLIKELY(copyLen > newLen)) {
        copyLen = newLen;
    }
    if (copyLen > 0) {
        Object *resolvedSrc =
            HelixObject_ResolveForwarded((Object *)(uintptr_t)pinnedSrc);
        HelixRef_t *dstSlots = (HelixRef_t *)(arr + 1);
        const HelixRef_t *srcSlots =
            (const HelixRef_t *)((const ArrayHeader *)resolvedSrc + 1) + srcPos;
        uint8_t evacActive = atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_state.evacActive,
            memory_order_relaxed);
        bool didYield = false;
        HelixBarrier_CopyRefsFreshSlowYield(dstSlots, (void *)srcSlots, copyLen,
                                            evacActive, &didYield);
        if (UNLIKELY(didYield)) {
            // Preserve the `allocCallFreshness` contract across an inner
            // `scalanative_GC_yield()` on `> 1024`-element copies: re-dirty the
            // entire destination array (including any `[copyLen..newLen)` tail
            // whose pre-dirtied cards may have been swapped at Init-Young STW)
            // and snapshot copied elements into SATB if Init-Old-Mark STW
            // raised `tams` above `arr`.
            size_t totalBytes =
                sizeof(ArrayHeader) + newLen * sizeof(HelixRef_t);
            HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)arr, totalBytes);
            if (atomic_load_explicit(
                    (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                    memory_order_acquire) != 0U) {
                HelixAtomicRef_t *aSlots = (HelixAtomicRef_t *)dstSlots;
                for (size_t i = 0U; i < copyLen; i++) {
                    void *v = (void *)HelixSlot_Load((void *)&aSlots[i], false,
                                                     memory_order_relaxed);
                    HelixBarrier_RecordSatbUnverifiedVal(&helixHeap, v);
                }
            }
        }
    }
    return (void *)arr;
}

HELIX_ALLOC_SLOW_PATH NOINLINE void *
HelixHeap_CopyOfPrimSlow(Rtti *arrcls, void *srcObj, size_t srcPos,
                         size_t copyLen, size_t newLen, size_t stride) {
#if HELIX_HAS_MUSTTAIL
    HELIX_MANAGED_ENTRY(currentMutatorThread);
#endif
    size_t payloadBytes;
    size_t rawSize;
    if (UNLIKELY(__builtin_mul_overflow(newLen, stride, &payloadBytes) ||
                 __builtin_add_overflow(payloadBytes, (size_t)arrcls->size,
                                        &rawSize) ||
                 rawSize > helixHeap.heapMaxBytes)) {
        if (!HelixMemoryControl_IsEpsilon(&helixHeap.memCtrl)) {
            HelixCollector_CollectFullSTW(&helixHeap, true, true);
        }
        HelixHeap_ThrowOutOfMemory(&helixHeap);
    }
    size_t alignedSize = Helix_AlignUp(rawSize, HELIX_ALLOC_ALIGNMENT);
    if (UNLIKELY(copyLen > newLen)) {
        copyLen = newLen;
    }
    size_t copyBytes = copyLen * stride;

    // Keep srcObj on the C stack across allocation (which may trigger a Young
    // or Full GC on tight heaps) so conservative stack scanning pins srcObj's
    // region, then resolve any prior forwarding word before `memcpy`.
    volatile Object *pinnedSrc = (Object *)srcObj;
    if (UNLIKELY(atomic_load_explicit(&helixHeap.weakRefsCollectedPending,
                                      memory_order_relaxed))) {
        HelixCollector_InvokePendingWeakRefCallback(&helixHeap, true);
    }

    MutatorThread *self = currentMutatorThread;
    ArrayHeader *arr = NULL;
    bool usedTlab = false;
    bool triggeredDirectCheck = false;

    // Direct Young slice fast path for [2 KiB .. regionSize / 2] primitive
    // copies: claims a 512B-aligned slice directly from `activeYoungLeafPool`
    // (when demand-activated with headroom) or unified `activeYoungPool` while
    // skipping `memset` over `[0 .. sizeof(ArrayHeader) + copyBytes)` (the
    // exact bytes immediately written by header stores + `memcpy`).
    if (alignedSize >= 2048U && alignedSize <= (helixHeap.regionSize >> 1) &&
        LIKELY(!HelixObject_IsIntrinsicPinned(arrcls) &&
               HelixObject_IsPointerFree(arrcls) &&
               !UNLIKELY(helix_isInEmergencyOom()) &&
               !HelixMemoryControl_IsEpsilon(&helixHeap.memCtrl) &&
               !HelixAllocProfile_IsEnabled() &&
               !atomic_load_explicit(&helixHeap.nocacheEnabled,
                                     memory_order_relaxed) &&
               atomic_load_explicit(&helixHeap.recycledGapHint,
                                    memory_order_acquire) == 0U)) {
        HelixBarrier_PollSatbHandshake(&helixHeap, self);
        uintptr_t threadSalt =
            (self != NULL) ? (uintptr_t)self : (uintptr_t)&threadSalt;
        size_t skipPrefix = sizeof(ArrayHeader) + copyBytes;
        const bool copyUseLeaf = helix_shouldUseYoungLeafPool(&helixHeap);
        HelixActiveRegionPool *copyPool = copyUseLeaf
                                              ? &helixHeap.activeYoungLeafPool
                                              : &helixHeap.activeYoungPool;
        HelixAllocBuffer *copyTlab =
            (self != NULL) ? (copyUseLeaf ? &self->leafTlab : &self->tlab)
                           : NULL;
        if (copyTlab != NULL && copyTlab->regionId != UINT32_MAX &&
            atomic_load_explicit(
                (_Atomic(uint8_t) *)&helixHeap.csetTable[copyTlab->regionId],
                memory_order_relaxed) == HELIX_CSET_NONE) {
            arr = (ArrayHeader *)tryDirectAllocFromYoungRegionEx(
                &helixHeap, copyTlab->regionId, alignedSize, skipPrefix, NULL,
                copyUseLeaf);
        }
        if (arr == NULL) {
            arr = (ArrayHeader *)tryDirectAllocFromActiveYoungPoolEx(
                &helixHeap, copyPool, alignedSize, skipPrefix, threadSalt,
                copyUseLeaf);
        }
        if (arr == NULL &&
            hasFreeRegionsForMutator(&helixHeap, HELIX_RESERVE_NONE)) {
            arr = (ArrayHeader *)allocDirectFromNewYoungRegionEx(
                &helixHeap, copyPool, alignedSize, skipPrefix, threadSalt,
                HELIX_RESERVE_NONE, copyUseLeaf);
        }
        if (arr != NULL) {
            triggeredDirectCheck = true;
        }
    }

    if (arr == NULL) {
        arr = UNLIKELY(HelixObject_IsIntrinsicPinned(arrcls))
                  ? (ArrayHeader *)allocPinnedMemory(&helixHeap, alignedSize,
                                                     false)
                  : (ArrayHeader *)allocRawMemory(
                        &helixHeap, alignedSize,
                        HelixObject_IsPointerFree(arrcls), true, &usedTlab);
    }

    if (triggeredDirectCheck) {
        HelixObject_ClearUnzeroedHeaderTail((Object *)arr);
    }
    ArrayHeader_SetDimensions(arr, (int32_t)newLen, (int32_t)stride);
    if (copyBytes > 0U) {
        Object *resolvedSrc =
            HelixObject_ResolveForwarded((Object *)(uintptr_t)pinnedSrc);
        const uint8_t *srcBytes =
            (const uint8_t *)((const ArrayHeader *)resolvedSrc + 1) +
            srcPos * stride;
        memcpy((void *)(arr + 1), (const void *)srcBytes, copyBytes);
    }
    recordAllocationPublish(&helixHeap, self, (Object *)arr, arrcls,
                            alignedSize, usedTlab);
    if (triggeredDirectCheck) {
        HelixCollector_CheckTriggers(&helixHeap);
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
                      ? (Object *)allocPinnedMemory(heap, alignedSize, false)
                      : (Object *)allocRawMemory(
                            heap, alignedSize, HelixObject_IsPointerFree(rtti),
                            true, &usedTlab);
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
            ? (ArrayHeader *)allocPinnedMemory(heap, alignedSize, false)
            : (ArrayHeader *)allocRawMemory(heap, alignedSize,
                                            HelixObject_IsPointerFree(rtti),
                                            true, &usedTlab);
    // Write length and stride BEFORE publishing in allocBitmap so concurrent GC
    // threads always observe valid array dimensions.
    ArrayHeader_SetDimensions(arr, (int32_t)length, (int32_t)stride);
    recordAllocationPublish(heap, currentMutatorThread, (Object *)arr, rtti,
                            alignedSize, usedTlab);
    return (void *)arr;
}

#endif // defined(SCALANATIVE_GC_HELIX)
