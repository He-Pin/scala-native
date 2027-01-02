#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixCollectorInternal.h"
#include "HelixStableRef.h"
#include "HelixSwar.h"
#include "shared/ScalaNativeGC.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

void HelixStableRef_Init(HelixStableRefRegistry *reg) {
    atomic_init(&reg->head, NULL);
    atomic_init(&reg->freeHint, NULL);
    atomic_init(&reg->activeCount, 0U);
    atomic_init(&reg->blockCount, 0U);
}

void HelixStableRef_Shutdown(HelixStableRefRegistry *reg) {
    HelixStableRefBlock *cur =
        atomic_exchange_explicit(&reg->head, NULL, memory_order_acq_rel);
    atomic_store_explicit(&reg->freeHint, NULL, memory_order_release);
    atomic_store_explicit(&reg->activeCount, 0U, memory_order_release);
    atomic_store_explicit(&reg->blockCount, 0U, memory_order_release);
    while (cur != NULL) {
        HelixStableRefBlock *next =
            atomic_load_explicit(&cur->next, memory_order_relaxed);
        void *raw = cur->rawAlloc;
        cur->magic = 0U;
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, raw,
                            sizeof(HelixStableRefBlock) +
                                HELIX_STABLE_REF_BLOCK_ALIGN);
        cur = next;
    }
}

static bool helixStableRefTryClaimInBlock(HelixStableRefBlock *blk,
                                          uint32_t *outIdx) {
    uint64_t mask =
        atomic_load_explicit(&blk->claimedMask, memory_order_acquire);
    while (mask != ~0ULL) {
        uint32_t idx = (uint32_t)HelixSwar_Ctz64(~mask);
        uint64_t bit = 1ULL << idx;
        if (atomic_compare_exchange_weak_explicit(
                &blk->claimedMask, &mask, mask | bit, memory_order_acq_rel,
                memory_order_acquire)) {
            *outIdx = idx;
            return true;
        }
    }
    return false;
}

static HelixStableRefBlock *
helixStableRefAllocBlockAndClaim0(HelixStableRefRegistry *reg) {
    const size_t align = HELIX_STABLE_REF_BLOCK_ALIGN;
    const size_t allocBytes = sizeof(HelixStableRefBlock) + align;
    void *raw =
        HelixFootprint_Calloc(HELIX_FOOTPRINT_RUNTIME_BUFFERS, 1U, allocBytes);
    if (UNLIKELY(raw == NULL)) {
        return NULL;
    }
    uintptr_t aligned =
        ((uintptr_t)raw + align - 1U) & ~(uintptr_t)(align - 1U);
    HelixStableRefBlock *blk = (HelixStableRefBlock *)aligned;
    for (uint32_t i = 0U; i < HELIX_STABLE_REF_SLOTS; i++) {
        atomic_init(&blk->slots[i], 0U);
    }
    // Pre-claim slot 0 before publishing the block onto the lock-free list so
    // the allocating thread owns slot 0 immediately with zero contention.
    atomic_init(&blk->claimedMask, 1ULL);
    atomic_init(&blk->activeMask, 0ULL);
    blk->rawAlloc = raw;
    blk->magic = HELIX_STABLE_REF_MAGIC;

    HelixStableRefBlock *oldHead =
        atomic_load_explicit(&reg->head, memory_order_acquire);
    for (;;) {
        atomic_store_explicit(&blk->next, oldHead, memory_order_relaxed);
        if (atomic_compare_exchange_weak_explicit(&reg->head, &oldHead, blk,
                                                  memory_order_release,
                                                  memory_order_acquire)) {
            break;
        }
    }
    atomic_fetch_add_explicit(&reg->blockCount, 1U, memory_order_relaxed);
    atomic_store_explicit(&reg->freeHint, blk, memory_order_release);
    return blk;
}

static HelixStableRefBlock *helixStableRefClaimSlot(HelixStableRefRegistry *reg,
                                                    uint32_t *outIdx) {
    HelixStableRefBlock *hint =
        atomic_load_explicit(&reg->freeHint, memory_order_acquire);
    if (hint != NULL && helixStableRefTryClaimInBlock(hint, outIdx)) {
        return hint;
    }
    for (HelixStableRefBlock *cur =
             atomic_load_explicit(&reg->head, memory_order_acquire);
         cur != NULL;
         cur = atomic_load_explicit(&cur->next, memory_order_acquire)) {
        if (cur == hint) {
            continue;
        }
        if (helixStableRefTryClaimInBlock(cur, outIdx)) {
            atomic_store_explicit(&reg->freeHint, cur, memory_order_release);
            return cur;
        }
    }
    HelixStableRefBlock *fresh = helixStableRefAllocBlockAndClaim0(reg);
    if (fresh != NULL) {
        *outIdx = 0U;
    }
    return fresh;
}

// =============================================================================
// Public C API (Standard C ABI — called directly via @extern from Scala)
// =============================================================================
NOINLINE void *scalanative_GC_stable_ref_create(void *obj) {
    if (UNLIKELY(obj == NULL)) {
        return NULL;
    }
    HelixHeap *heap = &helixHeap;
    HelixStableRefRegistry *reg = &heap->stableRefs;

    // 1. Claim an unactivated slot FIRST (`claimedMask=1, activeMask=0,
    //    slots[i]=0`) BEFORE running the load barrier so any GC/safepoint
    //    triggered inside `load_barrier_wide` sees an inactive empty slot.
    uint32_t slotIdx = 0U;
    HelixStableRefBlock *blk = helixStableRefClaimSlot(reg, &slotIdx);
    if (UNLIKELY(blk == NULL)) {
        return NULL;
    }

    // 2. Enforce the To-Space invariant before publishing into `slots[i]`.
    void *target = obj;
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                     memory_order_acquire) != 0U)) {
        target = scalanative_GC_helix_load_barrier_wide(target, NULL);
    }

    // 3. Zero-safepoint publish: bump `activeCount` (release) BEFORE writing
    //    `slots[i]` (release) and flipping `activeMask` 0 -> 1 (`seq_cst`) so
    //    any observer seeing `activeMask != 0` always sees `activeCount >= 1`.
    atomic_fetch_add_explicit(&reg->activeCount, 1U, memory_order_release);
    atomic_store_explicit(&blk->slots[slotIdx], (uintptr_t)target,
                          memory_order_release);
    atomic_fetch_or_explicit(&blk->activeMask, 1ULL << slotIdx,
                             memory_order_seq_cst);

    // 4. Defense-in-depth Yuasa SATB keep-alive if concurrent Old Mark is
    //    active and `target` originated from a weak/unmanaged source.
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_acquire) != 0U)) {
        HelixBarrier_RecordSatbUnverifiedVal(heap, target);
    }
    return (void *)&blk->slots[slotIdx];
}

NOINLINE void *scalanative_GC_stable_ref_get(void *handle) {
    HelixStableRefBlock *blk = NULL;
    uint32_t slotIdx = 0U;
    if (UNLIKELY(!HelixStableRef_DecodeHandle(handle, &blk, &slotIdx))) {
        return NULL;
    }
    uintptr_t raw =
        atomic_load_explicit(&blk->slots[slotIdx], memory_order_acquire);
    if (UNLIKELY(raw == 0U)) {
        return NULL;
    }
    void *val = (void *)raw;
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                     memory_order_acquire) != 0U)) {
        void *evac = scalanative_GC_helix_load_barrier_wide(val, NULL);
        if (evac != val) {
            // Self-heal via CAS(raw -> evac) so a concurrent `dispose()`
            // zeroing `slots[slotIdx]` is never overwritten.
            uintptr_t expected = raw;
            atomic_compare_exchange_strong_explicit(
                &blk->slots[slotIdx], &expected, (uintptr_t)evac,
                memory_order_release, memory_order_relaxed);
            val = evac;
        }
    }
    return val;
}

NOINLINE void scalanative_GC_stable_ref_dispose(void *handle) {
    HelixStableRefBlock *blk = NULL;
    uint32_t slotIdx = 0U;
    if (UNLIKELY(!HelixStableRef_DecodeHandle(handle, &blk, &slotIdx))) {
        return;
    }
    uint64_t bit = 1ULL << slotIdx;
    // 1. Single-winner idempotent deactivation (`activeMask` 1 -> 0): a racing
    //    double-dispose observes bit == 0 and exits without clearing a
    //    re-claimed slot.
    uint64_t prevActive =
        atomic_fetch_and_explicit(&blk->activeMask, ~bit, memory_order_acq_rel);
    if (UNLIKELY((prevActive & bit) == 0ULL)) {
        return;
    }
    // 2. Zero slot atomically and record Yuasa SATB pre-write keep-alive if
    //    concurrent Old Mark is active.
    uintptr_t oldVal = atomic_exchange_explicit(&blk->slots[slotIdx], 0U,
                                                memory_order_acq_rel);
    HelixHeap *heap = &helixHeap;
    if (UNLIKELY(oldVal != 0U &&
                 atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_acquire) != 0U)) {
        HelixBarrier_RecordSatbUnverifiedVal(heap, (void *)oldVal);
    }
    // 3. Release `claimedMask` 1 -> 0 strictly AFTER `slots[slotIdx]` is zeroed
    //    and SATB keep-alive has completed, then decrement `activeCount` and
    //    update non-owning `freeHint`.
    atomic_fetch_and_explicit(&blk->claimedMask, ~bit, memory_order_release);
    atomic_fetch_sub_explicit(&heap->stableRefs.activeCount, 1U,
                              memory_order_release);
    atomic_store_explicit(&heap->stableRefs.freeHint, blk,
                          memory_order_release);
}

// =============================================================================
// STW GC Root Integration (Zero Region Pinning + Full Movability)
// =============================================================================
void HelixStableRef_MarkRootsSTW(HelixHeap *heap) {
    HelixStableRefBlock *head =
        atomic_load_explicit(&heap->stableRefs.head, memory_order_acquire);
    if (LIKELY(head == NULL) ||
        atomic_load_explicit(&heap->stableRefs.activeCount,
                             memory_order_acquire) == 0U) {
        return;
    }

    HelixLocalStack oldStack;
    HelixLocalStack oldYoungStack;
    HelixSpanLocal oldSpans;
    HelixLiveBytesCache liveCache;
    HelixLocalStack_Init(&oldStack, &heap->oldMarkQueue);
    HelixLocalStack_Init(&oldYoungStack, &heap->oldMarkYoungQueue);
    HelixSpanLocal_Init(&oldSpans, heap->oldSpanRing);
    HelixLiveBytesCache_Init(&liveCache);
    OldMarkRootCtx rctx = {
        .stack = &oldStack,
        .youngStack = &oldYoungStack,
        .spans = &oldSpans,
        .liveCache = &liveCache,
    };

    for (HelixStableRefBlock *blk = head; blk != NULL;) {
        HelixStableRefBlock *next =
            atomic_load_explicit(&blk->next, memory_order_relaxed);
        if (next != NULL) {
            HelixSwar_PrefetchReadL1(next);
        }
        uint64_t mask =
            atomic_load_explicit(&blk->activeMask, memory_order_acquire);
        while (mask != 0ULL) {
            uint32_t idx = (uint32_t)HelixSwar_Ctz64(mask);
            mask = HelixSwar_ClearLowestBit64(mask);
            uintptr_t val =
                atomic_load_explicit(&blk->slots[idx], memory_order_relaxed);
            if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
                continue;
            }
            Object *obj = HelixObject_ResolveForwarded((Object *)val);
            if (obj != (Object *)val) {
                atomic_store_explicit(&blk->slots[idx], (uintptr_t)obj,
                                      memory_order_release);
            }
            helix_oldMarkRootCallback(heap, obj, &rctx);
        }
        blk = next;
    }

    HelixLiveBytesCache_Flush(heap, &liveCache);
    HelixSpanLocal_Flush(&oldSpans);
    HelixLocalStack_Flush(&oldYoungStack);
    HelixLocalStack_Flush(&oldStack);
}

void HelixStableRef_EvacuateCSetRootsSTW(HelixHeap *heap, uint8_t csetTag) {
    HelixStableRefBlock *head =
        atomic_load_explicit(&heap->stableRefs.head, memory_order_acquire);
    if (LIKELY(head == NULL) ||
        atomic_load_explicit(&heap->stableRefs.activeCount,
                             memory_order_acquire) == 0U) {
        return;
    }

    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    const bool isOldGroup = (csetTag == HELIX_CSET_OLD);
    HelixYoungPlabSet youngPlabs;
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        youngPlabs.byAge[a].cursor = 0U;
        youngPlabs.byAge[a].limit = 0U;
        youngPlabs.byAge[a].spanStart = 0U;
        youngPlabs.byAge[a].regionId = UINT32_MAX;
        youngPlabs.byAge[a].nextPlabSize = 0U;
    }
    HelixAllocBuffer oldPlab = {0U, 0U, 0U, UINT32_MAX, 0U};
    HelixAllocBuffer oldLeafPlab = {0U, 0U, 0U, UINT32_MAX, 0U};

    for (HelixStableRefBlock *blk = head; blk != NULL;) {
        HelixStableRefBlock *next =
            atomic_load_explicit(&blk->next, memory_order_relaxed);
        if (next != NULL) {
            HelixSwar_PrefetchReadL1(next);
        }
        uint64_t mask =
            atomic_load_explicit(&blk->activeMask, memory_order_acquire);
        while (mask != 0ULL) {
            uint32_t idx = (uint32_t)HelixSwar_Ctz64(mask);
            mask = HelixSwar_ClearLowestBit64(mask);
            uintptr_t val =
                atomic_load_explicit(&blk->slots[idx], memory_order_relaxed);
            if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
                continue;
            }
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            if (UNLIKELY(rIdx >= committed)) {
                continue;
            }
            uint8_t slotCSet = heap->csetTable[rIdx];
            if (slotCSet == csetTag) {
                Object *evac = helix_evacuateObjectImpl(
                    heap, (Object *)val, isOldGroup ? NULL : &youngPlabs,
                    &oldPlab, &oldLeafPlab, NULL,
                    /*inOldPhase4EvacWorker=*/isOldGroup,
                    /*verifiedObjectStart=*/true, NULL);
                if (evac != (Object *)val) {
                    atomic_store_explicit(&blk->slots[idx], (uintptr_t)evac,
                                          memory_order_release);
                }
            } else if (UNLIKELY(!isOldGroup &&
                                HelixHeap_IsYoungPinnedCSet(slotCSet))) {
                (void)HelixCollector_MarkYoungPinnedObject(heap, (Object *)val,
                                                           rIdx, NULL, true);
            } else if (UNLIKELY(!isOldGroup &&
                                slotCSet == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                HelixRegion *hr = &heap->regions[headId];
                if (!HelixRegion_HasFlagRelaxed(hr,
                                                HELIX_REGION_FLAG_LEAF_HIT)) {
                    HelixRegion_SetFlag(hr, HELIX_REGION_FLAG_LEAF_HIT);
                }
            } else if (UNLIKELY(slotCSet != HELIX_CSET_NONE)) {
                // Cross-domain CSet (e.g. preemptive Young GC during active Old
                // Group Phase 4): opportunistically heal already-forwarded
                // targets.
                Object *fwd = HelixObject_ResolveForwarded((Object *)val);
                if (fwd != (Object *)val) {
                    atomic_store_explicit(&blk->slots[idx], (uintptr_t)fwd,
                                          memory_order_release);
                }
            }
        }
        blk = next;
    }

    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        HelixHeap_RetirePlab(heap, &youngPlabs.byAge[a]);
    }
    HelixHeap_RetirePlab(heap, &oldPlab);
    HelixHeap_RetirePlab(heap, &oldLeafPlab);
    // Defense-in-depth: `HelixMutatorThread_CanUseThreadLocalGcBuffers`
    // already bypasses thread-local LVB buffers during STW (`stopThreads ==
    // true` or `state == Unmanaged`), and flushing here ensures even synthetic
    // direct STW unit-test calls never strand evacuated `StableRef` roots in
    // `currentMutatorThread`'s LVB buffers.
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        if (isOldGroup) {
            HelixBarrier_FlushMutatorOldLvb(heap, self);
        } else {
            HelixBarrier_FlushMutatorYoungLvb(heap, self);
        }
    }
}

void HelixStableRef_UpdateForwardedSTW(HelixHeap *heap, uint8_t csetTag,
                                       uint8_t pinDomainMask) {
    HelixStableRefBlock *head =
        atomic_load_explicit(&heap->stableRefs.head, memory_order_acquire);
    if (LIKELY(head == NULL) ||
        atomic_load_explicit(&heap->stableRefs.activeCount,
                             memory_order_acquire) == 0U) {
        return;
    }

    const uint32_t committed = HelixHeap_CommittedRegions(heap);
    for (HelixStableRefBlock *blk = head; blk != NULL;) {
        HelixStableRefBlock *next =
            atomic_load_explicit(&blk->next, memory_order_relaxed);
        if (next != NULL) {
            HelixSwar_PrefetchReadL1(next);
        }
        uint64_t mask =
            atomic_load_explicit(&blk->activeMask, memory_order_acquire);
        while (mask != 0ULL) {
            uint32_t idx = (uint32_t)HelixSwar_Ctz64(mask);
            mask = HelixSwar_ClearLowestBit64(mask);
            uintptr_t val =
                atomic_load_explicit(&blk->slots[idx], memory_order_relaxed);
            if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
                continue;
            }
            uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
            if (UNLIKELY(rIdx >= committed)) {
                continue;
            }
            if (UNLIKELY(csetTag == HELIX_CSET_YOUNG &&
                         HelixHeap_IsYoungPinnedCSet(heap->csetTable[rIdx]))) {
                (void)HelixCollector_MarkYoungPinnedObject(heap, (Object *)val,
                                                           rIdx, NULL, true);
                continue;
            }
            if (UNLIKELY(csetTag == HELIX_CSET_YOUNG &&
                         heap->csetTable[rIdx] ==
                             HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                HelixRegion_SetFlag(&heap->regions[headId],
                                    HELIX_REGION_FLAG_LEAF_HIT);
                continue;
            }
            uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd =
                    HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(h));
                atomic_store_explicit(&blk->slots[idx], (uintptr_t)fwd,
                                      memory_order_release);
            } else if (UNLIKELY(csetTag != HELIX_CSET_NONE &&
                                heap->csetTable[rIdx] == csetTag)) {
                // Emergency OOM abort or concurrent late CSet slot: pin the
                // region in place so it is never reclaimed while still rooted.
                HelixRegion_SetCyclePinMask(&heap->regions[rIdx],
                                            pinDomainMask);
            }
        }
        blk = next;
    }
}

void HelixStableRef_VisitRootsSTW(HelixHeap *heap, HelixStableRefRootCb onRoot,
                                  void *userCtx) {
    if (onRoot == NULL) {
        return;
    }
    HelixStableRefBlock *head =
        atomic_load_explicit(&heap->stableRefs.head, memory_order_acquire);
    if (LIKELY(head == NULL) ||
        atomic_load_explicit(&heap->stableRefs.activeCount,
                             memory_order_acquire) == 0U) {
        return;
    }

    for (HelixStableRefBlock *blk = head; blk != NULL;) {
        HelixStableRefBlock *next =
            atomic_load_explicit(&blk->next, memory_order_relaxed);
        if (next != NULL) {
            HelixSwar_PrefetchReadL1(next);
        }
        uint64_t mask =
            atomic_load_explicit(&blk->activeMask, memory_order_acquire);
        while (mask != 0ULL) {
            uint32_t idx = (uint32_t)HelixSwar_Ctz64(mask);
            mask = HelixSwar_ClearLowestBit64(mask);
            uintptr_t val =
                atomic_load_explicit(&blk->slots[idx], memory_order_relaxed);
            if (val == 0U || !HelixHeap_ContainsAddr(heap, val)) {
                continue;
            }
            Object *obj = HelixObject_ResolveForwarded((Object *)val);
            onRoot(heap, obj, userCtx);
        }
        blk = next;
    }
}

void HelixStableRef_ForEachActiveSTW(HelixHeap *heap, HelixStableRefSlotCb cb,
                                     void *userCtx) {
    if (cb == NULL) {
        return;
    }
    HelixStableRefBlock *head =
        atomic_load_explicit(&heap->stableRefs.head, memory_order_acquire);
    if (LIKELY(head == NULL) ||
        atomic_load_explicit(&heap->stableRefs.activeCount,
                             memory_order_acquire) == 0U) {
        return;
    }

    for (HelixStableRefBlock *blk = head; blk != NULL;) {
        HelixStableRefBlock *next =
            atomic_load_explicit(&blk->next, memory_order_relaxed);
        if (next != NULL) {
            HelixSwar_PrefetchReadL1(next);
        }
        uint64_t mask =
            atomic_load_explicit(&blk->activeMask, memory_order_acquire);
        while (mask != 0ULL) {
            uint32_t idx = (uint32_t)HelixSwar_Ctz64(mask);
            mask = HelixSwar_ClearLowestBit64(mask);
            uintptr_t val =
                atomic_load_explicit(&blk->slots[idx], memory_order_relaxed);
            cb((void *)&blk->slots[idx], (Object *)val, userCtx);
        }
        blk = next;
    }
}

#endif // defined(SCALANATIVE_GC_HELIX)
