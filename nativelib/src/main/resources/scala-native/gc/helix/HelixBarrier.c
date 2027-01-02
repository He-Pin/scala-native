#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixBarrier.h"
#include "HelixVerify.h"
#include "HelixCollector.h"
#include "HelixObject.h"
#include "HelixSynchronizer.h"
#include "shared/Log.h"
#include <stdlib.h>
#include <string.h>

// Single cache-line barrier state read by LLVM-generated fast paths.
HELIX_INTERNAL _Alignas(HELIX_CACHE_LINE_SIZE)
    HelixBarrierState scalanative_GC_helix_state = {0};

static inline const HelixBarrierState *helixBarrierStatePtr(void) {
    const HelixBarrierState *st = &scalanative_GC_helix_state;
#if defined(__aarch64__) && (defined(__clang__) || defined(__GNUC__)) &&       \
    !defined(__CPROVER__)
    // Anchor the struct base in one GPR so AArch64 loads multiple barrier
    // state fields via a single adrp+add plus scaled [base, #imm] offsets.
    __asm__("" : "+r"(st));
#endif
    return st;
}

void HelixBarrier_Init(HelixHeap *heap) {
    // Unsigned `(addr - heapBase) < heapSize` range filters in AOT inline
    // barriers reject `NULL (0)` and off-heap addresses iff `0 < heapBase` and
    // `[heapBase, heapBase + heapMaxBytes)` does not wrap `uintptr_t`.
    if (UNLIKELY(heap->heapBase == 0U ||
                 (heap->heapMaxBytes > 0U &&
                  UINTPTR_MAX - heap->heapBase < heap->heapMaxBytes - 1U))) {
        __builtin_trap();
    }
    scalanative_GC_helix_heap_base = heap->heapBase;
    scalanative_GC_helix_heap_size = heap->heapMaxBytes;
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    // Generated code relies on it, so a heap out of range is no option.
    if (UNLIKELY(heap->heapBase < HELIX_COMPRESSED_HEAP_MIN_ADDR ||
                 heap->heapBase + heap->heapMaxBytes >
                     ((uintptr_t)HELIX_COMPRESSED_HEAP_END_ENC
                      << HELIX_COMPRESSED_SHIFT))) {
        GC_LOG_ERROR("Helix GC: heap at %p is out of reach of zero-based "
                     "references; rebuild with GC_HELIX_ZERO_BASED_REFS=0",
                     (void *)heap->heapBase);
        _Exit(1);
    }
    scalanative_GC_helix_heap_decode_base = 0U;
    scalanative_GC_helix_static_decode_base = 0U;
#else
    scalanative_GC_helix_heap_decode_base =
        heap->heapBase -
        ((uintptr_t)HELIX_COMPRESSED_HEAP_MIN_ENC << HELIX_COMPRESSED_SHIFT);
    scalanative_GC_helix_static_decode_base =
        heap->staticBase -
        ((uintptr_t)HELIX_COMPRESSED_STATIC_TAG << HELIX_COMPRESSED_SHIFT);
#endif
    scalanative_GC_helix_cset_table = heap->csetTable;
    scalanative_GC_helix_card_table = heap->cardTable;
    scalanative_GC_helix_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> HELIX_CARD_SHIFT));
    scalanative_GC_helix_region_shift = (uint8_t)heap->regionShift;
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          0, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        HELIX_WEAK_PROC_NONE, memory_order_release);
}

void HelixBarrier_FlushMutatorSatb(HelixHeap *heap, MutatorThread *mutator) {
    if (mutator == NULL)
        return;
    if (heap == NULL || !heap->initialized || mutator->satb.count == 0U) {
        mutator->satb.count = 0U;
        atomic_store_explicit(&mutator->satbHasPending, 0U,
                              memory_order_release);
        return;
    }
    HelixWorkQueue_PushItems(&heap->satbQueue, mutator->satb.items,
                             mutator->satb.count);
    mutator->satb.count = 0U;
    atomic_store_explicit(&mutator->satbHasPending, 0U, memory_order_release);
}

void HelixBarrier_FlushSatbHandshakeSlow(HelixHeap *heap, MutatorThread *self,
                                         uint32_t reqEpoch) {
    if (self == NULL || heap == NULL || !heap->initialized)
        return;
    if (self->satb.count > 0U) {
        HelixBarrier_FlushMutatorSatb(heap, self);
        atomic_fetch_add_explicit(&heap->satbRaggedMutatorFlushes, 1ULL,
                                  memory_order_relaxed);
    } else {
        atomic_store_explicit(&self->satbHasPending, 0U, memory_order_release);
    }
    atomic_store_explicit(&self->satbAckEpoch, reqEpoch, memory_order_release);
}

void HelixBarrier_FlushAllMutatorSatb(HelixHeap *heap) {
    HelixMutatorThreads_ForEach(thread) {
        uint32_t curEpoch = atomic_load_explicit(&heap->satbHandshakeEpoch,
                                                 memory_order_acquire);
        HelixBarrier_FlushMutatorSatb(heap, thread);
        atomic_store_explicit(&thread->satbAckEpoch, curEpoch,
                              memory_order_release);
    }
}

void HelixBarrier_FlushMutatorOldLvb(HelixHeap *heap, MutatorThread *mutator) {
    if (mutator == NULL)
        return;
    if ((mutator->lvbPendingMask & HELIX_MUTATOR_PENDING_OLD_LVB) != 0U) {
        mutator->lvbPendingMask &= (uint8_t)~HELIX_MUTATOR_PENDING_OLD_LVB;
    }
    if (mutator->oldLvbBuf.count == 0U)
        return;
    if (heap == NULL || !heap->initialized) {
        mutator->oldLvbBuf.count = 0U;
        return;
    }
    size_t cnt = mutator->oldLvbBuf.count;
    mutator->oldLvbBuf.count = 0U;
    HelixWorkQueue_PushItems(&heap->oldLvbCopyQueue, mutator->oldLvbBuf.items,
                             cnt);
}

void HelixBarrier_FlushAllMutatorOldLvb(HelixHeap *heap) {
    HelixMutatorThreads_ForEach(thread) {
        HelixBarrier_FlushMutatorOldLvb(heap, thread);
    }
}

void HelixBarrier_FlushMutatorYoungLvb(HelixHeap *heap,
                                       MutatorThread *mutator) {
    if (mutator == NULL)
        return;
    if ((mutator->lvbPendingMask & HELIX_MUTATOR_PENDING_YOUNG_LVB) != 0U) {
        mutator->lvbPendingMask &= (uint8_t)~HELIX_MUTATOR_PENDING_YOUNG_LVB;
    }
    if (mutator->youngLvbBuf.count == 0U)
        return;
    if (heap == NULL || !heap->initialized) {
        mutator->youngLvbBuf.count = 0U;
        return;
    }
    size_t cnt = mutator->youngLvbBuf.count;
    mutator->youngLvbBuf.count = 0U;
    HelixWorkQueue_PushItems(&heap->youngWorkQueue, mutator->youngLvbBuf.items,
                             cnt);
}

void HelixBarrier_FlushAllMutatorYoungLvb(HelixHeap *heap) {
    HelixMutatorThreads_ForEach(thread) {
        HelixBarrier_FlushMutatorYoungLvb(heap, thread);
    }
}

static inline bool helixSatbOldAlreadyMarked(HelixHeap *heap, uintptr_t addr,
                                             uint32_t rIdx) {
    // Only pre-TAMS OLD regions outside any active CSet can short-circuit:
    // - liveBitmap is strictly monotonic 0->1 for pre-TAMS OLD regions while
    //   scalanative_GC_helix_marking_active == 1 (never cleared until next
    //   Old/Full GC cycle; liveBitmap bits are a strict subset of valid object
    //   starts in allocBitmap).
    // - Every OLD liveBitmap 0->1 transition obeys mark-before-enqueue via
    //   SetAtomicSeqCst + helixEnqueueOldSpan.
    // - csetTable[rIdx] == HELIX_CSET_NONE guarantees the object cannot be
    //   forwarded, so `addr` is already the canonical post-forwarding address.
    // Relaxed loads are sound because `addr < tams` (acquire) already proves a
    // pre-Init-Old-Mark region and returning performs zero dependent reads.
    return (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U &&
           atomic_load_explicit(&heap->regions[rIdx].state,
                                memory_order_relaxed) == HELIX_REGION_OLD &&
           atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                memory_order_relaxed) == HELIX_CSET_NONE &&
           HelixHeap_HasOldMetadata(heap) && heap->liveBitmap.words != NULL &&
           HelixBitmap_TestRelaxed(&heap->liveBitmap,
                                   HelixHeap_GranuleIndex(heap, addr));
}

static inline void HelixBarrier_EnqueueSatbValidated(HelixHeap *heap, void *ref,
                                                     uintptr_t addr,
                                                     uint32_t rIdx) {
    if (helixSatbOldAlreadyMarked(heap, addr, rIdx)) {
        return;
    }
    // If the reference points to a forwarded object, resolve to its canonical
    // post-forwarding target before any TAMS or liveBitmap filtering.
    uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)ref);
    if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
        ref =
            (void *)HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(h));
        if (!HelixHeap_ContainsPtr(heap, ref))
            return;
        addr = (uintptr_t)ref;
        rIdx = HelixHeap_RegionIndex(heap, addr);
        if (rIdx >= HelixHeap_CommittedRegions(heap) ||
            addr >= atomic_load_explicit(&heap->regions[rIdx].tams,
                                         memory_order_acquire))
            return;
        if (helixSatbOldAlreadyMarked(heap, addr, rIdx)) {
            return;
        }
    }
    MutatorThread *self = currentMutatorThread;
    if (HelixMutatorThread_CanUseThreadLocalGcBuffers(self)) {
        bool wasEmpty = (self->satb.count == 0U);
        self->satb.items[self->satb.count++] = ref;
        uint32_t reqEpoch;
        if (wasEmpty) {
            // Pure RC11 + ARMv8 Store-Buffer Dekker pair with coordinator's
            // `fetch_add(satbHandshakeEpoch, 1, seq_cst)` ->
            // `load_seq_cst(satbHasPending)` on 0->1 transitions: either
            // coordinator observes `satbHasPending == 1` OR we observe the
            // bumped epoch below and flush immediately (verified by GenMC #24).
            atomic_store_explicit(&self->satbHasPending, 1U,
                                  memory_order_seq_cst);
            reqEpoch = atomic_load_explicit(&heap->satbHandshakeEpoch,
                                            memory_order_seq_cst);
        } else {
            reqEpoch = atomic_load_explicit(&heap->satbHandshakeEpoch,
                                            memory_order_relaxed);
        }
        uint32_t ackEpoch =
            atomic_load_explicit(&self->satbAckEpoch, memory_order_relaxed);
        if (self->satb.count >= HELIX_SATB_BUFFER_CAPACITY) {
            HelixBarrier_FlushMutatorSatb(heap, self);
            if (UNLIKELY(!HelixBarrier_EpochReached(ackEpoch, reqEpoch))) {
                atomic_store_explicit(&self->satbAckEpoch, reqEpoch,
                                      memory_order_release);
                atomic_fetch_add_explicit(&heap->satbRaggedMutatorFlushes, 1ULL,
                                          memory_order_relaxed);
            }
        } else if (UNLIKELY(!HelixBarrier_EpochReached(ackEpoch, reqEpoch))) {
            HelixBarrier_FlushSatbHandshakeSlow(heap, self, reqEpoch);
        }
    } else {
        HelixWorkQueue_PushItems(&heap->satbQueue, &ref, 1);
    }
}

static inline void HelixBarrier_EnqueueSatbRef(HelixHeap *heap, void *ref) {
    if (ref == NULL || !HelixHeap_ContainsPtr(heap, ref))
        return;
    uintptr_t addr = (uintptr_t)ref;
    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    // SATB Allocate-Black: objects at or above TAMS are already live; skipping
    // them avoids reading active mutator TLAB headers/bitmaps and cuts SATB
    // queue traffic.
    if (rIdx >= HelixHeap_CommittedRegions(heap) ||
        addr >= atomic_load_explicit(&heap->regions[rIdx].tams,
                                     memory_order_acquire))
        return;
    HelixBarrier_EnqueueSatbValidated(heap, ref, addr, rIdx);
}

// =============================================================================
// Loaded Value Barrier (LVB) middle-path stub & evacuation slow path
// =============================================================================
static HELIX_LVB_SLOW_PATH NOINLINE void *
helixLoadBarrierEvacSlow(void *ref, void *slot, uint32_t cset,
                         uint32_t isWideSlot) {
#if defined(HELIX_LVB_KEEPS_REGISTERS) && defined(GC_ASSERTIONS)
    // The stubs below have to align the stack themselves.
    assert((uintptr_t)__builtin_frame_address(0) % 16U == 0U);
#endif
    HelixHeap *heap = &helixHeap;
    if (UNLIKELY(cset == HELIX_CSET_YOUNG_EAGER_LEAF)) {
        // Probed Young-Eager-LEAF span (4x Medium LEAF Super-Region or
        // Humongous LEAF): never copy or forward. Stamp span-head
        // `HELIX_REGION_FLAG_LEAF_HIT` strictly before Young weak processing
        // freezes liveness so Finish-Young STW preserves this span even if the
        // mutator immediately clears the source slot before card scan visits.
        // Only Managed mutators (which block Finish-Young STW) may stamp
        // `LEAF_HIT` here; Unmanaged pin callers handle `YOUNG_EAGER_LEAF`
        // under their Step-2 `transientPinCount` Dekker handshake.
        MutatorThread *lvbSelf = currentMutatorThread;
        if (LIKELY(
                lvbSelf != NULL &&
                atomic_load_explicit(&lvbSelf->state, memory_order_relaxed) ==
                    GC_MutatorThreadState_Managed &&
                (atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                     memory_order_acquire) &
                 HELIX_WEAK_PROC_YOUNG) == 0)) {
            uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)ref);
            if (LIKELY(rIdx < HelixHeap_CommittedRegions(heap))) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                HelixRegion *head = &heap->regions[headId];
                if (!HelixRegion_HasFlagRelaxed(head,
                                                HELIX_REGION_FLAG_LEAF_HIT)) {
                    HelixRegion_SetFlag(head, HELIX_REGION_FLAG_LEAF_HIT);
                }
            }
        }
        return ref;
    }
    if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(cset))) {
        // Probed/exact-traced pinned Young region: never copy or install a
        // forwarding word. Mark the referenced object live in
        // `youngPinLiveBitmap` (and for non-LEAF exact-traced regions, enqueue
        // onto `youngWorkQueue` on first discovery, strictly before concurrent
        // Young weak processing freezes the bitmap) so Finish-Young STW
        // preserves its pin/liveness and traces its outgoing references even if
        // the mutator immediately overwrites the source slot before workers
        // visit it. Only Managed mutators (which block Finish-Young STW) may
        // write `youngPinLiveBitmap` / `youngWorkQueue` here; Unmanaged FFI
        // pin callers must go through `helixPinObservedYoungPinnedRegion`
        // under `transientPinCount` + `CAS(3 -> 5)`.
        MutatorThread *lvbSelf = currentMutatorThread;
        if (LIKELY(
                lvbSelf != NULL &&
                atomic_load_explicit(&lvbSelf->state, memory_order_relaxed) ==
                    GC_MutatorThreadState_Managed &&
                (atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                     memory_order_acquire) &
                 HELIX_WEAK_PROC_YOUNG) == 0)) {
            uintptr_t addr = (uintptr_t)ref;
            uint32_t committed = HelixHeap_CommittedRegions(heap);
            uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
            if (LIKELY(rIdx < committed)) {
                uintptr_t rTop = atomic_load_explicit(&heap->regions[rIdx].top,
                                                      memory_order_acquire);
                if (LIKELY(addr < rTop)) {
                    Object *base =
                        (LIKELY(isWideSlot == 0U &&
                                (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U &&
                                HelixHeap_IsValidRetiredObjectStart(
                                    heap, rIdx, (Object *)addr)))
                            ? (Object *)addr
                            : HelixHeap_FindObjectContaining(heap, addr);
                    if (LIKELY(base != NULL)) {
                        uint32_t bRIdx =
                            HelixHeap_RegionIndex(heap, (uintptr_t)base);
                        if (LIKELY(bRIdx < committed &&
                                   HelixHeap_IsYoungPinnedCSet(
                                       atomic_load_explicit(
                                           (_Atomic(uint8_t) *)&heap
                                               ->csetTable[bRIdx],
                                           memory_order_acquire)))) {
                            (void)HelixCollector_MarkYoungPinnedObject(
                                heap, base, bRIdx, NULL, true);
                        }
                    }
                }
            }
        }
        return ref;
    }
    Object *result = (Object *)ref;
    if (cset == HELIX_CSET_YOUNG &&
        UNLIKELY((atomic_load_explicit(
                      (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                      memory_order_acquire) &
                  HELIX_WEAK_PROC_YOUNG) != 0)) {
        // Young evacuation already completed; resolve any installed
        // forwarding pointer without initiating new evacuations during
        // concurrent Young weak processing.
        if (HelixHeap_IsValidObjectStart(heap, (const Object *)ref)) {
            result = HelixObject_ResolveForwarded((Object *)ref);
        }
    } else if (UNLIKELY(
                   atomic_load_explicit(&heap->phase, memory_order_acquire) ==
                   HELIX_PHASE_FULL_STW)) {
        // Full STW compaction runs single-threaded on the coordinator without
        // concurrent evacuators: resolve any already-installed forwarding
        // pointer without racing against compaction PLABs or To-Space pools.
        if (HelixHeap_IsValidObjectStart(heap, (const Object *)ref)) {
            result = HelixObject_ResolveForwarded((Object *)ref);
        }
    } else {
        MutatorThread *self = currentMutatorThread;
        bool canUseBufs = HelixMutatorThread_CanUseThreadLocalGcBuffers(self);
        HelixYoungPlabSet *youngPlabs =
            canUseBufs ? &self->youngCopyPlabs : NULL;
        HelixAllocBuffer *oldPlab = canUseBufs ? &self->oldCopyPlab : NULL;
        HelixAllocBuffer *oldLeafPlab =
            canUseBufs ? &self->oldLeafCopyPlab : NULL;
        result = HelixCollector_EvacuateObjectVerifiedEx(
            heap, (Object *)ref, youngPlabs, oldPlab, oldLeafPlab);
    }

    // Self-heal heap slot if it still points to the stale From-Space address.
    if (result != (Object *)ref && slot != NULL &&
        HelixHeap_ContainsPtr(heap, slot)) {
        HELIX_RACE_POINT(heap);
        bool casWon = HelixSlot_CasStrong(
            slot, isWideSlot, (uintptr_t)ref, (uintptr_t)result,
            memory_order_release, memory_order_relaxed);
        // If a mutator LVB self-healed a non-Young slot by promoting a
        // HELIX_CSET_YOUNG target into HELIX_REGION_OLD during an active Old
        // GC, mark `oldDeltaCards` so Phase 4.3 visits the new Old->Old edge
        // even if the card was carried over as `HELIX_CARD_YOUNG_ONLY (2)`.
        if (UNLIKELY(casWon && cset == HELIX_CSET_YOUNG &&
                     atomic_load_explicit(&heap->oldGcActive,
                                          memory_order_acquire) &&
                     HelixHeap_ContainsPtr(heap, result))) {
            uint32_t resRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)result);
            if (atomic_load_explicit(&heap->regions[resRIdx].state,
                                     memory_order_relaxed) ==
                HELIX_REGION_OLD) {
                uint32_t slotRIdx =
                    HelixHeap_RegionIndex(heap, (uintptr_t)slot);
                HelixRegionState slotSt =
                    (HelixRegionState)atomic_load_explicit(
                        &heap->regions[slotRIdx].state, memory_order_relaxed);
                if (slotSt != HELIX_REGION_YOUNG &&
                    slotSt != HELIX_REGION_YOUNG_SURVIVOR) {
                    size_t sc = HelixHeap_CardIndex(heap, (uintptr_t)slot);
                    HelixHeap_MarkOldDeltaCard(heap, sc);
                }
            }
        }
    }

    return (void *)result;
}

#ifdef HELIX_LVB_KEEPS_REGISTERS

static_assert(offsetof(HelixBarrierState, csetTable) % sizeof(void *) == 0,
              "The stubs load the table with one move");

// Called for every reference that is loaded while objects are moved, and
// almost always returns it unchanged. So the check changes no register but
// %rax and %r11, and only a reference into the collection set pays for saving
// the others. The callers rely on it, see `HELIX_LVB_KEEPS_REGISTERS`.
//
// The stubs are written in assembly because Clang < 17 restores %rax, and
// with it the wrong result, in functions of that calling convention.
#ifdef __GCC_HAVE_DWARF2_CFI_ASM
#define HELIX_CFI(directive) directive "\n\t"
#else
#define HELIX_CFI(directive)
#endif
#define HELIX_PUSH(reg)                                                        \
    "pushq %%" reg "\n\t" HELIX_CFI(".cfi_adjust_cfa_offset 8")
#define HELIX_POP(reg)                                                         \
    "popq %%" reg "\n\t" HELIX_CFI(".cfi_adjust_cfa_offset -8")

// clang-format off
#define HELIX_DEFINE_LOAD_BARRIER(name, isWideSlot)                            \
    HELIX_LOAD_BARRIER __attribute__((naked, aligned(32))) NOINLINE void *     \
    name(void *ref, void *slot) {                                              \
        __asm__("movq %%rdi, %%rax\n\t"                                        \
                "subq %c[state]+%c[heapBase](%%rip), %%rax\n\t"                \
                "cmpq %c[state]+%c[heapSize](%%rip), %%rax\n\t"                \
                "jae 1f\n\t"                                                   \
                "movq %%rcx, %%r11\n\t"                                        \
                "movzbl %c[state]+%c[regionShift](%%rip), %%ecx\n\t"           \
                "shrq %%cl, %%rax\n\t"                                         \
                "movq %%r11, %%rcx\n\t"                                        \
                "movq %c[state]+%c[csetTable](%%rip), %%r11\n\t"               \
                "movzbl (%%r11,%%rax), %%eax\n\t"                              \
                "testl %%eax, %%eax\n\t"                                       \
                "jne 2f\n\t"                                                   \
                "1:\n\t"                                                       \
                "movq %%rdi, %%rax\n\t"                                        \
                "retq\n\t"                                                     \
                /* A frame of its own keeps the caller in the frame chain. */  \
                /* With %r11, eight registers keep the stack aligned.      */  \
                "2:\n\t" HELIX_PUSH("rbp") HELIX_CFI(".cfi_rel_offset %%rbp, 0") \
                "movq %%rsp, %%rbp\n\t"                                        \
                HELIX_PUSH("r11") HELIX_PUSH("rcx") HELIX_PUSH("rdx")          \
                HELIX_PUSH("rsi") HELIX_PUSH("rdi") HELIX_PUSH("r8")           \
                HELIX_PUSH("r9") HELIX_PUSH("r10")                             \
                "movl %%eax, %%edx\n\t"                                        \
                "movl %[wide], %%ecx\n\t"                                      \
                "callq %c[evacuate]\n\t"                                       \
                HELIX_POP("r10") HELIX_POP("r9") HELIX_POP("r8")               \
                HELIX_POP("rdi") HELIX_POP("rsi") HELIX_POP("rdx")             \
                HELIX_POP("rcx") HELIX_POP("r11") HELIX_POP("rbp")             \
                HELIX_CFI(".cfi_restore %%rbp")                                \
                "retq"                                                         \
                :                                                              \
                : [state] "i"(&scalanative_GC_helix_state),                    \
                  [heapBase] "i"(offsetof(HelixBarrierState, heapBase)),       \
                  [heapSize] "i"(offsetof(HelixBarrierState, heapSize)),       \
                  [regionShift] "i"(offsetof(HelixBarrierState, regionShift)), \
                  [csetTable] "i"(offsetof(HelixBarrierState, csetTable)),     \
                  [evacuate] "i"(helixLoadBarrierEvacSlow),                    \
                  [wide] "i"(isWideSlot));                                     \
    }
// clang-format on

HELIX_DEFINE_LOAD_BARRIER(scalanative_GC_helix_load_barrier, 0)
HELIX_DEFINE_LOAD_BARRIER(scalanative_GC_helix_load_barrier_wide, 1)

#else // !HELIX_LVB_KEEPS_REGISTERS

HELIX_LOAD_BARRIER HELIX_LOAD_BARRIER_INLINE void *
scalanative_GC_helix_load_barrier(void *ref, void *slot) {
    const HelixBarrierState *st = helixBarrierStatePtr();
    uintptr_t off = (uintptr_t)ref - st->heapBase;
    // Lowering already elides LVBs for NULL, static constants, and off-heap
    // types, so callers reaching this slow path almost always hold a live heap
    // reference. Mark out-of-heap UNLIKELY so non-CSet heap references fall
    // straight through to `ret` with zero taken branches.
    if (UNLIKELY(off >= st->heapSize)) {
        return ref;
    }
    size_t regionIdx = off >> st->regionShift;
    // csetTable is mutated strictly inside STW before safepoint release, so
    // relaxed loads are sound and avoid per-call ARM64 ldaprb barriers.
    uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->csetTable[regionIdx], memory_order_relaxed);
    if (LIKELY(cset == HELIX_CSET_NONE)) {
        return ref;
    }
    return helixLoadBarrierEvacSlow(ref, slot, cset, false);
}

HELIX_LOAD_BARRIER HELIX_LOAD_BARRIER_INLINE void *
scalanative_GC_helix_load_barrier_wide(void *ref, void *slot) {
    const HelixBarrierState *st = helixBarrierStatePtr();
    uintptr_t off = (uintptr_t)ref - st->heapBase;
    if (UNLIKELY(off >= st->heapSize)) {
        return ref;
    }
    size_t regionIdx = off >> st->regionShift;
    uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->csetTable[regionIdx], memory_order_relaxed);
    if (LIKELY(cset == HELIX_CSET_NONE)) {
        return ref;
    }
    return helixLoadBarrierEvacSlow(ref, slot, cset, true);
}

#endif // HELIX_LVB_KEEPS_REGISTERS

HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_load_barrier_fast(void *ref, void *slot) {
    const HelixBarrierState *st = helixBarrierStatePtr();
    if (UNLIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&st->evacActive,
                                      memory_order_relaxed) != 0)) {
        uintptr_t off = (uintptr_t)ref - st->heapBase;
        if (UNLIKELY(off < st->heapSize)) {
            size_t rIdx = off >> st->regionShift;
            uint8_t cset = atomic_load_explicit(
                (_Atomic(uint8_t) *)&st->csetTable[rIdx], memory_order_relaxed);
            if (UNLIKELY(cset != HELIX_CSET_NONE)) {
                return helixLoadBarrierEvacSlow(ref, slot, cset, 0U);
            }
        }
    }
    return ref;
}

HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_load_barrier_wide_fast(void *ref, void *slot) {
    const HelixBarrierState *st = helixBarrierStatePtr();
    if (UNLIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&st->evacActive,
                                      memory_order_relaxed) != 0)) {
        uintptr_t off = (uintptr_t)ref - st->heapBase;
        if (UNLIKELY(off < st->heapSize)) {
            size_t rIdx = off >> st->regionShift;
            uint8_t cset = atomic_load_explicit(
                (_Atomic(uint8_t) *)&st->csetTable[rIdx], memory_order_relaxed);
            if (UNLIKELY(cset != HELIX_CSET_NONE)) {
                return helixLoadBarrierEvacSlow(ref, slot, cset, 1U);
            }
        }
    }
    return ref;
}

// =============================================================================
// SATB Pre-Write Barrier & WeakReference.get() Keep-Alive
// =============================================================================
void HelixBarrier_RecordSatbUnverifiedVal(HelixHeap *heap, void *oldVal) {
    if (oldVal != NULL && HelixHeap_ContainsPtr(heap, oldVal)) {
        uintptr_t addr = (uintptr_t)oldVal;
        uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
        if (rIdx >= HelixHeap_CommittedRegions(heap) ||
            addr >= atomic_load_explicit(&heap->regions[rIdx].tams,
                                         memory_order_acquire)) {
            return;
        }
        if (helixSatbOldAlreadyMarked(heap, addr, rIdx)) {
            return;
        }
        if (HelixHeap_IsValidRetiredObjectStart(heap, rIdx,
                                                (const Object *)oldVal)) {
            HelixBarrier_EnqueueSatbValidated(heap, oldVal, addr, rIdx);
        }
    }
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_barrier(void *slot) {
    HelixHeap *heap = &helixHeap;
    if (slot == NULL)
        return;
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) == 0) {
        return;
    }
    void *oldVal = (void *)HelixSlot_Load(slot, false, memory_order_relaxed);
    HelixBarrier_RecordSatbUnverifiedVal(heap, oldVal);
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_fast(void *slot) {
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_relaxed) != 0)) {
        scalanative_GC_helix_satb_barrier(slot);
    }
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_barrier_wide(void *slot) {
    HelixHeap *heap = &helixHeap;
    if (slot == NULL)
        return;
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) == 0) {
        return;
    }
    void *oldVal = (void *)atomic_load_explicit((_Atomic(uintptr_t) *)slot,
                                                memory_order_relaxed);
    HelixBarrier_RecordSatbUnverifiedVal(heap, oldVal);
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_wide_fast(void *slot) {
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_relaxed) != 0)) {
        scalanative_GC_helix_satb_barrier_wide(slot);
    }
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_card_fast(void *slot) {
    const HelixBarrierState *st = helixBarrierStatePtr();
    uintptr_t off = (uintptr_t)slot - st->heapBase;
    if (LIKELY(off < st->heapSize)) {
        size_t cardIdx = off >> HELIX_CARD_SHIFT;
        atomic_store_explicit((_Atomic(uint8_t) *)&st->cardTable[cardIdx], 1,
                              memory_order_relaxed);
    }
}

// Compact 1-call cold-block compressed reference load + LVB helper: replaces
// ~60-90 bytes of inline compressed decode + null/static/offheap branch +
// `load_barrier_fast` inside one-shot initializers (`<clinit>`, module ctors,
// `$lzyINIT*`, `$lzycompute`), throw blocks, and `$helix_cold$` outlined tails.
HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_load_ref_compressed_cold(void *slot) {
    uintptr_t val = HelixSlot_Load(slot, false, memory_order_relaxed);
    if (val == 0U) {
        return NULL;
    }
    const HelixBarrierState *st = helixBarrierStatePtr();
    if (UNLIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&st->evacActive,
                                      memory_order_relaxed) != 0)) {
        uintptr_t off = val - st->heapBase;
        if (UNLIKELY(off < st->heapSize)) {
            size_t rIdx = off >> st->regionShift;
            uint8_t cset = atomic_load_explicit(
                (_Atomic(uint8_t) *)&st->csetTable[rIdx], memory_order_relaxed);
            if (UNLIKELY(cset != HELIX_CSET_NONE)) {
                return helixLoadBarrierEvacSlow((void *)val, slot, cset, 0U);
            }
        }
    }
    return (void *)val;
}

// Compact 1-call cold-block SATB + compressed encode/store + card-mark helper:
// replaces ~90-130 bytes of inline SATB check + compressed encode + store +
// biased card mark on cold non-null reference stores.
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_store_ref_compressed_cold(void *slot, void *val) {
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_relaxed) != 0)) {
        scalanative_GC_helix_satb_barrier(slot);
    }
    HelixSlot_Store(slot, false, (uintptr_t)val, memory_order_relaxed);
    if (val != NULL) {
        const HelixBarrierState *st = helixBarrierStatePtr();
        uintptr_t off = (uintptr_t)slot - st->heapBase;
        if (LIKELY(off < st->heapSize)) {
            size_t cardIdx = off >> HELIX_CARD_SHIFT;
            atomic_store_explicit((_Atomic(uint8_t) *)&st->cardTable[cardIdx],
                                  1, memory_order_relaxed);
        }
    }
}

NOINLINE void scalanative_GC_helix_satb_keep_alive(void *ref) {
    HelixHeap *heap = &helixHeap;
    if (ref == NULL)
        return;
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) != 0) {
        HelixBarrier_EnqueueSatbRef(heap, ref);
    }
}

// =============================================================================
// Concurrent WeakReference Barriers (deferred clearing during weak-ref window)
// Prevents resurrection of unmarked/unforwarded dying referents while Young or
// Old weak reference queues are being drained concurrently outside STW.
// =============================================================================
HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_weak_ref_get(void *referentSlot) {
    if (referentSlot == NULL)
        return NULL;
    HelixHeap *heap = &helixHeap;
    uintptr_t val = HelixSlot_Load(referentSlot, false, memory_order_acquire);
    if (val == 0 || !HelixHeap_ContainsAddr(heap, val)) {
        return (void *)val;
    }

    uint8_t wflags = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        memory_order_acquire);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
    if (UNLIKELY(rIdx >= committed)) {
        return (void *)val;
    }

    if (UNLIKELY((wflags & HELIX_WEAK_PROC_YOUNG) != 0)) {
        uint8_t yCSet = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_acquire);
        if (yCSet == HELIX_CSET_YOUNG) {
            uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
            if (HelixObject_IsForwardedWord(h)) {
                Object *fwd = HelixObject_ForwardedAddr(h);
                if (HelixSlot_CasStrong(referentSlot, false, val,
                                        (uintptr_t)fwd, memory_order_release,
                                        memory_order_relaxed)) {
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)referentSlot,
                                                sizeof(HelixRef_t));
                }
                val = (uintptr_t)fwd;
                if (!HelixHeap_ContainsAddr(heap, val))
                    return (void *)val;
                committed = HelixHeap_CommittedRegions(heap);
                rIdx = HelixHeap_RegionIndex(heap, val);
                if (UNLIKELY(rIdx >= committed))
                    return (void *)val;
            } else if (!HelixRegion_IsPinnedForDomain(&heap->regions[rIdx],
                                                      HELIX_CYCLE_PIN_YOUNG)) {
                // Dying Young referent: clear atomically and refuse
                // resurrection.
                if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                    HelixCollector_SignalWeakRefsCollected(heap);
                }
                return NULL;
            }
        } else if (UNLIKELY(yCSet == HELIX_CSET_YOUNG_EAGER_LEAF)) {
            uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
            uint32_t span = HelixHeap_SpanLength(heap, headId);
            if (!HelixHeap_IsYoungEagerSpanAlive(heap, headId, span,
                                                 memory_order_acquire)) {
                if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                    HelixCollector_SignalWeakRefsCollected(heap);
                }
                return NULL;
            }
        } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(yCSet))) {
            if (!HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) &&
                !HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                  HelixHeap_GranuleIndex(heap, val))) {
                if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                    HelixCollector_SignalWeakRefsCollected(heap);
                }
                return NULL;
            }
        }
    }

    if (UNLIKELY((wflags & HELIX_WEAK_PROC_OLD) != 0)) {
        Object *resolved = (Object *)val;
        if (UNLIKELY(atomic_load_explicit(
                         (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                         memory_order_acquire) != HELIX_CSET_NONE)) {
            resolved = HelixObject_ResolveForwarded(resolved);
        }
        if (!HelixCollector_IsObjectLiveAfterOldMark(heap, resolved)) {
            // Dying Old referent: clear atomically and refuse resurrection.
            if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                    memory_order_release,
                                    memory_order_relaxed)) {
                atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                      memory_order_release);
                HelixCollector_SignalWeakRefsCollected(heap);
            }
            return NULL;
        }
        if (resolved != (Object *)val) {
            if (HelixSlot_CasStrong(referentSlot, false, val,
                                    (uintptr_t)resolved, memory_order_release,
                                    memory_order_relaxed)) {
                HelixBarrier_MarkCardsRange(heap, (uintptr_t)referentSlot,
                                            sizeof(HelixRef_t));
            }
            val = (uintptr_t)resolved;
            if (!HelixHeap_ContainsAddr(heap, val))
                return (void *)val;
            committed = HelixHeap_CommittedRegions(heap);
            rIdx = HelixHeap_RegionIndex(heap, val);
            if (UNLIKELY(rIdx >= committed))
                return (void *)val;
        }
    }

    if (UNLIKELY(
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) != HELIX_CSET_NONE)) {
        void *resolved =
            scalanative_GC_helix_load_barrier((void *)val, referentSlot);
        val = (uintptr_t)resolved;
    }

    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_acquire) != 0) &&
        val != 0) {
        HelixBarrier_EnqueueSatbRef(heap, (void *)val);
    }
    return (void *)val;
}

HELIX_LVB_SLOW_PATH NOINLINE bool
scalanative_GC_helix_weak_ref_refers_to(void *referentSlot, void *expectedObj) {
    if (referentSlot == NULL)
        return expectedObj == NULL;
    HelixHeap *heap = &helixHeap;
    uintptr_t val = HelixSlot_Load(referentSlot, false, memory_order_acquire);
    if (val == 0)
        return expectedObj == NULL;
    if (!HelixHeap_ContainsAddr(heap, val))
        return (void *)val == expectedObj;

    uint8_t wflags = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        memory_order_acquire);
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t rIdx = HelixHeap_RegionIndex(heap, val);
    if (UNLIKELY(rIdx >= committed)) {
        return (void *)val == expectedObj;
    }

    if (UNLIKELY((wflags & HELIX_WEAK_PROC_YOUNG) != 0)) {
        uint8_t yCSet = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_acquire);
        if (yCSet == HELIX_CSET_YOUNG) {
            uintptr_t h = HelixObject_LoadHeaderAcquire((Object *)val);
            if (HelixObject_IsForwardedWord(h)) {
                val = (uintptr_t)HelixObject_ForwardedAddr(h);
                if (!HelixHeap_ContainsAddr(heap, val))
                    return (void *)val == expectedObj;
                committed = HelixHeap_CommittedRegions(heap);
                rIdx = HelixHeap_RegionIndex(heap, val);
                if (UNLIKELY(rIdx >= committed))
                    return (void *)val == expectedObj;
            } else if (!HelixRegion_IsPinnedForDomain(&heap->regions[rIdx],
                                                      HELIX_CYCLE_PIN_YOUNG)) {
                if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                    HelixCollector_SignalWeakRefsCollected(heap);
                }
                return expectedObj == NULL;
            }
        } else if (UNLIKELY(yCSet == HELIX_CSET_YOUNG_EAGER_LEAF)) {
            uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
            uint32_t span = HelixHeap_SpanLength(heap, headId);
            if (!HelixHeap_IsYoungEagerSpanAlive(heap, headId, span,
                                                 memory_order_acquire)) {
                if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                    HelixCollector_SignalWeakRefsCollected(heap);
                }
                return expectedObj == NULL;
            }
        } else if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(yCSet))) {
            if (!HelixHeap_IsYoungPinnedPreservedAndLatch(heap, rIdx) &&
                !HelixBitmap_Test(&heap->youngPinLiveBitmap,
                                  HelixHeap_GranuleIndex(heap, val))) {
                if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                        memory_order_release,
                                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                    HelixCollector_SignalWeakRefsCollected(heap);
                }
                return expectedObj == NULL;
            }
        }
    }

    if (UNLIKELY((wflags & HELIX_WEAK_PROC_OLD) != 0)) {
        Object *resolved = (Object *)val;
        if (UNLIKELY(atomic_load_explicit(
                         (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                         memory_order_acquire) != HELIX_CSET_NONE)) {
            resolved = HelixObject_ResolveForwarded(resolved);
        }
        if (!HelixCollector_IsObjectLiveAfterOldMark(heap, resolved)) {
            if (HelixSlot_CasStrong(referentSlot, false, val, 0,
                                    memory_order_release,
                                    memory_order_relaxed)) {
                atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                      memory_order_release);
                HelixCollector_SignalWeakRefsCollected(heap);
            }
            return expectedObj == NULL;
        }
        val = (uintptr_t)resolved;
        if (!HelixHeap_ContainsAddr(heap, val))
            return (void *)val == expectedObj;
        committed = HelixHeap_CommittedRegions(heap);
        rIdx = HelixHeap_RegionIndex(heap, val);
        if (UNLIKELY(rIdx >= committed))
            return (void *)val == expectedObj;
    }

    // Resolve any forwarding pointer WITHOUT evacuating or keeping referent
    // strongly alive (JDK 16+ Reference.refersTo semantics). Only inspect the
    // object header when its region is in an active CSet so we never race with
    // non-atomic `Object_SetRtti` on freshly allocated non-CSet Young objects.
    Object *cur = (Object *)val;
    if (UNLIKELY(
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) != HELIX_CSET_NONE)) {
        cur = HelixObject_ResolveForwarded(cur);
    }
    Object *exp = (Object *)expectedObj;
    if (exp != NULL && HelixHeap_ContainsPtr(heap, exp)) {
        uint32_t expR = HelixHeap_RegionIndex(heap, (uintptr_t)exp);
        if (expR < committed &&
            UNLIKELY(atomic_load_explicit(
                         (_Atomic(uint8_t) *)&heap->csetTable[expR],
                         memory_order_acquire) != HELIX_CSET_NONE)) {
            exp = HelixObject_ResolveForwarded(exp);
        }
    }
    return cur == exp;
}

// =============================================================================
// Zero-Pinning Header Identity Hash Code (stored in lockWord bits 3..31)
// =============================================================================
#ifdef USES_LOCKWORD
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, uint32_t, helixHashRngState, 0);
#define helixHashRngState SN_THREAD_LOCAL(helixHashRngState)
#endif

NOINLINE int32_t scalanative_GC_helix_identity_hash_code(void *obj) {
    if (obj == NULL)
        return 0;
    HelixHeap *heap = &helixHeap;
    if (!HelixHeap_ContainsPtr(heap, obj)) {
        // Static / off-heap object (e.g., .rodata String literal): never moves
        // and may reside in read-only memory, so compute address hash directly.
        uint64_t a = (uint64_t)(uintptr_t)obj;
        return (int32_t)(a ^ (a >> 32));
    }

    // If object resides in an active evacuation CSet, evacuate/resolve to
    // To-Space first so the identity hash installs on the canonical live copy.
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                     memory_order_acquire) != 0)) {
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
        if (UNLIKELY(atomic_load_explicit(
                         (_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                         memory_order_acquire) != HELIX_CSET_NONE)) {
            obj = scalanative_GC_helix_load_barrier(obj, NULL);
        }
    }

#ifdef USES_LOCKWORD
    Object *o = (Object *)obj;
    _Atomic(uint32_t) *lwSlot = (_Atomic(uint32_t) *)&o->header.lockWord;
    uint32_t lw = atomic_load_explicit(lwSlot, memory_order_acquire);
    if ((lw & 0x3U) != 0x3U) {
        uint32_t existing = lw >> 3;
        if (existing != 0U) {
            return (int32_t)existing;
        }
    }

    // Fast Marsaglia xorshift32 per-thread PRNG producing a 29-bit non-zero
    // identity hash without pinning the object or its region.
    uint32_t x = helixHashRngState;
    if (UNLIKELY(x == 0U)) {
        uint64_t seed = (uint64_t)((uintptr_t)obj ^ (uintptr_t)&x);
        x = (uint32_t)(seed ^ (seed >> 32)) | 1U;
    }
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    helixHashRngState = x;
    uint32_t h = x & 0x1FFFFFFFU;
    if (UNLIKELY(h == 0U))
        h = 1U;

    uint32_t syncSpins = 0U;
    for (;;) {
        uintptr_t hdr = HelixObject_LoadHeaderAcquire(o);
        if (UNLIKELY(HelixObject_IsForwardedWord(hdr))) {
            o = HelixObject_ResolveForwarded(o);
            lwSlot = (_Atomic(uint32_t) *)&o->header.lockWord;
            continue;
        }
        lw = atomic_load_explicit(lwSlot, memory_order_acquire);
        if (UNLIKELY(lw == HELIX_LOCKWORD_EVAC_SYNC)) {
            if (++syncSpins < 256U) {
                Helix_CpuPause();
            } else {
                Helix_MicroYield();
            }
            continue;
        }
        if (UNLIKELY((lw & 0x3U) == 0x3U)) {
            o = HelixObject_ResolveForwarded(o);
            lwSlot = (_Atomic(uint32_t) *)&o->header.lockWord;
            continue;
        }
        uint32_t existing = lw >> 3;
        if (existing != 0U) {
            return (int32_t)existing;
        }
        uint32_t desired = (lw & LOCK_WORD_STATE_MASK) | (h << 3);
        if (atomic_compare_exchange_weak_explicit(lwSlot, &lw, desired,
                                                  memory_order_acq_rel,
                                                  memory_order_acquire)) {
            return (int32_t)h;
        }
    }
#else
    scalanative_GC_helix_pin(obj);
    uint64_t a = (uint64_t)(uintptr_t)obj;
    return (int32_t)(a ^ (a >> 32));
#endif
}

// Relocation-invariant, zero-pin hash for interior field pointers (e.g.
// Scala 3 `LazyVals.getMonitor(bitMap, fieldId)`, where `bitMap` is a
// `classFieldRawPtr` pointing into an object's bitmap field or static module
// data). Resolves the containing object base via
// `HelixHeap_FindObjectContaining`, delegates to the object's zero-pin header
// identity hash (following active CSet forwarding to To-Space), and mixes in
// the invariant byte offset so distinct fields hash independently without
// permanently pinning the object or its region.
NOINLINE int32_t scalanative_GC_helix_interior_identity_hash_code(void *ptr) {
    if (ptr == NULL) {
        return 0;
    }
    HelixHeap *heap = &helixHeap;
    if (!HelixHeap_ContainsPtr(heap, ptr)) {
        uint64_t a = (uint64_t)(uintptr_t)ptr;
        return (int32_t)(a ^ (a >> 32));
    }
    Object *base = HelixHeap_FindObjectContaining(heap, (uintptr_t)ptr);
    if (UNLIKELY(base == NULL)) {
        uint64_t a = (uint64_t)(uintptr_t)ptr;
        return (int32_t)(a ^ (a >> 32));
    }
    size_t fieldOff = (size_t)((uintptr_t)ptr - (uintptr_t)base);
    int32_t baseHash = scalanative_GC_helix_identity_hash_code((void *)base);
    uint32_t mixed = (uint32_t)baseHash ^ ((uint32_t)fieldOff * 0x9e3779b9U);
    return (int32_t)mixed;
}

// =============================================================================
// Object & Region Pinning (for identityHashCode, Array.at, Monitor, FFI, etc.)
// =============================================================================
// Shared Dekker response when `pin` / `pin_raw_ptr` / `pin_scoped` (which may
// execute on Unmanaged FFI threads concurrently with Finish-Young / Reclaim-
// Young STW) observes `HelixHeap_IsYoungPinnedCSet(csetAfter)`:
//  - For `LEAF` regions: marks `base` live in `youngPinLiveBitmap` so Finish-
//    Young preserves `base`'s pin while still pruning other dead pins.
//  - For non-`LEAF` exact-traced regions: linearizes via `CAS(csetTable[rIdx]:
//    YOUNG_PINNED -> YOUNG_PINNED_LATCHED, seq_cst)` STRICTLY BEFORE setting
//    `youngPinLiveBitmap` (NEVER pushes onto `youngWorkQueue` and NEVER writes
//    `r->cyclePinned`). If CAS succeeds (or `csetTable` is already `LATCHED`),
//    Finish-Young `atomic_exchange(NONE, seq_cst)` is guaranteed to observe
//    `LATCHED` and rescue `r` to fixpoint even if `unpin_scoped` drops
//    `transientPinCount` back to 0 before Finish-Young reads it; if CAS
//    observes `HELIX_CSET_NONE`, Finish-Young already disarmed `r`, so we skip
//    `youngPinLiveBitmap` cleanly (preventing an untraced `BIT_Y` bit from
//    surviving into exact-pruned `allocBitmap` without rescuing its children —
//    verified by GenMC Kernel #42).
static inline void helixPinObservedYoungPinnedRegion(HelixHeap *heap,
                                                     uint32_t rIdx,
                                                     HelixRegion *r,
                                                     Object *base,
                                                     uint8_t csetAfter) {
#ifdef GC_ASSERTIONS
    assert(rIdx == HelixHeap_RegionIndex(heap, (uintptr_t)base));
    {
        uintptr_t rBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
        uintptr_t rTop = atomic_load_explicit(&r->top, memory_order_acquire);
        assert((uintptr_t)base >= rBase && (uintptr_t)base < rTop);
    }
#endif
    if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
#ifdef GC_ASSERTIONS
        assert(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY));
#endif
        HelixBitmap_SetAtomic(&heap->youngPinLiveBitmap,
                              HelixHeap_GranuleIndex(heap, (uintptr_t)base));
        return;
    }
    if (csetAfter == HELIX_CSET_YOUNG_PINNED) {
        uint8_t exp = HELIX_CSET_YOUNG_PINNED;
        if (atomic_compare_exchange_strong_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[rIdx], &exp,
                HELIX_CSET_YOUNG_PINNED_LATCHED, memory_order_seq_cst,
                memory_order_seq_cst)) {
            csetAfter = HELIX_CSET_YOUNG_PINNED_LATCHED;
        } else {
            csetAfter = exp;
        }
    }
    if (csetAfter == HELIX_CSET_YOUNG_PINNED_LATCHED) {
#ifdef GC_ASSERTIONS
        assert(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY));
#endif
        HelixBitmap_SetAtomic(&heap->youngPinLiveBitmap,
                              HelixHeap_GranuleIndex(heap, (uintptr_t)base));
    }
}

// Reader-side exclusion for Unmanaged FFI `pin` / `pin_raw_ptr` / `pin_scoped`
// calls against Full STW compaction (`collectFullSTWLocked` holds
// `HELIX_FULL_STW_PIN_GATE_WRITER`). Managed mutators never call these helpers
// (zero fast-path overhead) because Managed state already blocks Full STW at
// `HelixSynchronizer_AcquireBlocking`.
static inline void helixEnterFullStwPinGateRead(HelixHeap *heap) {
    uint32_t cur =
        atomic_load_explicit(&heap->fullStwPinGate, memory_order_acquire);
    for (;;) {
        if (UNLIKELY((cur & HELIX_FULL_STW_PIN_GATE_WRITER) != 0U)) {
            Helix_CpuPause();
            cur = atomic_load_explicit(&heap->fullStwPinGate,
                                       memory_order_acquire);
            continue;
        }
        if (LIKELY(atomic_compare_exchange_strong_explicit(
                &heap->fullStwPinGate, &cur, cur + 1U, memory_order_acq_rel,
                memory_order_acquire))) {
            return;
        }
    }
}

static inline void helixExitFullStwPinGateRead(HelixHeap *heap) {
    atomic_fetch_sub_explicit(&heap->fullStwPinGate, 1U, memory_order_release);
}

typedef enum HelixPinStep1Result {
    HELIX_PIN_STEP1_UNCHANGED = 0,
    HELIX_PIN_STEP1_FORWARDED = 1,
    HELIX_PIN_STEP1_STW_RETRY = 2
} HelixPinStep1Result;

// Step-1 CSet evacuation helper shared by `scalanative_GC_helix_pin_raw_ptr`
// and `scalanative_GC_pin_scoped`. For Managed callers (which block STW),
// invokes the LVB directly; for Unmanaged / foreign callers, brackets the LVB
// in a strict RC11/ARMv8 `seq_cst` Dekker handshake (`unmanagedEvacInFlight++`
// -> `load(HelixSynchronizer_stopThreads)`) paired with Finish-Young /
// Finish-Group STW (`store(stopThreads=true)` ->
// `HelixHeap_WaitUnmanagedEvacQuiesceSTW`) so From-Space is never reclaimed
// while an Unmanaged copy is between `TryInstallForwarding` and global queue
// publication. Never spins while `HELIX_FULL_STW_PIN_GATE_WRITER` is set (zero
// Full-STW deadlock).
static inline HelixPinStep1Result helixPinStep1Evac(HelixHeap *heap,
                                                    Object *base,
                                                    bool isManaged,
                                                    Object **outForwarded) {
    if (LIKELY(isManaged)) {
        if (UNLIKELY(atomic_load_explicit(&heap->phase, memory_order_acquire) ==
                     HELIX_PHASE_FULL_STW)) {
            uintptr_t fHdr = HelixObject_LoadHeaderAcquire(base);
            if (HelixObject_IsForwardedWord(fHdr)) {
                *outForwarded = HelixObject_ResolveForwarded(
                    HelixObject_ForwardedAddr(fHdr));
                return HELIX_PIN_STEP1_FORWARDED;
            }
            return HELIX_PIN_STEP1_UNCHANGED;
        }
        Object *evac = (Object *)scalanative_GC_helix_load_barrier_wide(
            (void *)base, NULL);
        if (evac != base) {
            *outForwarded = evac;
            return HELIX_PIN_STEP1_FORWARDED;
        }
        return HELIX_PIN_STEP1_UNCHANGED;
    }

    atomic_fetch_add_explicit(&heap->unmanagedEvacInFlight, 1U,
                              memory_order_seq_cst);
    bool stwActive = atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                          memory_order_seq_cst);
    bool fullStw = (atomic_load_explicit(&heap->phase, memory_order_acquire) ==
                    HELIX_PHASE_FULL_STW);
    if (LIKELY(!stwActive && !fullStw)) {
        Object *evac = (Object *)scalanative_GC_helix_load_barrier_wide(
            (void *)base, NULL);
        atomic_fetch_sub_explicit(&heap->unmanagedEvacInFlight, 1U,
                                  memory_order_release);
        if (evac != base) {
            *outForwarded = evac;
            return HELIX_PIN_STEP1_FORWARDED;
        }
        return HELIX_PIN_STEP1_UNCHANGED;
    }
    // Inspect `base`'s forwarding header BEFORE releasing
    // `unmanagedEvacInFlight` so Finish-Young / Finish-Group STW cannot reclaim
    // From-Space while `base` is being read.
    uintptr_t fHdr = HelixObject_LoadHeaderAcquire(base);
    Object *fwd = NULL;
    if (HelixObject_IsForwardedWord(fHdr)) {
        fwd = HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(fHdr));
    }
    atomic_fetch_sub_explicit(&heap->unmanagedEvacInFlight, 1U,
                              memory_order_release);
    if (fwd != NULL) {
        *outForwarded = fwd;
        return HELIX_PIN_STEP1_FORWARDED;
    }
    if (stwActive && !fullStw &&
        (atomic_load_explicit(&heap->fullStwPinGate, memory_order_acquire) &
         HELIX_FULL_STW_PIN_GATE_WRITER) == 0U) {
        return HELIX_PIN_STEP1_STW_RETRY;
    }
    return HELIX_PIN_STEP1_UNCHANGED;
}

HELIX_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_helix_pin(void *obj) {
    HelixHeap *heap = &helixHeap;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return;
    }
    MutatorThread *self = currentMutatorThread;
    bool isManaged = (self != NULL && atomic_load_explicit(
                                          &self->state, memory_order_relaxed) ==
                                          GC_MutatorThreadState_Managed);
    if (UNLIKELY(!isManaged)) {
        helixEnterFullStwPinGateRead(heap);
    }
    // Resolve if already forwarded (defensive: callers normally hold To-Space
    // ref, while void return contract requires pinning `target` in-place if not
    // yet copied so callers retaining `obj` never observe a reclaimed region).
    Object *target = HelixHeap_FindObjectContaining(heap, (uintptr_t)obj);
    if (target == NULL) {
        if (UNLIKELY(!isManaged)) {
            helixExitFullStwPinGateRead(heap);
        }
        return;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)target);
    if (UNLIKELY(rIdx >= committed)) {
        if (UNLIKELY(!isManaged)) {
            helixExitFullStwPinGateRead(heap);
        }
        return;
    }
    bool wasInCSet =
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                             memory_order_acquire) != HELIX_CSET_NONE;
    if (wasInCSet) {
        target = HelixObject_ResolveForwarded(target);
        if (!HelixHeap_ContainsPtr(heap, target)) {
            if (UNLIKELY(!isManaged)) {
                helixExitFullStwPinGateRead(heap);
            }
            return;
        }
        rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)target);
        if (UNLIKELY(rIdx >= HelixHeap_CommittedRegions(heap))) {
            if (UNLIKELY(!isManaged)) {
                helixExitFullStwPinGateRead(heap);
            }
            return;
        }
    }
    HelixRegion *r = &heap->regions[rIdx];
    size_t granule = HelixHeap_GranuleIndex(heap, (uintptr_t)target);
    // O(1) read-only fast path for Managed mutators re-pinning an already
    // permanently-pinned object outside any active CSet: `Managed` blocks all
    // STWs until this thread returns, and acquire loads on `pinBitmap` +
    // `permanentPinCount > 0` synchronize-with the first pinner's
    // `PIN_BITMAP_DIRTY` + `SetAtomic(acq_rel)` without any atomic RMW or
    // `seq_cst` fence.
    if (LIKELY(!wasInCSet && isManaged) &&
        HelixBitmap_Test(&heap->pinBitmap, granule) &&
        atomic_load_explicit(&r->permanentPinCount, memory_order_acquire) >
            0U) {
        return;
    }
    // Dekker `seq_cst` guard (`AddTransientPin` -> `csetTable` load) closes the
    // TOCTOU window against concurrent Init-Young / Init-Group-g CSet arming
    // (including duplicate racing callers where `SetAtomic(pinBitmap)` returns
    // false before `permanentPinCount` is incremented). Stamp PIN_BITMAP_DIRTY
    // BEFORE `pinBitmap` so ClearRegionMetadata never observes a set pin bit
    // with PIN_BITMAP_DIRTY clear.
    HelixRegion_AddTransientPin(r);
    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
    if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
        HelixHeap_RecordPermanentPin(heap, r, true);
    }
    atomic_thread_fence(memory_order_seq_cst);
    uint8_t csetAfter = atomic_load_explicit(
        (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_seq_cst);
    if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(csetAfter))) {
        // Object is actively being pinned while its Young region is in a
        // Pin-Probe / Exact-Trace cycle: linearize CAS-latch on non-LEAF
        // regions strictly before marking `youngPinLiveBitmap` BEFORE
        // releasing `transientPinCount`.
        helixPinObservedYoungPinnedRegion(heap, rIdx, r, target, csetAfter);
        atomic_thread_fence(memory_order_seq_cst);
    } else if (UNLIKELY(csetAfter == HELIX_CSET_YOUNG_EAGER_LEAF)) {
        uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
        HelixRegion_SetFlag(&heap->regions[headId], HELIX_REGION_FLAG_LEAF_HIT);
        atomic_thread_fence(memory_order_seq_cst);
    }
    HelixRegion_ReleaseTransientPin(r);

    // Linearize on `target->header` whenever `rIdx` was or became armed in an
    // active CSet, preventing RC11/ARMv8 Store-Buffering lost-pin races against
    // `TryInstallForwarding` -> `helix_propagateRacingPin` with zero extra
    // fences on the GC worker evacuation fast path.
    // Trade-off: we intentionally do NOT decrement `rIdx`'s `permanentPinCount`
    // or clear `pinBitmap[granule]` on this rare race. Because `rIdx` was in an
    // active CSet, either `rIdx` is reclaimed at Finish-Young/Finish-Group
    // (clearing metadata) or survives and has its `permanentPinCount`
    // recomputed from `pinBitmap & liveBitmap` at the next Old Final-Mark /
    // Full STW (`helix_recomputeRegionPermanentPinsSTW`); avoiding an
    // out-of-STW decrement prevents races against concurrent pinners and
    // metadata resets.
    if (UNLIKELY(!HelixHeap_IsYoungPinnedCSet(csetAfter) &&
                 csetAfter != HELIX_CSET_YOUNG_EAGER_LEAF &&
                 (wasInCSet || csetAfter != HELIX_CSET_NONE))) {
        Object *fwd = HelixObject_SynchronizePinHeader(target);
        if (fwd != target && HelixHeap_ContainsPtr(heap, fwd)) {
            fwd = HelixObject_ResolveForwarded(fwd);
            uint32_t fwdIdx = HelixHeap_RegionIndex(heap, (uintptr_t)fwd);
            if (LIKELY(fwdIdx < HelixHeap_CommittedRegions(heap))) {
                size_t fwdGranule =
                    HelixHeap_GranuleIndex(heap, (uintptr_t)fwd);
                HelixRegion_SetFlag(&heap->regions[fwdIdx],
                                    HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
                if (HelixBitmap_SetAtomic(&heap->pinBitmap, fwdGranule)) {
                    HelixHeap_RecordPermanentPin(heap, &heap->regions[fwdIdx],
                                                 true);
                }
            }
        }
    }
    if (UNLIKELY(!isManaged)) {
        helixExitFullStwPinGateRead(heap);
    }
}

// Race-free permanent pin for raw heap pointers escaping into off-heap C or
// OS kernel memory (e.g., `epoll_event.data`, `kevent.udata`, native structs).
// Evacuates out of any active CSet first so the returned address (preserving
// any interior byte offset) is guaranteed non-CSet and permanently pinned
// before the caller writes it into off-heap memory.
//
// Trade-off (correctness floor): once a raw managed address is stored into
// arbitrary off-heap memory, the GC cannot observe when that off-heap slot is
// overwritten or freed, so conservative permanent pinning until the object dies
// (reclaimed at Old Final-Mark `helix_recomputeRegionPermanentPinsSTW` or Full
// STW) is mandatory to prevent dangling pointers. High-frequency runtime/FFI
// paths with bounded lifetimes (e.g. `Deflater`/`Inflater` `z_stream` buffers)
// must NOT write raw heap pointers to off-heap structs from Scala; instead use
// `GC.pinScoped`/`GC.unpinScoped` across a C-boundary helper or a movable
// `StableRef` handle.
NOINLINE void *scalanative_GC_helix_pin_raw_ptr(void *ptr) {
    HelixHeap *heap = &helixHeap;
    if (ptr == NULL || !HelixHeap_ContainsPtr(heap, ptr)) {
        return ptr;
    }
    MutatorThread *self = currentMutatorThread;
    bool isManaged = (self != NULL && atomic_load_explicit(
                                          &self->state, memory_order_relaxed) ==
                                          GC_MutatorThreadState_Managed);
    if (UNLIKELY(!isManaged)) {
        helixEnterFullStwPinGateRead(heap);
    }

    // O(1) zero-atomic fast path strictly for Managed callers pinning
    // Humongous slabs (`HUMONGOUS_START` / `HUMONGOUS_CONT`): Managed
    // execution blocks Init-Young and Finish-Young STWs so `csetTable[fastIdx]`
    // cannot transition concurrently, and Humongous slabs never relocate in
    // Young, Old Group, or Full-STW compaction. When `YOUNG_EAGER` probing is
    // currently armed (`HELIX_CSET_YOUNG_EAGER_LEAF`), stamp `head->LEAF_HIT`
    // before returning without polluting `pinBitmap` / `permanentPinCount` on
    // pooled Humongous slabs. Unmanaged (`!isManaged`) callers MUST NOT take
    // this fast path: they fall through to `FindObjectContaining` -> `head`
    // `transientPinCount` + `seq_cst` `csetTable` Dekker handshake below so
    // they cannot race Init-Young arming or Finish-Young reclamation (and
    // tenured non-`YOUNG_EAGER` slabs still skip `pinBitmap` /
    // `permanentPinCount`).
    uint32_t fastIdx = HelixHeap_RegionIndex(heap, (uintptr_t)ptr);
    if (LIKELY(isManaged && fastIdx < HelixHeap_CommittedRegions(heap))) {
        HelixRegionState fastSt = (HelixRegionState)atomic_load_explicit(
            &heap->regions[fastIdx].state, memory_order_acquire);
        if (UNLIKELY(fastSt == HELIX_REGION_HUMONGOUS_START ||
                     fastSt == HELIX_REGION_HUMONGOUS_CONT)) {
            uint8_t fastCSet = atomic_load_explicit(
                (_Atomic(uint8_t) *)&heap->csetTable[fastIdx],
                memory_order_acquire);
            if (UNLIKELY(fastCSet == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, fastIdx);
                if (LIKELY(headId < HelixHeap_CommittedRegions(heap)) &&
                    !HelixRegion_HasFlagRelaxed(&heap->regions[headId],
                                                HELIX_REGION_FLAG_LEAF_HIT)) {
                    HelixRegion_SetFlag(&heap->regions[headId],
                                        HELIX_REGION_FLAG_LEAF_HIT);
                }
            }
            return ptr;
        }
    }

    void *cur = ptr;
    void *ret = ptr;
    for (;;) {
        Object *base = HelixHeap_FindObjectContaining(heap, (uintptr_t)cur);
        if (base == NULL) {
            ret = cur;
            break;
        }
        size_t interiorOff = (size_t)((uintptr_t)cur - (uintptr_t)base);
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)base);
        if (UNLIKELY(rIdx >= HelixHeap_CommittedRegions(heap))) {
            ret = cur;
            break;
        }

        // 1. If `base` resides in an evacuable CSet (`YOUNG` or `OLD`),
        //    evacuate it to To-Space FIRST so we never publish a From-Space
        //    address into off-heap memory. Non-moving probe tags
        //    (`YOUNG_PINNED`, `YOUNG_PINNED_LATCHED`, `YOUNG_EAGER_LEAF`) MUST
        //    bypass Step 1 and go directly into Step 2's `transientPinCount` +
        //    `seq_cst` Dekker handshake (`helixPinObservedYoungPinnedRegion`).
        uint8_t csetBefore = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_acquire);
        bool triedStep1Evac =
            (csetBefore == HELIX_CSET_YOUNG || csetBefore == HELIX_CSET_OLD);
        if (UNLIKELY(triedStep1Evac)) {
            Object *fwd = NULL;
            HelixPinStep1Result step1Res =
                helixPinStep1Evac(heap, base, isManaged, &fwd);
            if (step1Res == HELIX_PIN_STEP1_FORWARDED) {
                cur = (void *)((uint8_t *)fwd + interiorOff);
                continue;
            }
            if (step1Res == HELIX_PIN_STEP1_STW_RETRY) {
                Helix_CpuPause();
                continue;
            }
        }

        // 1b. Zero-Dekker fast path for Managed mutators pinning an object
        //     outside any active CSet (`csetBefore == HELIX_CSET_NONE`):
        //     - Already-pinned hit: zero atomic RMWs, zero `seq_cst` fences,
        //       zero cache-line bounce across cores.
        //     - First-time Managed pin: stamps `PIN_BITMAP_DIRTY` (skipping the
        //       atomic OR if already set) + `pinBitmap` + `permanentPinCount`
        //       without acquiring/releasing `transientPinCount` or issuing a
        //       `seq_cst` fence. Sound because `self->state == Managed`
        //       prevents ANY STW (Init-Young / Init-Group / Final-Mark /
        //       Full-STW) from arming `csetTable[rIdx]` or clearing
        //       `pinBitmap` / `permanentPinCount` until `self` reaches a
        //       safepoint, whose release-acquire handshake establishes
        //       happens-before to the STW. Unmanaged / foreign callers (or
        //       active CSet retries) fall through to the Dekker `seq_cst`
        //       `transientPinCount` path below.
        HelixRegion *r = &heap->regions[rIdx];
        size_t granule = HelixHeap_GranuleIndex(heap, (uintptr_t)base);
        if (LIKELY(csetBefore == HELIX_CSET_NONE && isManaged)) {
            if (LIKELY(HelixBitmap_Test(&heap->pinBitmap, granule) &&
                       atomic_load_explicit(&r->permanentPinCount,
                                            memory_order_acquire) > 0U)) {
                return (void *)((uint8_t *)base + interiorOff);
            }
            if (!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY)) {
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
            }
            if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
                HelixHeap_RecordPermanentPin(heap, r, true);
            }
            return (void *)((uint8_t *)base + interiorOff);
        }

        // 2. Acquire transient pin BEFORE Dekker seq_cst re-check of
        //    `csetTable[rIdx]`, pairing with Init-Young / Init-Group STW
        //    (`csetTable = CSET (seq_cst) -> load(transientPinCount ||
        //    permanentPinCount, seq_cst)`). Never stamp `pinBitmap` or
        //    `PIN_BITMAP_DIRTY` until non-CSet residence is confirmed so a
        //    concurrent-CSet retry never self-sabotages Step 1 evacuation.
        HelixRegion_AddTransientPin(r);
        HelixRegionState postPinSt = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_seq_cst);
        if (UNLIKELY(HelixRegion_IsInactiveState(postPinSt))) {
            HelixRegion_ReleaseTransientPin(r);
            ret = cur;
            break;
        }
        uint8_t csetAfter = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_seq_cst);
        if (LIKELY(csetAfter == HELIX_CSET_NONE ||
                   HelixHeap_IsYoungPinnedCSet(csetAfter) ||
                   csetAfter == HELIX_CSET_YOUNG_EAGER_LEAF)) {
            if (csetAfter == HELIX_CSET_NONE &&
                (postPinSt == HELIX_REGION_HUMONGOUS_START ||
                 postPinSt == HELIX_REGION_HUMONGOUS_CONT) &&
                !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER)) {
                // Tenured non-`YOUNG_EAGER` Old Humongous slab: never enters
                // any evacuable CSet or Full-STW relocation; avoid polluting
                // `pinBitmap` / `permanentPinCount` on pooled Humongous slabs.
                HelixRegion_ReleaseTransientPin(r);
                ret = (void *)((uint8_t *)base + interiorOff);
                break;
            }
            if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(csetAfter))) {
                helixPinObservedYoungPinnedRegion(heap, rIdx, r, base,
                                                  csetAfter);
            } else if (UNLIKELY(csetAfter == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                if (LIKELY(headId < HelixHeap_CommittedRegions(heap))) {
                    HelixRegion_SetFlag(&heap->regions[headId],
                                        HELIX_REGION_FLAG_LEAF_HIT);
                }
            }
            HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
            if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
                HelixHeap_RecordPermanentPin(heap, r, true);
            }
            // Ensure `permanentPinCount` (and `youngPinLiveBitmap` /
            // `LEAF_HIT` on probed Young / `YOUNG_EAGER` spans) is globally
            // visible before releasing `transientPinCount` so Init-STW /
            // Finish-Young observes >= 1 live pin or `LEAF_HIT`.
            atomic_thread_fence(memory_order_seq_cst);
            HelixRegion_ReleaseTransientPin(r);
            ret = (void *)((uint8_t *)base + interiorOff);
            break;
        }

        // 3. `rIdx` is armed in an active CSet: release transient pin without
        //    polluting `pinBitmap`, follow forwarding if copied, or retry
        //    Step 1 to evacuate cleanly to To-Space.
        uintptr_t hdr = HelixObject_LoadHeaderAcquire(base);
        if (HelixObject_IsForwardedWord(hdr)) {
            HelixRegion_ReleaseTransientPin(r);
            Object *fwd =
                HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(hdr));
            cur = (void *)((uint8_t *)fwd + interiorOff);
            continue;
        }
        if (!triedStep1Evac) {
            HelixRegion_ReleaseTransientPin(r);
            continue;
        }
        // `triedStep1Evac == true`, Step 1 LVB already returned `base`
        // unchanged (evacAbort quiesced, or `base` is intrinsic/already
        // permanently pinned), and `base` is not forwarded: promote to
        // permanent pin while still holding `transientPinCount`, then release
        // `transientPinCount`.
        HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
        if (HelixBitmap_SetAtomic(&heap->pinBitmap, granule)) {
            HelixHeap_RecordPermanentPin(heap, r, true);
        }
        atomic_thread_fence(memory_order_seq_cst);
        HelixRegion_ReleaseTransientPin(r);
        ret = (void *)((uint8_t *)base + interiorOff);
        break;
    }
    if (UNLIKELY(!isManaged)) {
        helixExitFullStwPinGateRead(heap);
    }
    return ret;
}

// Standard C ABI (called directly via @extern from Scala `GC.pinScoped` /
// `GC.unpinScoped`): must NOT use `HELIX_BARRIER_SLOW_PATH` (`preserve_most`).
NOINLINE void *scalanative_GC_pin_scoped(void *obj) {
    HelixHeap *heap = &helixHeap;
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return obj;
    }

    MutatorThread *self = currentMutatorThread;
    bool isManaged = (self != NULL && atomic_load_explicit(
                                          &self->state, memory_order_relaxed) ==
                                          GC_MutatorThreadState_Managed);
    if (UNLIKELY(!isManaged)) {
        helixEnterFullStwPinGateRead(heap);
    }

    void *cur = obj;
    void *ret = obj;
    for (;;) {
        Object *base = HelixHeap_FindObjectContaining(heap, (uintptr_t)cur);
        if (base == NULL) {
            ret = cur;
            break;
        }
        size_t interiorOff = (size_t)((uintptr_t)cur - (uintptr_t)base);
        uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)base);
        if (UNLIKELY(rIdx >= HelixHeap_CommittedRegions(heap))) {
            ret = cur;
            break;
        }

        // 1. If `base` resides in an evacuable CSet (`YOUNG` or `OLD`),
        //    evacuate it cleanly into To-Space FIRST so we never lock a
        //    From-Space CSet region when evacuation can succeed. Non-moving
        //    probe tags (`YOUNG_PINNED`, `YOUNG_PINNED_LATCHED`,
        //    `YOUNG_EAGER_LEAF`) go directly to Step 2's Dekker handshake.
        uint8_t csetBefore = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_acquire);
        bool triedStep1Evac =
            (csetBefore == HELIX_CSET_YOUNG || csetBefore == HELIX_CSET_OLD);
        if (UNLIKELY(triedStep1Evac)) {
            Object *fwd = NULL;
            HelixPinStep1Result step1Res =
                helixPinStep1Evac(heap, base, isManaged, &fwd);
            if (step1Res == HELIX_PIN_STEP1_FORWARDED) {
                cur = (void *)((uint8_t *)fwd + interiorOff);
                continue;
            }
            if (step1Res == HELIX_PIN_STEP1_STW_RETRY) {
                Helix_CpuPause();
                continue;
            }
        }

        // 2. Dekker seq_cst publish: increment `transientPinCount` BEFORE
        //    re-checking `csetTable[rIdx]` (`seq_cst`), pairing with Init-Young
        //    and Init-Group-g STW arming `csetTable[i] = CSET (seq_cst)` ->
        //    loading `transientPinCount (seq_cst)`.
        HelixRegion *r = &heap->regions[rIdx];
        HelixRegion_AddTransientPin(r);
        uint8_t csetAfter = atomic_load_explicit(
            (_Atomic(uint8_t) *)&heap->csetTable[rIdx], memory_order_seq_cst);
        if (LIKELY(csetAfter == HELIX_CSET_NONE ||
                   HelixHeap_IsYoungPinnedCSet(csetAfter) ||
                   csetAfter == HELIX_CSET_YOUNG_EAGER_LEAF)) {
            if (UNLIKELY(HelixHeap_IsYoungPinnedCSet(csetAfter))) {
                helixPinObservedYoungPinnedRegion(heap, rIdx, r, base,
                                                  csetAfter);
                atomic_thread_fence(memory_order_seq_cst);
            } else if (UNLIKELY(csetAfter == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                uint32_t headId = HelixHeap_SpanHeadId(heap, rIdx);
                HelixRegion_SetFlag(&heap->regions[headId],
                                    HELIX_REGION_FLAG_LEAF_HIT);
            }
            if (UNLIKELY(!atomic_load_explicit(
                    &heap->youngLeafSegregationActive, memory_order_relaxed))) {
                HelixRegionState rSt = (HelixRegionState)atomic_load_explicit(
                    &r->state, memory_order_acquire);
                if (rSt == HELIX_REGION_YOUNG ||
                    rSt == HELIX_REGION_YOUNG_SURVIVOR) {
                    atomic_store_explicit(&heap->youngLeafSegregationActive,
                                          true, memory_order_release);
                }
            }
            ret = (void *)((uint8_t *)base + interiorOff);
            break;
        }

        // 3. `rIdx` is armed in an active CSet: check whether `base` was
        //    forwarded concurrently.
        uintptr_t hdr = HelixObject_LoadHeaderAcquire(base);
        if (HelixObject_IsForwardedWord(hdr)) {
            HelixRegion_ReleaseTransientPin(r);
            Object *fwd =
                HelixObject_ResolveForwarded(HelixObject_ForwardedAddr(hdr));
            cur = (void *)((uint8_t *)fwd + interiorOff);
            continue;
        }

        // 4. If Step 1 did not run (NONE or probe CSet raced with STW arming
        //    an evacuable CSet), release our transient pin and retry Step 1 to
        //    evacuate cleanly to To-Space.
        if (!triedStep1Evac) {
            HelixRegion_ReleaseTransientPin(r);
            continue;
        }

        // 5. `triedStep1Evac == true`, Step 1 LVB already returned `base`
        // unchanged
        //    (meaning evacAbort quiesced, or `base` is intrinsic/permanently
        //    pinned), and `base` is not forwarded: keeping `transientPinCount`
        //    on `r` guarantees `base` cannot move or be reclaimed until
        //    `scalanative_GC_unpin_scoped`.
        ret = (void *)((uint8_t *)base + interiorOff);
        break;
    }
    if (UNLIKELY(!isManaged)) {
        helixExitFullStwPinGateRead(heap);
    }
    return ret;
}

NOINLINE void scalanative_GC_unpin_scoped(void *pinnedObj) {
    HelixHeap *heap = &helixHeap;
    if (pinnedObj == NULL || !HelixHeap_ContainsPtr(heap, pinnedObj)) {
        return;
    }
    uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)pinnedObj);
    if (UNLIKELY(rIdx >= HelixHeap_CommittedRegions(heap))) {
        return;
    }
    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (UNLIKELY(st == HELIX_REGION_HUMONGOUS_CONT ||
                 HelixRegion_IsSuperCont(r))) {
        Object *base =
            HelixHeap_FindObjectContaining(heap, (uintptr_t)pinnedObj);
        if (base != NULL && HelixHeap_ContainsPtr(heap, base)) {
            rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)base);
            if (rIdx >= HelixHeap_CommittedRegions(heap)) {
                return;
            }
            r = &heap->regions[rIdx];
        }
    }
    bool released = HelixRegion_ReleaseTransientPin(r);
    assert(released);
    (void)released;
}

// =============================================================================
// Barrier-aware Reference Array Copy & Object Clone
// =============================================================================
static NOINLINE void helixArraycopyRefsSlow(HelixHeap *heap, void *dst,
                                            void *src, size_t count,
                                            bool evacActive, bool marking,
                                            bool *outYielded) {
    HelixAtomicRef_t *dstSlots = (HelixAtomicRef_t *)dst;
    HelixAtomicRef_t *srcSlots = (HelixAtomicRef_t *)src;
    const HelixBarrierState *st = &scalanative_GC_helix_state;

    // Handle overlapping ranges identically to memmove, polling stopThreads
    // every 1024 elements so multi-million-element Object[] copies never
    // inflate STW TTSP past 1 ms. Both `dst` and `src` stay live on our stack
    // (conservative stack scan pins their regions across any safepoint yield).
    if ((uintptr_t)dst < (uintptr_t)src) {
        size_t chunkStart = 0U;
        for (size_t i = 0; i < count; i++) {
            if (UNLIKELY(i > 0U && (i & 1023U) == 0U &&
                         atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_relaxed))) {
                if (i > chunkStart) {
                    HelixBarrier_MarkCardsRange(
                        heap, (uintptr_t)&dstSlots[chunkStart],
                        (i - chunkStart) * sizeof(HelixRef_t));
                    chunkStart = i;
                }
                if (outYielded != NULL) {
                    *outYielded = true;
                }
                scalanative_GC_yield();
                evacActive =
                    atomic_load_explicit((_Atomic(uint8_t) *)&st->evacActive,
                                         memory_order_acquire) != 0;
                marking =
                    atomic_load_explicit((_Atomic(uint8_t) *)&st->markingActive,
                                         memory_order_acquire) != 0;
            }
            void *val = (void *)HelixSlot_Load((void *)&srcSlots[i], false,
                                               memory_order_relaxed);
            if (evacActive && val != NULL && HelixHeap_ContainsPtr(heap, val)) {
                val = scalanative_GC_helix_load_barrier(val,
                                                        (void *)&srcSlots[i]);
            }
            if (marking) {
                scalanative_GC_helix_satb_barrier((void *)&dstSlots[i]);
            }
            HelixSlot_Store((void *)&dstSlots[i], false, (uintptr_t)val,
                            memory_order_relaxed);
        }
        if (count > chunkStart) {
            HelixBarrier_MarkCardsRange(heap, (uintptr_t)&dstSlots[chunkStart],
                                        (count - chunkStart) *
                                            sizeof(HelixRef_t));
        }
    } else {
        size_t chunkEnd = count;
        for (size_t i = count; i > 0; i--) {
            if (UNLIKELY((i & 1023U) == 0U && i < count &&
                         atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_relaxed))) {
                if (chunkEnd > i) {
                    HelixBarrier_MarkCardsRange(heap, (uintptr_t)&dstSlots[i],
                                                (chunkEnd - i) *
                                                    sizeof(HelixRef_t));
                    chunkEnd = i;
                }
                if (outYielded != NULL) {
                    *outYielded = true;
                }
                scalanative_GC_yield();
                evacActive =
                    atomic_load_explicit((_Atomic(uint8_t) *)&st->evacActive,
                                         memory_order_acquire) != 0;
                marking =
                    atomic_load_explicit((_Atomic(uint8_t) *)&st->markingActive,
                                         memory_order_acquire) != 0;
            }
            size_t idx = i - 1;
            void *val = (void *)HelixSlot_Load((void *)&srcSlots[idx], false,
                                               memory_order_relaxed);
            if (evacActive && val != NULL && HelixHeap_ContainsPtr(heap, val)) {
                val = scalanative_GC_helix_load_barrier(val,
                                                        (void *)&srcSlots[idx]);
            }
            if (marking) {
                scalanative_GC_helix_satb_barrier((void *)&dstSlots[idx]);
            }
            HelixSlot_Store((void *)&dstSlots[idx], false, (uintptr_t)val,
                            memory_order_relaxed);
        }
        if (chunkEnd > 0U) {
            HelixBarrier_MarkCardsRange(heap, (uintptr_t)&dstSlots[0],
                                        chunkEnd * sizeof(HelixRef_t));
        }
    }
}

static HELIX_BARRIER_SLOW_PATH NOINLINE void
helixArraycopyRefsLarge(void *dst, void *src, size_t count, bool *outYielded) {
    if (LIKELY(count <= 4096U)) {
        memmove(dst, src, count * sizeof(HelixRef_t));
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)dst,
                                    count * sizeof(HelixRef_t));
        return;
    }
    const HelixBarrierState *st = &scalanative_GC_helix_state;
    HelixRef_t *d = (HelixRef_t *)dst;
    const HelixRef_t *s = (const HelixRef_t *)src;
    if ((uintptr_t)dst < (uintptr_t)src) {
        size_t pos = 0U;
        while (pos < count) {
            size_t n = count - pos;
            if (n > 4096U)
                n = 4096U;
            memmove(&d[pos], &s[pos], n * sizeof(HelixRef_t));
            HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&d[pos],
                                        n * sizeof(HelixRef_t));
            pos += n;
            if (pos < count &&
                UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_relaxed))) {
                if (outYielded != NULL) {
                    *outYielded = true;
                }
                scalanative_GC_yield();
                uint8_t ev = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&st->evacActive, memory_order_acquire);
                uint8_t mk =
                    atomic_load_explicit((_Atomic(uint8_t) *)&st->markingActive,
                                         memory_order_acquire);
                if (UNLIKELY((ev | mk) != 0U)) {
                    helixArraycopyRefsSlow(&helixHeap, &d[pos], (void *)&s[pos],
                                           count - pos, ev != 0U, mk != 0U,
                                           outYielded);
                    return;
                }
            }
        }
    } else {
        size_t rem = count;
        while (rem > 0U) {
            size_t n = rem > 4096U ? 4096U : rem;
            size_t pos = rem - n;
            memmove(&d[pos], &s[pos], n * sizeof(HelixRef_t));
            HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&d[pos],
                                        n * sizeof(HelixRef_t));
            rem = pos;
            if (rem > 0U &&
                UNLIKELY(atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                              memory_order_relaxed))) {
                if (outYielded != NULL) {
                    *outYielded = true;
                }
                scalanative_GC_yield();
                uint8_t ev = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&st->evacActive, memory_order_acquire);
                uint8_t mk =
                    atomic_load_explicit((_Atomic(uint8_t) *)&st->markingActive,
                                         memory_order_acquire);
                if (UNLIKELY((ev | mk) != 0U)) {
                    helixArraycopyRefsSlow(&helixHeap, &d[0], (void *)&s[0],
                                           rem, ev != 0U, mk != 0U, outYielded);
                    return;
                }
            }
        }
    }
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
HelixBarrier_CopyRefsFreshSlowYield(void *dst, void *src, size_t count,
                                    uint8_t evacActive, bool *outYielded) {
    if (UNLIKELY(evacActive != 0)) {
        // Fresh dst is zeroed & >= TAMS (never needs SATB); only evacuate CSet
        // pointers from src and mark destination cards if dst is humongous.
        helixArraycopyRefsSlow(&helixHeap, dst, src, count, true, false,
                               outYielded);
        return;
    }
    helixArraycopyRefsLarge(dst, src, count, outYielded);
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
HelixBarrier_CopyRefsFreshSlow(void *dst, void *src, size_t count,
                               uint8_t evacActive) {
    HelixBarrier_CopyRefsFreshSlowYield(dst, src, count, evacActive, NULL);
}

void scalanative_GC_helix_arraycopy_refs(void *dst, void *src, size_t count) {
    if (count == 0 || dst == src)
        return;
    const HelixBarrierState *st = &scalanative_GC_helix_state;
    // evacActive & markingActive are armed strictly inside STW before safepoint
    // release, so relaxed loads avoid per-call ARM64 ldaprb barriers.
    uint8_t evacActive = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->evacActive, memory_order_relaxed);
    uint8_t marking = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->markingActive, memory_order_relaxed);

    // Fast path: when neither evacuation nor SATB marking is active, no
    // safepoint can occur inside this C helper; copy small arrays inline using
    // only the hot barrier-state cache line and defer larger copies to the
    // cold preserve_most SIMD memmove helper.
    if (LIKELY((evacActive | marking) == 0)) {
        if (LIKELY(count <= 8)) {
            HelixRef_t *d = (HelixRef_t *)dst;
            const HelixRef_t *s = (const HelixRef_t *)src;
            if (LIKELY(d < s || d >= s + count)) {
                size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll(disable) vectorize(disable)
#endif
                do {
                    d[i] = s[i];
                    i++;
                } while (i < count);
            } else {
                size_t i = count;
#if defined(__clang__)
#pragma clang loop unroll(disable) vectorize(disable)
#endif
                do {
                    i--;
                    d[i] = s[i];
                } while (i > 0);
            }
            uintptr_t startAddr = (uintptr_t)dst;
            uintptr_t off = startAddr - st->heapBase;
            if (LIKELY(off < st->heapSize)) {
                uint8_t *cards = st->cardTable;
                size_t startCard = off >> HELIX_CARD_SHIFT;
                uintptr_t endOff = off + count * sizeof(HelixRef_t) - 1U;
                size_t endCard = endOff >> HELIX_CARD_SHIFT;
                atomic_store_explicit((_Atomic(uint8_t) *)&cards[startCard], 1,
                                      memory_order_relaxed);
                if (UNLIKELY(endCard != startCard && endOff < st->heapSize)) {
                    atomic_store_explicit((_Atomic(uint8_t) *)&cards[endCard],
                                          1, memory_order_relaxed);
                }
            }
            return;
        }
        helixArraycopyRefsLarge(dst, src, count, NULL);
        return;
    }

    helixArraycopyRefsSlow(&helixHeap, dst, src, count, evacActive != 0,
                           marking != 0, NULL);
}

NOINLINE void scalanative_GC_helix_clone_barrier(void *dst, void *src,
                                                 size_t size) {
    HelixHeap *heap = &helixHeap;
    if (dst == NULL || !HelixHeap_ContainsPtr(heap, dst))
        return;

    uint8_t evacActive = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        memory_order_relaxed);
    uint8_t markingActive = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
        memory_order_acquire);
    uint8_t weakFlags = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        memory_order_acquire);

    // Fast path: when no evacuation CSet, concurrent marking, or weak-ref
    // processing is active, the raw memcpy cannot copy stale or dying refs.
    if (LIKELY(evacActive == 0 && markingActive == 0 && weakFlags == 0)) {
        HelixBarrier_MarkCardsRange(heap, (uintptr_t)dst, size);
        return;
    }

    Object *obj = (Object *)dst;
    Rtti *rtti = HelixObject_SafeRtti(obj);

    // Fix any stale CSet references that were copied by raw memcpy into dst.
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (evacActive != 0 &&
            Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(ah + 1);
            // Must NOT yield to a safepoint mid-loop while `evacActive != 0`:
            // raw `memcpy` already populated `elems[i..len)` with un-healed
            // CSet pointers, so letting Finish-Young / Finish-Group STW run
            // mid-loop would reclaim those CSet regions before `elems` is
            // fixed.
            for (int32_t i = 0; i < ah->length; i++) {
                void *val = (void *)HelixSlot_Load((void *)&elems[i], false,
                                                   memory_order_relaxed);
                if (val != NULL && HelixHeap_ContainsPtr(heap, val)) {
                    void *resolved = scalanative_GC_helix_load_barrier(
                        val, (void *)&elems[i]);
                    if (resolved != val) {
                        HelixSlot_Store((void *)&elems[i], false,
                                        (uintptr_t)resolved,
                                        memory_order_relaxed);
                    }
                }
            }
        }
    } else {
        if (evacActive != 0) {
            int32_t flags = rtti->rt.flags;
            if (LIKELY(HelixRtti_HasInlineRefMap(flags))) {
                uint32_t mask = HelixRtti_InlineRefSlotMask(flags);
                uintptr_t base = (uintptr_t)obj + sizeof(ObjectHeader);
                while (mask != 0U) {
                    unsigned k = HelixSwar_Ctz32(mask);
                    mask &= mask - 1U;
                    void *field =
                        (void *)(base + (size_t)k * sizeof(HelixRef_t));
                    void *val = (void *)HelixSlot_Load(field, false,
                                                       memory_order_relaxed);
                    if (val != NULL && HelixHeap_ContainsPtr(heap, val)) {
                        void *resolved =
                            scalanative_GC_helix_load_barrier(val, field);
                        if (resolved != val) {
                            HelixSlot_Store(field, false, (uintptr_t)resolved,
                                            memory_order_relaxed);
                        }
                    }
                }
            } else {
                int32_t *offsets = rtti->refFieldOffsets;
                for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
                    int32_t rawOff = offsets[i];
                    bool isWide = (rawOff & HELIX_REF_OFFSET_WIDE_BIT) != 0;
                    size_t byteOff =
                        (size_t)(rawOff & ~HELIX_REF_OFFSET_WIDE_BIT);
                    void *field = (void *)((uint8_t *)obj + byteOff);
                    void *val = (void *)HelixSlot_Load(field, isWide,
                                                       memory_order_relaxed);
                    if (val != NULL && HelixHeap_ContainsPtr(heap, val)) {
                        void *resolved =
                            isWide
                                ? scalanative_GC_helix_load_barrier_wide(val,
                                                                         field)
                                : scalanative_GC_helix_load_barrier(val, field);
                        if (resolved != val) {
                            HelixSlot_Store(field, isWide, (uintptr_t)resolved,
                                            memory_order_relaxed);
                        }
                    }
                }
            }
        }
        // Handle Reference.referent via weak_ref_get so dead-clearing, LVB
        // forwarding, and SATB keep-alive are honored when cloning a Reference.
        if (Rtti_ReferenceKind(rtti) != 0) {
            void *srcSlot = (src != NULL && HelixHeap_ContainsPtr(heap, src))
                                ? HelixObject_ReferentSlot((Object *)src)
                                : HelixObject_ReferentSlot(obj);
            void *resolved = scalanative_GC_helix_weak_ref_get(srcSlot);
            HelixSlot_Store(HelixObject_ReferentSlot(obj), false,
                            (uintptr_t)resolved, memory_order_release);
        }
        // Cloned objects land in a regular Young region rather than a
        // `HELIX_REGION_FLAG_RAW_PTR` region; register any cloned raw-ptr
        // owner targeting a movable heap region immediately.
        if (UNLIKELY(HelixObject_HasRawPtrFields(rtti))) {
            HelixHeap_RegisterRawPtrOwnerIfMovable(heap, obj, true, true);
        }
    }

    HelixBarrier_MarkCardsRange(heap, (uintptr_t)dst, size);
}

static void registerRawPtrOwnerImpl(HelixHeap *heap, Object *obj,
                                    bool alwaysRegisterOld,
                                    bool allowYoungTargets, bool useMutatorBuf,
                                    bool allocBitAlreadySet,
                                    HelixSpecialBatchBuf *batchBuf) {
    if (UNLIKELY(obj == NULL || !HelixHeap_ContainsPtr(heap, obj))) {
        return;
    }
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
        return;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (UNLIKELY(!HelixObject_HasRawPtrFields(rtti))) {
        return;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t objRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)obj);
    // If `obj` fell back out of a dedicated `HELIX_REGION_FLAG_RAW_PTR` region
    // (extreme OOM fallback), treat `alwaysRegisterOld = true` so we do not
    // rely on `HELIX_REGION_FLAG_RAW_PTR` survivor detection on `srcRegion`.
    bool forceOld = alwaysRegisterOld || objRIdx >= committed ||
                    !HelixRegion_HasFlag(&heap->regions[objRIdx],
                                         HELIX_REGION_FLAG_RAW_PTR);

    bool needRegister = false;
    int32_t singleOff[2] = {(int32_t)sizeof(ObjectHeader), LAST_FIELD_OFFSET};
    const int32_t *rawOffs = NULL;
    if (LIKELY(HelixObject_HasSingleRawPtrAt0(rtti))) {
        rawOffs = singleOff;
    } else if (rtti->refFieldOffsets != NULL) {
        const int32_t *offsets = rtti->refFieldOffsets;
        int i = 0;
        while (offsets[i] != LAST_FIELD_OFFSET) {
            i++;
        }
        rawOffs = &offsets[i + 1];
    }
    if (rawOffs != NULL) {
        for (int i = 0; rawOffs[i] != LAST_FIELD_OFFSET; i++) {
            uintptr_t w = atomic_load_explicit(
                (_Atomic(uintptr_t) *)((uint8_t *)obj + rawOffs[i]),
                memory_order_relaxed);
            if (!HelixHeap_ContainsAddr(heap, w)) {
                continue;
            }
            uint32_t trIdx = HelixHeap_RegionIndex(heap, w);
            if (trIdx >= committed) {
                continue;
            }
            HelixRegion *tr = &heap->regions[trIdx];
            // Do not skip permanently pinned regions: such a pin only lasts as
            // long as the pinned object, and Final-Mark recomputes the count
            // right before the region may be evacuated. The box has to pin the
            // region itself.
            if (!allowYoungTargets) {
                uint8_t trCset = atomic_load_explicit(
                    (_Atomic(uint8_t) *)&heap->csetTable[trIdx],
                    memory_order_acquire);
                if (UNLIKELY((trCset == HELIX_CSET_YOUNG &&
                              !HelixRegion_IsPinnedForDomain(
                                  tr, HELIX_CYCLE_PIN_YOUNG)) ||
                             trCset == HELIX_CSET_YOUNG_EAGER_LEAF ||
                             (trCset == HELIX_CSET_OLD &&
                              !HelixRegion_IsPinnedForDomain(
                                  tr, HELIX_CYCLE_PIN_OLD_GROUP)))) {
                    // Never register floating garbage targeting an unpinned
                    // region already undergoing active CSet evacuation.
                    continue;
                }
            }
            HelixRegionState tst = (HelixRegionState)atomic_load_explicit(
                &tr->state, memory_order_acquire);
            if (!HelixRegion_IsInactiveState(tst) &&
                UNLIKELY(
                    HelixRegion_HasFlag(tr, HELIX_REGION_FLAG_YOUNG_EAGER))) {
                if (allowYoungTargets) {
                    uint8_t trCset = atomic_load_explicit(
                        (_Atomic(uint8_t) *)&heap->csetTable[trIdx],
                        memory_order_acquire);
                    if (UNLIKELY(trCset == HELIX_CSET_YOUNG_EAGER_LEAF)) {
                        HelixRegion *head =
                            &heap->regions[HelixHeap_SpanHeadId(heap, trIdx)];
                        if (!HelixRegion_HasFlagRelaxed(
                                head, HELIX_REGION_FLAG_LEAF_HIT)) {
                            HelixRegion_SetFlag(head,
                                                HELIX_REGION_FLAG_LEAF_HIT);
                        }
                    }
                    needRegister = true;
                }
                continue;
            }
            if (tst == HELIX_REGION_YOUNG ||
                tst == HELIX_REGION_YOUNG_SURVIVOR) {
                if (allowYoungTargets) {
                    needRegister = true;
                    break;
                }
                continue;
            }
            if (tst == HELIX_REGION_OLD) {
                if (forceOld) {
                    needRegister = true;
                    break;
                }
                if (atomic_load_explicit(&heap->oldGcActive,
                                         memory_order_acquire)) {
                    HelixGCPhase ph = (HelixGCPhase)atomic_load_explicit(
                        &heap->phase, memory_order_acquire);
                    if (ph == HELIX_PHASE_OLD_BUILD_RSET ||
                        ph == HELIX_PHASE_OLD_EVAC_GROUP) {
                        if (atomic_load_explicit(&tr->groupId,
                                                 memory_order_acquire) >= 0) {
                            needRegister = true;
                            break;
                        }
                    } else {
                        // Phase 1 Old Mark (or Final-Mark before group plan
                        // publication): `obj` is post-TAMS so Old Mark will not
                        // trace it; register so Phase 4 pins `tr` if grouped.
                        needRegister = true;
                        break;
                    }
                }
            }
            // HUMONGOUS_START / HUMONGOUS_CONT / inactive states never move in
            // Young GC or Old Group Evac (Full STW scans all live conservative
            // objects directly without relying on `specialObjects`).
        }
    }
    if (!needRegister) {
        return;
    }
    if (!allocBitAlreadySet) {
        size_t granule = HelixHeap_GranuleIndex(heap, (uintptr_t)obj);
        atomic_thread_fence(memory_order_release);
        HelixBitmap_SetAtomic(&heap->allocBitmap, granule);
    }
    if (batchBuf != NULL) {
        HelixSpecialBatch_Push(heap, batchBuf, obj);
    } else if (useMutatorBuf) {
        HelixHeap_RegisterSpecialObjectFast(heap, currentMutatorThread, obj);
    } else if (!HelixHeap_RegisterSpecialObject(heap, obj)) {
        GC_LOG_ERROR("Helix GC: fatal OOM registering raw-ptr special object");
        abort();
    }
}

void HelixHeap_RegisterRawPtrOwnerIfMovableEx(HelixHeap *heap, Object *obj,
                                              bool alwaysRegisterOld,
                                              bool useMutatorBuf,
                                              bool allocBitAlreadySet,
                                              HelixSpecialBatchBuf *batchBuf) {
    registerRawPtrOwnerImpl(heap, obj, alwaysRegisterOld,
                            /*allowYoungTargets=*/true, useMutatorBuf,
                            allocBitAlreadySet, batchBuf);
}

void HelixHeap_RegisterRawPtrOwnerIfMovable(HelixHeap *heap, Object *obj,
                                            bool alwaysRegisterOld,
                                            bool useMutatorBuf) {
    registerRawPtrOwnerImpl(heap, obj, alwaysRegisterOld,
                            /*allowYoungTargets=*/true, useMutatorBuf, false,
                            NULL);
}

void HelixHeap_RegisterRawPtrOwnerForOldMark(HelixHeap *heap, Object *obj) {
    // Escaped `BoxedPtr`s targeting Young/Survivor were already registered
    // synchronously at escape time (`emitBoxedPtrEscapeRegister`), whereas
    // unescaped stack/VT-stack `BoxedPtr`s are pinned directly via
    // `HELIX_REGION_FLAG_RAW_PTR` while live on a stack and must never be
    // injected into `specialObjects` by concurrent `OldMark` (which can race
    // co-running `Init-Young` / `Finish-Young`). Only register
    // `HELIX_REGION_OLD` targets that deferred registration while
    // `!oldGcActive`.
    registerRawPtrOwnerImpl(heap, obj, /*alwaysRegisterOld=*/true,
                            /*allowYoungTargets=*/false,
                            /*useMutatorBuf=*/false, false, NULL);
}

HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_register_raw_ptr_owner(void *obj) {
    HelixHeap_RegisterRawPtrOwnerIfMovable(&helixHeap, (Object *)obj, false,
                                           true);
}

// =============================================================================
// Atomic CAS Wrapper (prevents spurious CAS failures against stale CSet refs)
// =============================================================================
memory_order HelixBarrier_DecodeMemoryOrder(int order) {
    // Keep in sync with `nir.MemoryOrder.Value` /
    // `scala.scalanative.concurrent.atomic.MemoryOrder` (0..5).
    switch (order) {
    case 0:
        return memory_order_relaxed;
    case 1:
        return memory_order_consume;
    case 2:
        return memory_order_acquire;
    case 3:
        return memory_order_release;
    case 4:
        return memory_order_acq_rel;
    case 5:
    default:
        return memory_order_seq_cst;
    }
}

memory_order HelixBarrier_SanitizeFailOrder(memory_order order) {
    if (order == memory_order_release)
        return memory_order_relaxed;
    if (order == memory_order_acq_rel)
        return memory_order_acquire;
    return order;
}

void HelixBarrier_WriteFailedCasExpected(HelixHeap *heap, void *expectedSlot,
                                         uintptr_t origExpected,
                                         uintptr_t witnessVal) {
    _Atomic(uintptr_t) *expAtm = (_Atomic(uintptr_t) *)expectedSlot;
    if (UNLIKELY(HelixHeap_ContainsPtr(heap, expectedSlot))) {
        if (UNLIKELY(
                atomic_load_explicit(
                    (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                    memory_order_acquire) != 0)) {
            uintptr_t prevExp = atomic_exchange_explicit(expAtm, witnessVal,
                                                         memory_order_relaxed);
            if (prevExp != 0U && prevExp != origExpected) {
                HelixBarrier_RecordSatbUnverifiedVal(heap, (void *)prevExp);
            }
        } else {
            atomic_store_explicit(expAtm, witnessVal, memory_order_relaxed);
        }
        if (witnessVal != 0U) {
            HelixBarrier_MarkCardsRange(heap, (uintptr_t)expectedSlot,
                                        sizeof(uintptr_t));
        }
        return;
    }
    atomic_store_explicit(expAtm, witnessVal, memory_order_relaxed);
}

// Cold failure-path canonicalizer shared by wide (`atomic_cas_intptr`) and
// compressed (`atomic_cas_ref`) reference CAS. Preserves zero `evac_active`
// reads on the success hot path while symmetrically canonicalizing BOTH the
// observed slot `witnessVal` (self-healing in-heap `*slot` when possible) AND a
// stale `origExpected` (`slot = NULL`) during concurrent evacuation.
// PITFALL: Retries ONLY on strict forward progress (`nextTarget !=
// curTargetExpected` or an in-heap `witnessVal` that forwarded/self-healed).
// Never retry unconditionally on `weak` (which would spin unboundedly on
// spurious LL/SC failures or unmovable pinned objects).
HelixCasResolveResult HelixBarrier_ResolveCasMismatchCold(
    HelixHeap *heap, void *slot, bool isWideSlot, uintptr_t origExpected,
    uintptr_t curTargetExpected, uintptr_t witnessVal) {
    HelixCasResolveResult res;
    res.canonicalWitness = witnessVal;
    res.nextTargetExpected = curTargetExpected;
    res.shouldRetry = false;

    if (LIKELY(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                   memory_order_acquire) == 0)) {
        return res;
    }

    uintptr_t resolvedWitness = witnessVal;
    if (witnessVal != 0U && HelixHeap_ContainsAddr(heap, witnessVal)) {
        uint32_t wIdx = HelixHeap_RegionIndex(heap, witnessVal);
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[wIdx],
                                 memory_order_acquire) != HELIX_CSET_NONE) {
            void *r = isWideSlot ? scalanative_GC_helix_load_barrier_wide(
                                       (void *)witnessVal, slot)
                                 : scalanative_GC_helix_load_barrier(
                                       (void *)witnessVal, slot);
            resolvedWitness = (uintptr_t)r;
        }
    }
    res.canonicalWitness = resolvedWitness;

    uintptr_t canonicalExpected = origExpected;
    if (origExpected != 0U && HelixHeap_ContainsAddr(heap, origExpected)) {
        uint32_t eIdx = HelixHeap_RegionIndex(heap, origExpected);
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[eIdx],
                                 memory_order_acquire) != HELIX_CSET_NONE) {
            void *r = isWideSlot ? scalanative_GC_helix_load_barrier_wide(
                                       (void *)origExpected, NULL)
                                 : scalanative_GC_helix_load_barrier(
                                       (void *)origExpected, NULL);
            canonicalExpected = (uintptr_t)r;
        }
    }

    if (resolvedWitness == canonicalExpected) {
        bool inHeapSlot = HelixHeap_ContainsPtr(heap, slot);
        // For in-heap slots, LVB self-healed `*slot` toward
        // `canonicalExpected`; for off-heap/static slots, LVB leaves `*slot`
        // untouched (`witnessVal`), so target `witnessVal` directly to complete
        // CAS in one retry.
        uintptr_t nextTarget = inHeapSlot ? canonicalExpected : witnessVal;
        if (nextTarget != curTargetExpected ||
            (inHeapSlot && resolvedWitness != witnessVal)) {
            res.nextTargetExpected = nextTarget;
            res.shouldRetry = true;
        }
    }
    return res;
}

NOINLINE bool scalanative_GC_helix_atomic_cas_intptr(void *slot,
                                                     intptr_t *expectedPtr,
                                                     intptr_t desired,
                                                     int succOrder,
                                                     int failOrder, bool weak) {
    HelixHeap *heap = &helixHeap;
    _Atomic(intptr_t) *atm = (_Atomic(intptr_t) *)slot;
    memory_order onSucc = HelixBarrier_DecodeMemoryOrder(succOrder);
    memory_order onFail = HelixBarrier_SanitizeFailOrder(
        HelixBarrier_DecodeMemoryOrder(failOrder));

    _Atomic(intptr_t) *expAtm = (_Atomic(intptr_t) *)expectedPtr;
    intptr_t origExpected = atomic_load_explicit(expAtm, memory_order_relaxed);
    // SATB pre-write: preserve BOTH the currently stored value and
    // `origExpected` (the only value our CAS can overwrite) BEFORE the CAS
    // executes, preventing Final-Mark STW from flipping `marking_active` off
    // between CAS completion and a post-CAS probe. Deduplicate in the common
    // case where `*slot == origExpected`; validate object-start boundaries
    // because `atomic_cas_intptr` also serves raw `AtomicPtr` / `CSSize` slots.
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_acquire) != 0)) {
        void *oldVal = (void *)atomic_load_explicit(atm, memory_order_relaxed);
        HelixBarrier_RecordSatbUnverifiedVal(heap, oldVal);
        if (origExpected != 0 && origExpected != (intptr_t)(uintptr_t)oldVal) {
            HelixBarrier_RecordSatbUnverifiedVal(
                heap, (void *)(uintptr_t)origExpected);
        }
    }

    uintptr_t curTargetExpected = (uintptr_t)origExpected;
    for (;;) {
        intptr_t curExpected = (intptr_t)curTargetExpected;
        bool ok = weak ? atomic_compare_exchange_weak_explicit(
                             atm, &curExpected, desired, onSucc, onFail)
                       : atomic_compare_exchange_strong_explicit(
                             atm, &curExpected, desired, onSucc, onFail);
        if (ok) {
            if (desired != 0) {
                HelixBarrier_MarkCardsRange(heap, (uintptr_t)slot,
                                            sizeof(intptr_t));
            }
            return true;
        }

        HelixCasResolveResult res = HelixBarrier_ResolveCasMismatchCold(
            heap, slot, true, (uintptr_t)origExpected, curTargetExpected,
            (uintptr_t)curExpected);
        if (res.shouldRetry) {
            curTargetExpected = res.nextTargetExpected;
            continue;
        }

        HelixBarrier_WriteFailedCasExpected(
            heap, expectedPtr, (uintptr_t)origExpected, res.canonicalWitness);
        return false;
    }
}

#endif // SCALANATIVE_GC_HELIX
