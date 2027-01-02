#ifndef HELIX_BARRIER_H
#define HELIX_BARRIER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"

// Initialize exported barrier globals once HelixHeap is initialized.
void HelixBarrier_Init(HelixHeap *heap);

// Drain a mutator's local SATB buffer into the global SATB queue.
void HelixBarrier_FlushMutatorSatb(HelixHeap *heap, MutatorThread *mutator);

// Flush all mutators' local SATB buffers (called during STW final mark).
void HelixBarrier_FlushAllMutatorSatb(HelixHeap *heap);

// Wraparound-safe modular epoch comparison (`ack >= target` mod 2^32).
static inline bool HelixBarrier_EpochReached(uint32_t ack, uint32_t target) {
    return (uint32_t)(ack - target) < 0x80000000U;
}

// Cold slow path for ragged-safepoint SATB soft handshake self-flush.
void HelixBarrier_FlushSatbHandshakeSlow(HelixHeap *heap, MutatorThread *self,
                                         uint32_t reqEpoch);

// Zero-fast-path-cost poll invoked on mutator slow paths (TLAB refill, SATB
// enqueue, non-trap yield) to self-flush `self->satb` without global STW /
// mprotect TLB shootdowns. Strictly gated on `Managed` state so an already-
// `Unmanaged` thread can never touch `self->satb` concurrently with STW
// `HelixBarrier_FlushAllMutatorSatb`.
static inline void HelixBarrier_PollSatbHandshake(HelixHeap *heap,
                                                  MutatorThread *self) {
    if (UNLIKELY(self == NULL || heap == NULL || !heap->initialized)) {
        return;
    }
    if (UNLIKELY(atomic_load_explicit(&self->state, memory_order_relaxed) !=
                 GC_MutatorThreadState_Managed)) {
        return;
    }
    uint32_t req =
        atomic_load_explicit(&heap->satbHandshakeEpoch, memory_order_relaxed);
    uint32_t ack =
        atomic_load_explicit(&self->satbAckEpoch, memory_order_relaxed);
    if (UNLIKELY(!HelixBarrier_EpochReached(ack, req))) {
        req = atomic_load_explicit(&heap->satbHandshakeEpoch,
                                   memory_order_acquire);
        HelixBarrier_FlushSatbHandshakeSlow(heap, self, req);
    }
}

// Drain a mutator's cold-tail Old Phase 4 LVB copy batch buffer into global
// `heap->oldLvbCopyQueue`.
void HelixBarrier_FlushMutatorOldLvb(HelixHeap *heap, MutatorThread *mutator);

// Flush all mutators' Old Phase 4 LVB copy batch buffers (called inside
// Finish-Group-g STW before draining `oldLvbCopyQueue`).
void HelixBarrier_FlushAllMutatorOldLvb(HelixHeap *heap);

// Drain a mutator's cold-tail Young LVB To-Space copy batch buffer into global
// `heap->youngWorkQueue` (lock-free MPSC chunk push when count >= 2).
void HelixBarrier_FlushMutatorYoungLvb(HelixHeap *heap, MutatorThread *mutator);

// Flush all mutators' Young LVB copy batch buffers (called inside STW
// Finish-Young / Window-B drain before draining `youngWorkQueue`).
void HelixBarrier_FlushAllMutatorYoungLvb(HelixHeap *heap);

// LLVM fast-path slow entrypoints (extern C symbols declared in Lower.injects).
// Marked NOINLINE so LTO never inlines thread-local accesses into suspending
// virtual-thread / continuation frames (see PR #5799 / #5149).
// HELIX_BARRIER_SLOW_PATH (void) uses preserve_most + cold on POSIX
// aarch64/x86_64; HELIX_LVB_SLOW_PATH (non-void read barriers) uses
// preserve_most + cold on POSIX aarch64 only so .bc/.c match across Clang
// 15-22.
// On x86-64 `..._load_barrier` and `..._load_barrier_wide` are written in
// assembly and keep the registers as well, see `HELIX_LVB_KEEPS_REGISTERS`.

// On non-x86-64 targets (`!HELIX_LVB_KEEPS_REGISTERS`), the C fast path of
// `..._load_barrier` / `..._load_barrier_wide` reads only process-global
// `scalanative_GC_helix_state` (zero TLS; all `currentMutatorThread` accesses
// live strictly inside `NOINLINE helixLoadBarrierEvacSlow`), so omitting
// `NOINLINE` allows Thin/Full LTO to inline the 6-instruction cset filter into
// cold barrier tails while preserving virtual-thread/continuation TLS safety.
#ifdef HELIX_LVB_KEEPS_REGISTERS
#define HELIX_LOAD_BARRIER_INLINE NOINLINE
#else
#define HELIX_LOAD_BARRIER_INLINE
#endif

HELIX_LOAD_BARRIER HELIX_LOAD_BARRIER_INLINE void *
scalanative_GC_helix_load_barrier(void *ref, void *slot);
HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_load_barrier_fast(void *ref, void *slot);
HELIX_LOAD_BARRIER HELIX_LOAD_BARRIER_INLINE void *
scalanative_GC_helix_load_barrier_wide(void *ref, void *slot);
HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_load_barrier_wide_fast(void *ref, void *slot);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_barrier(void *slot);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_fast(void *slot);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_barrier_wide(void *slot);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_satb_wide_fast(void *slot);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_card_fast(void *slot);
HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_load_ref_compressed_cold(void *slot);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_store_ref_compressed_cold(void *slot, void *val);
NOINLINE void scalanative_GC_helix_satb_keep_alive(void *ref);
HELIX_LVB_SLOW_PATH NOINLINE void *
scalanative_GC_helix_weak_ref_get(void *referentSlot);
HELIX_LVB_SLOW_PATH NOINLINE bool
scalanative_GC_helix_weak_ref_refers_to(void *referentSlot, void *expected);
NOINLINE int32_t scalanative_GC_helix_identity_hash_code(void *obj);
NOINLINE int32_t scalanative_GC_helix_interior_identity_hash_code(void *ptr);
HELIX_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_helix_pin(void *obj);
NOINLINE void *scalanative_GC_helix_pin_raw_ptr(void *ptr);
void *scalanative_GC_helix_alloc_raw_ptr_box(void *info, size_t size);
HELIX_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_helix_register_raw_ptr_owner(void *obj);
// Fast path touches only process-global barrier/heap state (no TLS) and calls
// NOINLINE slow helpers, so LTO may safely inline small non-evacuating
// reference array copies (e.g. Arrays.copyOf / Array.copy).
void scalanative_GC_helix_arraycopy_refs(void *dst, void *src, size_t count);
// 1-argument size-specialized small-object allocation fast paths (<= 80B).
void *scalanative_GC_helix_alloc_small_8(void *info);
void *scalanative_GC_helix_alloc_small_16(void *info);
void *scalanative_GC_helix_alloc_small_24(void *info);
void *scalanative_GC_helix_alloc_small_32(void *info);
void *scalanative_GC_helix_alloc_small_40(void *info);
void *scalanative_GC_helix_alloc_small_48(void *info);
void *scalanative_GC_helix_alloc_small_56(void *info);
void *scalanative_GC_helix_alloc_small_64(void *info);
void *scalanative_GC_helix_alloc_small_72(void *info);
void *scalanative_GC_helix_alloc_small_80(void *info);
// Compile-time verified small array fast path (<= 80B, non-BlobArray).
void *scalanative_GC_helix_alloc_small_array(void *info, size_t alignedSize,
                                             int32_t length, int32_t stride);
// Stride-specialized 2-argument non-pinned array allocation fast paths.
void *scalanative_GC_helix_alloc_array_1(Rtti *info, size_t length);
void *scalanative_GC_helix_alloc_array_2(Rtti *info, size_t length);
void *scalanative_GC_helix_alloc_array_4(Rtti *info, size_t length);
void *scalanative_GC_helix_alloc_array_8(Rtti *info, size_t length);
void *scalanative_GC_helix_alloc_blob_array(Rtti *info, size_t length);
// Fused fast-path allocation + barrier-aware copy for `Arrays.copyOf` /
// `copyOfRange` on reference arrays.
void *scalanative_GC_helix_copy_of_refs(Rtti *arrcls, void *srcObj,
                                        size_t srcPos, size_t copyLen,
                                        size_t newLen);
// Fused fast-path allocation + prefix-only zeroing copy for primitive arrays.
void *scalanative_GC_helix_copy_of_prim(Rtti *arrcls, void *srcObj,
                                        size_t srcPos, size_t copyLen,
                                        size_t newLen, size_t stride);
// Slow helper for copying references into a freshly allocated disjoint array
// (`scalanative_GC_helix_copy_of_refs` / `HelixHeap_CopyOfRefsSlow`).
HELIX_BARRIER_SLOW_PATH NOINLINE void
HelixBarrier_CopyRefsFreshSlow(void *dst, void *src, size_t count,
                               uint8_t evacActive);
HELIX_BARRIER_SLOW_PATH NOINLINE void
HelixBarrier_CopyRefsFreshSlowYield(void *dst, void *src, size_t count,
                                    uint8_t evacActive, bool *outYielded);
NOINLINE void scalanative_GC_helix_clone_barrier(void *dst, void *src,
                                                 size_t size);
NOINLINE bool scalanative_GC_helix_atomic_cas_intptr(void *slot,
                                                     intptr_t *expectedPtr,
                                                     intptr_t desired,
                                                     int succOrder,
                                                     int failOrder, bool weak);
// Internal barrier helpers shared with HelixCompressedRefs.c.
void HelixBarrier_RecordSatbUnverifiedVal(HelixHeap *heap, void *oldVal);
memory_order HelixBarrier_DecodeMemoryOrder(int order);
memory_order HelixBarrier_SanitizeFailOrder(memory_order order);
void HelixBarrier_WriteFailedCasExpected(HelixHeap *heap, void *expectedSlot,
                                         uintptr_t origExpected,
                                         uintptr_t witnessVal);
typedef struct HelixCasResolveResult {
    uintptr_t canonicalWitness;
    uintptr_t nextTargetExpected;
    bool shouldRetry;
} HelixCasResolveResult;
HelixCasResolveResult HelixBarrier_ResolveCasMismatchCold(
    HelixHeap *heap, void *slot, bool isWideSlot, uintptr_t origExpected,
    uintptr_t curTargetExpected, uintptr_t witnessVal);

// Managed-reference atomic entrypoints (implemented in HelixCompressedRefs.c;
// handle both 32-bit compressed slots and 64-bit wide slots transparently
// while keeping `expectedPtr` as a full-width unpacked pointer on the caller's
// stack).
NOINLINE void *scalanative_GC_helix_atomic_load_ref(void *slot, int order);
NOINLINE void scalanative_GC_helix_atomic_store_ref(void *slot, void *val,
                                                    int order);
NOINLINE void *scalanative_GC_helix_atomic_exchange_ref(void *slot, void *val,
                                                        int order);
NOINLINE bool scalanative_GC_helix_atomic_cas_ref(void *slot,
                                                  void **expectedPtr,
                                                  void *desired, int succOrder,
                                                  int failOrder, bool weak);

// Mark cards covering [addr, addr + size) dirty in cardTable (and oldDeltaCards
// if an old GC cycle is active). Young regions never require Old-to-Young card
// marks (pinned Young regions are bulk-marked in Init-Young STW and Old Phase
// 4b scans Young regions directly).
static inline void HelixBarrier_MarkCardsRange(HelixHeap *heap, uintptr_t addr,
                                               size_t size) {
    if (size == 0 || !HelixHeap_ContainsAddr(heap, addr))
        return;
    uintptr_t endAddr = addr + size - 1;
    if (!HelixHeap_ContainsAddr(heap, endAddr))
        endAddr = heap->heapBase + heap->heapMaxBytes - 1;
    uint32_t startR = HelixHeap_RegionIndex(heap, addr);
    uint32_t endR = HelixHeap_RegionIndex(heap, endAddr);
    // A pinned Young region that becomes Old in place at Finish-Young keeps the
    // edges that are stored after its objects were traced.
    if (LIKELY(startR == endR &&
               atomic_load_explicit(&heap->regions[startR].state,
                                    memory_order_relaxed) ==
                   HELIX_REGION_YOUNG &&
               !HelixRegion_HasFlagRelaxed(
                   &heap->regions[startR],
                   HELIX_REGION_FLAG_YOUNG_PIN_TENURING))) {
        return;
    }
    size_t startCard = HelixHeap_CardIndex(heap, addr);
    size_t endCard = HelixHeap_CardIndex(heap, endAddr);
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    if (LIKELY(!oldActive)) {
        for (size_t c = startCard; c <= endCard; c++) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[c], 1,
                                  memory_order_relaxed);
        }
        return;
    }
    for (size_t c = startCard; c <= endCard; c++) {
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[c], 1,
                              memory_order_relaxed);
        HelixHeap_MarkOldDeltaCard(heap, c);
    }
}

// Mark a card as `HELIX_CARD_YOUNG_ONLY (2)` strictly via `CAS(CLEAN -> 2)` so
// Old->Young cards remain non-zero for future Young GCs without re-triggering
// Old Phase 4.3 rescanning AND never downgrade a concurrent mutator inline
// write barrier `store 1` (`HELIX_CARD_DIRTY`).
static inline void HelixBarrier_MarkCardYoungOnly(uint8_t *cardTable,
                                                  size_t cardIdx) {
    uint8_t expected = HELIX_CARD_CLEAN;
    (void)atomic_compare_exchange_strong_explicit(
        (_Atomic(uint8_t) *)&cardTable[cardIdx], &expected,
        HELIX_CARD_YOUNG_ONLY, memory_order_release, memory_order_relaxed);
}

#endif // HELIX_BARRIER_H
