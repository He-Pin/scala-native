#ifndef JADE_BARRIER_H
#define JADE_BARRIER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "JadeHeap.h"

// Initialize exported barrier globals once JadeHeap is initialized.
void JadeBarrier_Init(JadeHeap *heap);

// Drain a mutator's local SATB buffer into the global SATB queue.
void JadeBarrier_FlushMutatorSatb(JadeHeap *heap, MutatorThread *mutator);

// Flush all mutators' local SATB buffers (called during STW final mark).
void JadeBarrier_FlushAllMutatorSatb(JadeHeap *heap);

// LLVM fast-path slow entrypoints (extern C symbols declared in Lower.injects).
// Marked NOINLINE so LTO never inlines thread-local accesses into suspending
// virtual-thread / continuation frames (see PR #5799 / #5149).
// JADE_BARRIER_SLOW_PATH (defined in JadeConstants.h) adds preserve_most +
// cold on POSIX aarch64/x86_64 so live caller registers do not spill.

JADE_BARRIER_SLOW_PATH NOINLINE void *
scalanative_GC_jade_load_barrier(void *ref, void *slot);
JADE_BARRIER_SLOW_PATH NOINLINE void *
scalanative_GC_jade_load_barrier_fast(void *ref, void *slot);
JADE_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_jade_satb_barrier(void *slot);
JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_satb_fast(void *slot);
JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_card_fast(void *slot);
NOINLINE void scalanative_GC_jade_satb_keep_alive(void *ref);
NOINLINE void *scalanative_GC_jade_weak_ref_get(void *referentSlot);
NOINLINE bool scalanative_GC_jade_weak_ref_refers_to(void *referentSlot,
                                                     void *expected);
NOINLINE int32_t scalanative_GC_jade_identity_hash_code(void *obj);
JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_pin(void *obj);
// Fast path touches only process-global barrier/heap state (no TLS) and calls
// NOINLINE slow helpers, so LTO may safely inline small non-evacuating
// reference array copies (e.g. Arrays.copyOf / Array.copy).
void scalanative_GC_jade_arraycopy_refs(void *dst, void *src, size_t count);
// Fused fast-path allocation + barrier-aware copy for `Arrays.copyOf` /
// `copyOfRange` on reference arrays.
void *scalanative_GC_jade_copy_of_refs(Rtti *arrcls, void *srcObj,
                                       size_t srcPos, size_t copyLen,
                                       size_t newLen);
// Slow helper for copying references into a freshly allocated disjoint array
// (`scalanative_GC_jade_copy_of_refs` / `JadeHeap_CopyOfRefsSlow`).
JADE_BARRIER_SLOW_PATH NOINLINE void
JadeBarrier_CopyRefsFreshSlow(void *dst, void *src, size_t count,
                              uint8_t evacActive);
NOINLINE void scalanative_GC_jade_clone_barrier(void *dst, void *src,
                                                size_t size);
NOINLINE bool scalanative_GC_jade_atomic_cas_intptr(void *slot,
                                                    intptr_t *expectedPtr,
                                                    intptr_t desired,
                                                    int succOrder,
                                                    int failOrder, bool weak);

// Mark cards covering [addr, addr + size) dirty in cardTable (and oldDeltaCards
// if an old GC cycle is active). Young regions never require Old-to-Young card
// marks (pinned Young regions are bulk-marked in Init-Young STW and Old Phase
// 4b scans Young regions directly).
static inline void JadeBarrier_MarkCardsRange(JadeHeap *heap, uintptr_t addr,
                                              size_t size) {
    if (size == 0 || !JadeHeap_ContainsAddr(heap, addr))
        return;
    uintptr_t endAddr = addr + size - 1;
    if (!JadeHeap_ContainsAddr(heap, endAddr))
        endAddr = heap->heapBase + heap->heapMaxBytes - 1;
    uint32_t startR = JadeHeap_RegionIndex(heap, addr);
    uint32_t endR = JadeHeap_RegionIndex(heap, endAddr);
    if (LIKELY(startR == endR &&
               atomic_load_explicit(&heap->regions[startR].state,
                                    memory_order_relaxed) ==
                   JADE_REGION_YOUNG)) {
        return;
    }
    size_t startCard = JadeHeap_CardIndex(heap, addr);
    size_t endCard = JadeHeap_CardIndex(heap, endAddr);
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed);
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
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                 memory_order_relaxed) == 0) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                  1, memory_order_release);
        }
    }
}

#endif // JADE_BARRIER_H
