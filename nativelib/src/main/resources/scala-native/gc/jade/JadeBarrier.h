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
// Cold slow-path entrypoints also use preserve_mostcc on POSIX aarch64/x86_64
// so caller registers live across inlined fast paths do not spill (PR #5292).
#if (defined(__aarch64__) || defined(__x86_64__)) && !defined(_WIN32)
#define JADE_BARRIER_SLOW_PATH __attribute__((preserve_most))
#else
#define JADE_BARRIER_SLOW_PATH
#endif

JADE_BARRIER_SLOW_PATH NOINLINE void *
scalanative_GC_jade_load_barrier(void *ref, void *slot);
NOINLINE void *scalanative_GC_jade_load_barrier_fast(void *ref, void *slot);
JADE_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_jade_satb_barrier(void *slot);
NOINLINE void scalanative_GC_jade_satb_fast(void *slot);
NOINLINE void scalanative_GC_jade_card_fast(void *slot);
NOINLINE void scalanative_GC_jade_satb_keep_alive(void *ref);
NOINLINE void *scalanative_GC_jade_weak_ref_get(void *referentSlot);
NOINLINE bool scalanative_GC_jade_weak_ref_refers_to(void *referentSlot,
                                                     void *expected);
NOINLINE int32_t scalanative_GC_jade_identity_hash_code(void *obj);
JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_pin(void *obj);
NOINLINE void scalanative_GC_jade_arraycopy_refs(void *dst, void *src,
                                                 size_t count);
NOINLINE void scalanative_GC_jade_clone_barrier(void *dst, void *src,
                                                size_t size);
NOINLINE bool scalanative_GC_jade_atomic_cas_intptr(void *slot,
                                                    intptr_t *expectedPtr,
                                                    intptr_t desired,
                                                    int succOrder,
                                                    int failOrder, bool weak);

// Mark cards covering [addr, addr + size) dirty in cardTable (and oldDeltaCards
// if an old GC cycle is active).
static inline void JadeBarrier_MarkCardsRange(JadeHeap *heap, uintptr_t addr,
                                              size_t size) {
    if (size == 0 || !JadeHeap_ContainsAddr(heap, addr))
        return;
    size_t startCard = JadeHeap_CardIndex(heap, addr);
    uintptr_t endAddr = addr + size - 1;
    if (!JadeHeap_ContainsAddr(heap, endAddr))
        endAddr = heap->heapBase + heap->heapMaxBytes - 1;
    size_t endCard = JadeHeap_CardIndex(heap, endAddr);
    bool oldActive =
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire);
    for (size_t c = startCard; c <= endCard; c++) {
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->cardTable[c],
                                 memory_order_relaxed) == 0) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->cardTable[c], 1,
                                  memory_order_release);
        }
        if (oldActive &&
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                 memory_order_relaxed) == 0) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->oldDeltaCards[c],
                                  1, memory_order_release);
        }
    }
}

#endif // JADE_BARRIER_H
