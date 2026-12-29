#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixBarrier.h"
#include "HelixHeap.h"
#include "shared/Log.h"
#include "staticRoots.h"
#include "staticSections.h"
#include <stdio.h>
#include <stdlib.h>

#if UINTPTR_MAX == UINT64_MAX
// 2-level radix chunk layout: 1024 chunks x 1024 slots = 1,048,576 slots.
#define HELIX_OFFHEAP_RADIX_BITS 10U
#define HELIX_OFFHEAP_RADIX_SIZE (1U << HELIX_OFFHEAP_RADIX_BITS)
#define HELIX_OFFHEAP_RADIX_MASK (HELIX_OFFHEAP_RADIX_SIZE - 1U)

_Static_assert(HELIX_COMPRESSED_OFFHEAP_MAX_SLOTS <=
                   (size_t)HELIX_OFFHEAP_RADIX_SIZE * HELIX_OFFHEAP_RADIX_SIZE,
               "Off-heap radix table capacity must cover OFFHEAP_MAX_SLOTS");

// =============================================================================
// Static Section Span Discovery, Shutdown & Post-Fork Recovery
// =============================================================================
void HelixCompressedRefs_InitStaticSpan(HelixHeap *heap) {
    mutex_init(&heap->offheapRefLock);
    atomic_init(&heap->offheapRefChunks, NULL);
    atomic_init(&heap->offheapRefCount, 0U);
    heap->offheapHashKeys = NULL;
    heap->offheapHashVals = NULL;
    heap->offheapHashCap = 0U;

    // Compute the bounding span of Scala Native's static object sections
    // (`__sn_strings`, `__sn_classinfo`, `__sn_globals`) plus the static
    // runtime array-class pool (`runtimeClassPool`, 16B-aligned in `.bss`) for
    // O(1) branchless 32-bit compressed reference encoding of static literals,
    // linker & runtime RTTIs, and constant modules/lambdas.
    void *rtPoolStart = scalanative_runtime_class_pool();
    size_t rtPoolSize = scalanative_runtime_class_pool_size();
    const SNStaticSection rtPoolSec = {
        rtPoolStart, rtPoolStart != NULL
                         ? (void *)((uint8_t *)rtPoolStart + rtPoolSize)
                         : NULL};
    const SNStaticSection *secs[4] = {scalanative_static_strings_section(),
                                      scalanative_static_classinfo_section(),
                                      scalanative_static_globals_section(),
                                      &rtPoolSec};
    uintptr_t sMin = UINTPTR_MAX;
    uintptr_t sMax = 0U;
    for (int s = 0; s < 4; s++) {
        if (secs[s] != NULL && secs[s]->start != NULL &&
            secs[s]->end > secs[s]->start) {
            uintptr_t lo = (uintptr_t)secs[s]->start;
            uintptr_t hi = (uintptr_t)secs[s]->end;
            if (lo < sMin)
                sMin = lo;
            if (hi > sMax)
                sMax = hi;
        }
    }
    if (sMin < sMax) {
        sMin &= ~(HELIX_ALLOC_ALIGNMENT - 1U);
        sMax = Helix_AlignUp(sMax, HELIX_ALLOC_ALIGNMENT);
        size_t span = (size_t)(sMax - sMin);
        if (span <= HELIX_COMPRESSED_MAX_STATIC_BYTES &&
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
            sMax <= HELIX_COMPRESSED_HEAP_MIN_ADDR) {
#else
            (sMax <= heap->heapBase ||
             sMin >= heap->heapBase + heap->heapMaxBytes)) {
#endif
            heap->staticBase = sMin;
            heap->staticSize = span;
        } else {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
            GC_LOG_ERROR("Helix GC: static sections end at %p, beyond the 2 "
                         "GiB that zero-based references need; rebuild with "
                         "GC_HELIX_ZERO_BASED_REFS=0",
                         (void *)sMax);
#else
            GC_LOG_ERROR("Helix GC: static section span (%zu bytes) exceeds "
                         "compressed-ref limit (%zu bytes) or overlaps heap; "
                         "rebuild with GC_HELIX_COMPRESSED_REFS=0",
                         span, (size_t)HELIX_COMPRESSED_MAX_STATIC_BYTES);
#endif
            _Exit(1);
#else
            heap->staticBase = sMin;
            heap->staticSize = 0U;
#endif
        }
    } else {
        heap->staticBase =
            (uintptr_t)&scalanative_GC_helix_state & HELIX_ALLOC_ALIGNMENT_MASK;
        heap->staticSize = 0U;
    }
}

void HelixCompressedRefs_Shutdown(HelixHeap *heap) {
    _Atomic(uintptr_t *) *chunks =
        atomic_load_explicit(&heap->offheapRefChunks, memory_order_acquire);
    if (chunks != NULL) {
        for (size_t c = 0; c < HELIX_OFFHEAP_RADIX_SIZE; c++) {
            uintptr_t *chunk =
                atomic_load_explicit(&chunks[c], memory_order_relaxed);
            if (chunk != NULL) {
                HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, chunk,
                                    HELIX_OFFHEAP_RADIX_SIZE *
                                        sizeof(uintptr_t));
            }
        }
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, chunks,
                            HELIX_OFFHEAP_RADIX_SIZE *
                                sizeof(_Atomic(uintptr_t *)));
        atomic_store_explicit(&heap->offheapRefChunks, NULL,
                              memory_order_relaxed);
    }
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->offheapHashKeys,
                        (size_t)heap->offheapHashCap * sizeof(uintptr_t));
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->offheapHashVals,
                        (size_t)heap->offheapHashCap * sizeof(uint32_t));
    heap->offheapHashKeys = NULL;
    heap->offheapHashVals = NULL;
    heap->offheapHashCap = 0U;
    atomic_store_explicit(&heap->offheapRefCount, 0U, memory_order_relaxed);
}

void HelixCompressedRefs_AfterForkChild(HelixHeap *heap) {
    // Async-signal-safe (zero malloc/free): reset the mutex and discard the
    // parent's hash-table pointers so a fork mid-grow or mid-insert can never
    // leave torn or freed hash pointers in the child. The append-only decode
    // radix table (`offheapRefChunks` + `offheapRefCount`) stays intact for
    // already-published encodings, and the first post-fork `compress_offheap`
    // lazily rebuilds the dedup hash table from `offheapRefChunks[0..count)`.
    mutex_init(&heap->offheapRefLock);
    heap->offheapHashKeys = NULL;
    heap->offheapHashVals = NULL;
    heap->offheapHashCap = 0U;
}

uint64_t HelixCompressedRefs_SurvivingRadixBytes(const HelixHeap *heap) {
    if (heap == NULL) {
        return 0ULL;
    }
    _Atomic(uintptr_t *) *chunks = atomic_load_explicit(
        &((HelixHeap *)heap)->offheapRefChunks, memory_order_relaxed);
    if (chunks == NULL) {
        return 0ULL;
    }
    uint64_t total =
        (uint64_t)(HELIX_OFFHEAP_RADIX_SIZE * sizeof(_Atomic(uintptr_t *)));
    for (size_t c = 0U; c < HELIX_OFFHEAP_RADIX_SIZE; c++) {
        if (atomic_load_explicit(&chunks[c], memory_order_relaxed) != NULL) {
            total += (uint64_t)(HELIX_OFFHEAP_RADIX_SIZE * sizeof(uintptr_t));
        }
    }
    return total;
}

// =============================================================================
// Cold Off-Heap Compressed-Reference Fallback Table (1M lock-free decode slots)
// =============================================================================
static inline uint32_t offheapHashPtr(uintptr_t ptr, uint32_t mask) {
    uint64_t x = (uint64_t)ptr;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (uint32_t)x & mask;
}

static void offheapHashGrowLocked(HelixHeap *heap, uint32_t newCap) {
    uintptr_t *newKeys = (uintptr_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, newCap, sizeof(uintptr_t));
    uint32_t *newVals = (uint32_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, newCap, sizeof(uint32_t));
    if (newKeys == NULL || newVals == NULL) {
        fprintf(stderr,
                "Fatal error: Helix GC failed to grow compressed off-heap "
                "reference table\n");
        abort();
    }
    uint32_t mask = newCap - 1U;
    for (uint32_t i = 0; i < heap->offheapHashCap; i++) {
        uintptr_t k = heap->offheapHashKeys[i];
        if (k != 0U) {
            uint32_t pos = offheapHashPtr(k, mask);
            while (newKeys[pos] != 0U) {
                pos = (pos + 1U) & mask;
            }
            newKeys[pos] = k;
            newVals[pos] = heap->offheapHashVals[i];
        }
    }
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->offheapHashKeys,
                        (size_t)heap->offheapHashCap * sizeof(uintptr_t));
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->offheapHashVals,
                        (size_t)heap->offheapHashCap * sizeof(uint32_t));
    heap->offheapHashKeys = newKeys;
    heap->offheapHashVals = newVals;
    heap->offheapHashCap = newCap;
}

static void offheapHashRebuildFromRadixLocked(HelixHeap *heap, uint32_t count) {
    uint32_t cap = 256U;
    while (cap < count * 2U + 16U) {
        cap <<= 1;
    }
    uintptr_t *newKeys = (uintptr_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, cap, sizeof(uintptr_t));
    uint32_t *newVals = (uint32_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, cap, sizeof(uint32_t));
    if (newKeys == NULL || newVals == NULL) {
        fprintf(stderr,
                "Fatal error: Helix GC failed to rebuild compressed off-heap "
                "hash table after fork\n");
        abort();
    }
    _Atomic(uintptr_t *) *chunks =
        atomic_load_explicit(&heap->offheapRefChunks, memory_order_acquire);
    uint32_t mask = cap - 1U;
    if (chunks != NULL) {
        for (uint32_t id = 0; id < count; id++) {
            uintptr_t *chunk = atomic_load_explicit(
                &chunks[id >> HELIX_OFFHEAP_RADIX_BITS], memory_order_acquire);
            if (chunk == NULL) {
                continue;
            }
            uintptr_t addr = atomic_load_explicit(
                (_Atomic(uintptr_t) *)&chunk[id & HELIX_OFFHEAP_RADIX_MASK],
                memory_order_acquire);
            if (addr == 0U) {
                continue;
            }
            uint32_t pos = offheapHashPtr(addr, mask);
            while (newKeys[pos] != 0U) {
                if (newKeys[pos] == addr) {
                    break;
                }
                pos = (pos + 1U) & mask;
            }
            if (newKeys[pos] == 0U) {
                newKeys[pos] = addr;
                newVals[pos] = HELIX_COMPRESSED_OFFHEAP_TAG + id;
            }
        }
    }
    heap->offheapHashKeys = newKeys;
    heap->offheapHashVals = newVals;
    heap->offheapHashCap = cap;
}

NOINLINE uint32_t scalanative_GC_helix_compress_offheap(void *ptr) {
    if (ptr == NULL) {
        return 0U;
    }
    HelixHeap *heap = &helixHeap;
    uintptr_t addr = (uintptr_t)ptr;
    // Fast re-check in case caller routed an in-heap or static pointer here.
    if ((addr - heap->heapBase) < heap->heapMaxBytes &&
        (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U) {
        return (uint32_t)((addr - scalanative_GC_helix_heap_decode_base) >>
                          HELIX_COMPRESSED_SHIFT);
    }
    if ((addr - heap->staticBase) < heap->staticSize &&
        (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U) {
        return (uint32_t)((addr - scalanative_GC_helix_static_decode_base) >>
                          HELIX_COMPRESSED_SHIFT);
    }

    mutex_lock(&heap->offheapRefLock);
    uint32_t existingCount =
        atomic_load_explicit(&heap->offheapRefCount, memory_order_relaxed);
    if (UNLIKELY(heap->offheapHashCap == 0U && existingCount > 0U)) {
        offheapHashRebuildFromRadixLocked(heap, existingCount);
    }

    uint32_t cap = heap->offheapHashCap;
    if (cap > 0U) {
        uint32_t mask = cap - 1U;
        uint32_t pos = offheapHashPtr(addr, mask);
        while (heap->offheapHashKeys[pos] != 0U) {
            if (heap->offheapHashKeys[pos] == addr) {
                uint32_t existing = heap->offheapHashVals[pos];
                mutex_unlock(&heap->offheapRefLock);
                return existing;
            }
            pos = (pos + 1U) & mask;
        }
    }

    uint32_t id = existingCount;
    if (UNLIKELY((size_t)id >= HELIX_COMPRESSED_OFFHEAP_MAX_SLOTS)) {
        mutex_unlock(&heap->offheapRefLock);
        fprintf(
            stderr,
            "Fatal error: Helix GC compressed off-heap reference table "
            "exhausted (%u slots); rebuild with GC_HELIX_COMPRESSED_REFS=0\n",
            id);
        abort();
    }

    _Atomic(uintptr_t *) *chunks =
        atomic_load_explicit(&heap->offheapRefChunks, memory_order_relaxed);
    if (UNLIKELY(chunks == NULL)) {
        chunks = (_Atomic(uintptr_t *) *)HelixFootprint_Calloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, HELIX_OFFHEAP_RADIX_SIZE,
            sizeof(_Atomic(uintptr_t *)));
        if (chunks == NULL) {
            mutex_unlock(&heap->offheapRefLock);
            abort();
        }
        atomic_store_explicit(&heap->offheapRefChunks, chunks,
                              memory_order_release);
    }
    uint32_t chunkIdx = id >> HELIX_OFFHEAP_RADIX_BITS;
    uint32_t slotIdx = id & HELIX_OFFHEAP_RADIX_MASK;
    uintptr_t *chunk =
        atomic_load_explicit(&chunks[chunkIdx], memory_order_relaxed);
    if (UNLIKELY(chunk == NULL)) {
        chunk = (uintptr_t *)HelixFootprint_Calloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, HELIX_OFFHEAP_RADIX_SIZE,
            sizeof(uintptr_t));
        if (chunk == NULL) {
            mutex_unlock(&heap->offheapRefLock);
            abort();
        }
        atomic_store_explicit(&chunks[chunkIdx], chunk, memory_order_release);
    }
    atomic_store_explicit((_Atomic(uintptr_t) *)&chunk[slotIdx], addr,
                          memory_order_release);
    atomic_store_explicit(&heap->offheapRefCount, id + 1U,
                          memory_order_release);
    // Full memory fence on the cold new-entry path so a caller's subsequent
    // non-atomic field store of `enc` cannot become globally visible on ARMv8
    // before the radix chunk/entry publication above.
    atomic_thread_fence(memory_order_seq_cst);

    uint32_t enc = HELIX_COMPRESSED_OFFHEAP_TAG + id;
    if (cap == 0U || (id + 1U) * 2U >= cap) {
        offheapHashGrowLocked(heap, cap == 0U ? 256U : cap * 2U);
    }
    uint32_t mask = heap->offheapHashCap - 1U;
    uint32_t pos = offheapHashPtr(addr, mask);
    while (heap->offheapHashKeys[pos] != 0U) {
        pos = (pos + 1U) & mask;
    }
    heap->offheapHashKeys[pos] = addr;
    heap->offheapHashVals[pos] = enc;
    mutex_unlock(&heap->offheapRefLock);
    return enc;
}

NOINLINE void *scalanative_GC_helix_decompress_offheap(uint32_t enc) {
    if (UNLIKELY(enc < HELIX_COMPRESSED_OFFHEAP_TAG)) {
        return (void *)HelixCompressed_Decode(enc);
    }
    HelixHeap *heap = &helixHeap;
    uint32_t id = enc - HELIX_COMPRESSED_OFFHEAP_TAG;
    // Load `offheapRefCount` (acquire) BEFORE `offheapRefChunks` (acquire) to
    // pair strictly with writer's release order: chunks -> chunk -> slot ->
    // count.
    uint32_t count =
        atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire);
    if (LIKELY(id < count)) {
        _Atomic(uintptr_t *) *chunks =
            atomic_load_explicit(&heap->offheapRefChunks, memory_order_acquire);
        if (LIKELY(chunks != NULL)) {
            uintptr_t *chunk = atomic_load_explicit(
                &chunks[id >> HELIX_OFFHEAP_RADIX_BITS], memory_order_acquire);
            if (LIKELY(chunk != NULL)) {
                uintptr_t val = atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&chunk[id & HELIX_OFFHEAP_RADIX_MASK],
                    memory_order_acquire);
                if (LIKELY(val != 0U)) {
                    return (void *)val;
                }
            }
        }
    }
    // Ultra-rare fallback: if the caller loaded `enc` from a relaxed/plain heap
    // field on ARM64 and the relaxed read reordered ahead of `offheapRefCount`,
    // synchronize under `offheapRefLock` for guaranteed visibility.
    mutex_lock(&heap->offheapRefLock);
    void *result = NULL;
    count = atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire);
    if (id < count) {
        _Atomic(uintptr_t *) *chunks =
            atomic_load_explicit(&heap->offheapRefChunks, memory_order_acquire);
        if (chunks != NULL) {
            uintptr_t *chunk = atomic_load_explicit(
                &chunks[id >> HELIX_OFFHEAP_RADIX_BITS], memory_order_acquire);
            if (chunk != NULL) {
                result = (void *)atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&chunk[id & HELIX_OFFHEAP_RADIX_MASK],
                    memory_order_acquire);
            }
        }
    }
    mutex_unlock(&heap->offheapRefLock);
    return result;
}
#else
void HelixCompressedRefs_InitStaticSpan(HelixHeap *heap) {
    mutex_init(&heap->offheapRefLock);
    atomic_init(&heap->offheapRefChunks, NULL);
    atomic_init(&heap->offheapRefCount, 0U);
    heap->offheapHashKeys = NULL;
    heap->offheapHashVals = NULL;
    heap->offheapHashCap = 0U;
    heap->staticBase = 0U;
    heap->staticSize = 0U;
}

void HelixCompressedRefs_Shutdown(HelixHeap *heap) { (void)heap; }

void HelixCompressedRefs_AfterForkChild(HelixHeap *heap) {
    mutex_init(&heap->offheapRefLock);
}

uint64_t HelixCompressedRefs_SurvivingRadixBytes(const HelixHeap *heap) {
    (void)heap;
    return 0ULL;
}
#endif // UINTPTR_MAX == UINT64_MAX

// =============================================================================
// Managed Reference Atomic Operations (compressed or wide slot transparently)
// =============================================================================
NOINLINE void *scalanative_GC_helix_atomic_load_ref(void *slot, int order) {
    memory_order ord = HelixBarrier_DecodeMemoryOrder(order);
    if (ord == memory_order_release || ord == memory_order_acq_rel) {
        ord = memory_order_seq_cst;
    }
    void *val = (void *)HelixSlot_Load(slot, false, ord);
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                     memory_order_acquire) != 0) &&
        val != NULL) {
        val = scalanative_GC_helix_load_barrier(val, slot);
    }
    return val;
}

NOINLINE void scalanative_GC_helix_atomic_store_ref(void *slot, void *val,
                                                    int order) {
    HelixHeap *heap = &helixHeap;
    memory_order ord = HelixBarrier_DecodeMemoryOrder(order);
    if (ord == memory_order_acquire || ord == memory_order_consume ||
        ord == memory_order_acq_rel) {
        ord = memory_order_seq_cst;
    }
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_acquire) != 0)) {
        scalanative_GC_helix_satb_barrier(slot);
    }
    HelixSlot_Store(slot, false, (uintptr_t)val, ord);
    if (val != NULL) {
        HelixBarrier_MarkCardsRange(heap, (uintptr_t)slot, sizeof(HelixRef_t));
    }
}

NOINLINE void *scalanative_GC_helix_atomic_exchange_ref(void *slot, void *val,
                                                        int order) {
    HelixHeap *heap = &helixHeap;
    memory_order ord = HelixBarrier_DecodeMemoryOrder(order);
    // Managed mutators never cross a STW safepoint inside this helper, so
    // `marking_active` (flipped exclusively inside STW) cannot transition 0->1
    // mid-exchange; capture the overwritten value directly from the RMW.
    bool markingActive =
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) != 0;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    uint32_t desiredEnc = HelixCompressed_Encode((uintptr_t)val);
    uint32_t oldEnc =
        atomic_exchange_explicit((_Atomic(uint32_t) *)slot, desiredEnc, ord);
    void *oldVal = (void *)HelixCompressed_Decode(oldEnc);
#else
    uintptr_t oldRaw = atomic_exchange_explicit((_Atomic(uintptr_t) *)slot,
                                                (uintptr_t)val, ord);
    void *oldVal = (void *)oldRaw;
#endif
    if (UNLIKELY(markingActive)) {
        HelixBarrier_RecordSatbUnverifiedVal(heap, oldVal);
    }
    if (val != NULL) {
        HelixBarrier_MarkCardsRange(heap, (uintptr_t)slot, sizeof(HelixRef_t));
    }
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                     memory_order_acquire) != 0) &&
        oldVal != NULL) {
        oldVal = scalanative_GC_helix_load_barrier(oldVal, NULL);
    }
    return oldVal;
}

NOINLINE bool scalanative_GC_helix_atomic_cas_ref(void *slot,
                                                  void **expectedPtr,
                                                  void *desired, int succOrder,
                                                  int failOrder, bool weak) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    HelixHeap *heap = &helixHeap;
    memory_order onSucc = HelixBarrier_DecodeMemoryOrder(succOrder);
    memory_order onFail = HelixBarrier_SanitizeFailOrder(
        HelixBarrier_DecodeMemoryOrder(failOrder));

    _Atomic(void *) *expAtm = (_Atomic(void *) *)expectedPtr;
    uintptr_t origExpected =
        (uintptr_t)atomic_load_explicit(expAtm, memory_order_relaxed);
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                     memory_order_acquire) != 0)) {
        void *oldVal =
            (void *)HelixSlot_Load(slot, false, memory_order_relaxed);
        HelixBarrier_RecordSatbUnverifiedVal(heap, oldVal);
        if (origExpected != 0U && origExpected != (uintptr_t)oldVal) {
            HelixBarrier_RecordSatbUnverifiedVal(heap, (void *)origExpected);
        }
    }

    _Atomic(uint32_t) *atm = (_Atomic(uint32_t) *)slot;
    uint32_t origExpectedEnc = HelixCompressed_Encode(origExpected);
    uint32_t desiredEnc = HelixCompressed_Encode((uintptr_t)desired);
    for (;;) {
        uint32_t curExpectedEnc = origExpectedEnc;
        bool ok = weak ? atomic_compare_exchange_weak_explicit(
                             atm, &curExpectedEnc, desiredEnc, onSucc, onFail)
                       : atomic_compare_exchange_strong_explicit(
                             atm, &curExpectedEnc, desiredEnc, onSucc, onFail);
        if (ok) {
            if (desired != NULL) {
                HelixBarrier_MarkCardsRange(heap, (uintptr_t)slot,
                                            sizeof(uint32_t));
            }
            return true;
        }
        void *witness = (void *)HelixCompressed_Decode(curExpectedEnc);
        if (UNLIKELY(atomic_load_explicit(
                         (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                         memory_order_acquire) != 0) &&
            witness != NULL && HelixHeap_ContainsPtr(heap, witness)) {
            uint32_t rIdx = HelixHeap_RegionIndex(heap, (uintptr_t)witness);
            if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire) != HELIX_CSET_NONE) {
                void *resolved =
                    scalanative_GC_helix_load_barrier(witness, slot);
                if ((uintptr_t)resolved == origExpected &&
                    (resolved != witness || weak)) {
                    continue;
                }
                HelixBarrier_WriteFailedCasExpected(
                    heap, expectedPtr, origExpected, (uintptr_t)resolved);
                return false;
            }
        }
        HelixBarrier_WriteFailedCasExpected(heap, expectedPtr, origExpected,
                                            (uintptr_t)witness);
        return false;
    }
#else
    return scalanative_GC_helix_atomic_cas_intptr(slot, (intptr_t *)expectedPtr,
                                                  (intptr_t)(uintptr_t)desired,
                                                  succOrder, failOrder, weak);
#endif
}

#endif // defined(SCALANATIVE_GC_HELIX)
