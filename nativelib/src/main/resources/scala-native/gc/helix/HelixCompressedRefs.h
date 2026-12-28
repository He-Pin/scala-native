#ifndef HELIX_COMPRESSED_REFS_H
#define HELIX_COMPRESSED_REFS_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <stdbool.h>
#include <stddef.h>

// Included by HelixHeap.h immediately after `HelixHeap`, `HelixBarrierState`,
// and `scalanative_GC_helix_state` are declared.

// Lifecycle hooks called from HelixHeap.c (static section discovery, teardown,
// and async-signal-safe post-fork hash-table reset).
void HelixCompressedRefs_InitStaticSpan(HelixHeap *heap);
void HelixCompressedRefs_Shutdown(HelixHeap *heap);
void HelixCompressedRefs_AfterForkChild(HelixHeap *heap);
uint64_t HelixCompressedRefs_SurvivingRadixBytes(const HelixHeap *heap);

// Cold off-heap compressed-reference interning helpers (implemented in
// HelixCompressedRefs.c; invoked only for pointers outside GC heap & static
// sections).
NOINLINE uint32_t scalanative_GC_helix_compress_offheap(void *ptr);
NOINLINE void *scalanative_GC_helix_decompress_offheap(uint32_t enc);

// =============================================================================
// Compressed / Wide Managed Reference Slot Accessors
// =============================================================================
#if UINTPTR_MAX == UINT64_MAX
static inline bool HelixCompressed_IsHeapEnc(uint32_t enc) {
    return (enc - HELIX_COMPRESSED_HEAP_MIN_ENC) <
           (HELIX_COMPRESSED_HEAP_END_ENC - HELIX_COMPRESSED_HEAP_MIN_ENC);
}

static inline uintptr_t HelixCompressed_DecodeHeap(uint32_t enc) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    return (uintptr_t)enc << HELIX_COMPRESSED_SHIFT;
#else
    return scalanative_GC_helix_heap_decode_base +
           ((uintptr_t)enc << HELIX_COMPRESSED_SHIFT);
#endif
}

static inline uintptr_t HelixCompressed_Decode(uint32_t enc) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    if (LIKELY(enc < HELIX_COMPRESSED_OFFHEAP_TAG)) {
        return (uintptr_t)enc << HELIX_COMPRESSED_SHIFT;
    }
#else
    if (enc == 0U) {
        return 0U;
    }
    if (LIKELY(enc < HELIX_COMPRESSED_STATIC_TAG)) {
        return scalanative_GC_helix_heap_decode_base +
               ((uintptr_t)enc << HELIX_COMPRESSED_SHIFT);
    }
    if (LIKELY(enc < HELIX_COMPRESSED_OFFHEAP_TAG)) {
        return scalanative_GC_helix_static_decode_base +
               ((uintptr_t)enc << HELIX_COMPRESSED_SHIFT);
    }
#endif
    return (uintptr_t)scalanative_GC_helix_decompress_offheap(enc);
}

static inline uint32_t HelixCompressed_Encode(uintptr_t addr) {
    if (addr == 0U) {
        return 0U;
    }
    const HelixBarrierState *st = &scalanative_GC_helix_state;
    uintptr_t heapOff = addr - st->heapBase;
    if (LIKELY(heapOff < st->heapSize &&
               (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U)) {
        return (uint32_t)((addr - st->heapDecodeBase) >>
                          HELIX_COMPRESSED_SHIFT);
    }
    uintptr_t staticOff = addr - helixHeap.staticBase;
    if (LIKELY(staticOff < helixHeap.staticSize &&
               (addr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U)) {
        return (uint32_t)((addr - st->staticDecodeBase) >>
                          HELIX_COMPRESSED_SHIFT);
    }
    return scalanative_GC_helix_compress_offheap((void *)addr);
}
#endif // UINTPTR_MAX == UINT64_MAX

static inline size_t HelixSlot_Size(bool isWide) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    return isWide ? sizeof(uintptr_t) : sizeof(uint32_t);
#else
    (void)isWide;
    return sizeof(uintptr_t);
#endif
}

static inline uintptr_t HelixSlot_Load(void *slot, bool isWide,
                                       memory_order ord) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    if (UNLIKELY(isWide)) {
        return atomic_load_explicit((_Atomic(uintptr_t) *)slot, ord);
    }
    uint32_t enc = atomic_load_explicit((_Atomic(uint32_t) *)slot, ord);
    return HelixCompressed_Decode(enc);
#else
    (void)isWide;
    return atomic_load_explicit((_Atomic(uintptr_t) *)slot, ord);
#endif
}

static inline void HelixSlot_Store(void *slot, bool isWide, uintptr_t val,
                                   memory_order ord) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    if (UNLIKELY(isWide)) {
        atomic_store_explicit((_Atomic(uintptr_t) *)slot, val, ord);
        return;
    }
    uint32_t enc = HelixCompressed_Encode(val);
    atomic_store_explicit((_Atomic(uint32_t) *)slot, enc, ord);
#else
    (void)isWide;
    atomic_store_explicit((_Atomic(uintptr_t) *)slot, val, ord);
#endif
}

// Internal GC forwarding/self-healing CAS on in-heap slots only (`expected` is
// a From-Space heap pointer; failure means another worker/mutator already
// updated the slot, so the witness is intentionally ignored).
static inline bool HelixSlot_CasStrong(void *slot, bool isWide,
                                       uintptr_t expected, uintptr_t desired,
                                       memory_order succ, memory_order fail) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    if (UNLIKELY(isWide)) {
        uintptr_t exp = expected;
        return atomic_compare_exchange_strong_explicit(
            (_Atomic(uintptr_t) *)slot, &exp, desired, succ, fail);
    }
    uint32_t expEnc = HelixCompressed_Encode(expected);
    uint32_t desEnc = HelixCompressed_Encode(desired);
    return atomic_compare_exchange_strong_explicit((_Atomic(uint32_t) *)slot,
                                                   &expEnc, desEnc, succ, fail);
#else
    (void)isWide;
    uintptr_t exp = expected;
    return atomic_compare_exchange_strong_explicit((_Atomic(uintptr_t) *)slot,
                                                   &exp, desired, succ, fail);
#endif
}

#endif // defined(SCALANATIVE_GC_HELIX)

#endif // HELIX_COMPRESSED_REFS_H
