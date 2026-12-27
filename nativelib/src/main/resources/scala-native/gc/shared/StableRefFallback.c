#if !defined(SCALANATIVE_GC_HELIX)

#include "shared/ScalaNativeGC.h"
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

// =============================================================================
// Shared Scoped Pin (No-Op) & Bitmap-Segmented StableRef for Non-Moving GCs
// (Immix, Commix, Boehm, None)
// =============================================================================
// Non-moving collectors never relocate objects, so `pin_scoped` is a pure
// pass-through. `StableRef` uses the same 64-slot power-of-two aligned
// lock-free slab registered once per block via `scalanative_GC_add_roots`
// (64x fewer root ranges than per-handle registration, O(1) bitmask decode).

#define SN_STABLE_REF_SLOTS 64U
#define SN_STABLE_REF_MAGIC 0x53545246U /* "STRF" */

#if UINTPTR_MAX > 0xFFFFFFFFULL
#define SN_STABLE_REF_BLOCK_ALIGN ((size_t)1024U)
#else
#define SN_STABLE_REF_BLOCK_ALIGN ((size_t)512U)
#endif

typedef struct SNStableRefBlock {
    _Atomic(uintptr_t) slots[SN_STABLE_REF_SLOTS];
    _Alignas(64) _Atomic(uint64_t) claimedMask;
    _Atomic(uint64_t) activeMask;
    _Atomic(struct SNStableRefBlock *) next;
    void *rawAlloc;
    uint32_t magic;
} SNStableRefBlock;

_Static_assert(offsetof(SNStableRefBlock, slots) == 0U,
               "SNStableRefBlock.slots must sit at offset 0");
_Static_assert(sizeof(SNStableRefBlock) <= SN_STABLE_REF_BLOCK_ALIGN,
               "SNStableRefBlock must fit within its power-of-two alignment");

static _Atomic(SNStableRefBlock *) snStableRefHead = NULL;
static _Atomic(SNStableRefBlock *) snStableRefFreeHint = NULL;

static inline unsigned snStableRefCtz64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (unsigned)__builtin_ctzll(x);
#else
    unsigned n = 0U;
    while ((x & 1ULL) == 0ULL) {
        x >>= 1;
        n++;
    }
    return n;
#endif
}

static inline bool snStableRefDecode(void *handle, SNStableRefBlock **outBlk,
                                     uint32_t *outIdx) {
    if (handle == NULL) {
        return false;
    }
    uintptr_t addr = (uintptr_t)handle;
    if ((addr & (sizeof(uintptr_t) - 1U)) != 0U) {
        return false;
    }
    uintptr_t base = addr & ~(uintptr_t)(SN_STABLE_REF_BLOCK_ALIGN - 1U);
    size_t byteOff = (size_t)(addr - base);
    if (byteOff >= SN_STABLE_REF_SLOTS * sizeof(uintptr_t)) {
        return false;
    }
    SNStableRefBlock *blk = (SNStableRefBlock *)base;
    if (blk->magic != SN_STABLE_REF_MAGIC) {
        return false;
    }
    *outBlk = blk;
    *outIdx = (uint32_t)(byteOff / sizeof(uintptr_t));
    return true;
}

static bool snStableRefTryClaimInBlock(SNStableRefBlock *blk,
                                       uint32_t *outIdx) {
    uint64_t mask =
        atomic_load_explicit(&blk->claimedMask, memory_order_acquire);
    while (mask != ~0ULL) {
        uint32_t idx = (uint32_t)snStableRefCtz64(~mask);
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

static SNStableRefBlock *snStableRefAllocBlockAndClaim0(void) {
    const size_t align = SN_STABLE_REF_BLOCK_ALIGN;
    void *raw = calloc(1U, sizeof(SNStableRefBlock) + align);
    if (raw == NULL) {
        return NULL;
    }
    uintptr_t aligned =
        ((uintptr_t)raw + align - 1U) & ~(uintptr_t)(align - 1U);
    SNStableRefBlock *blk = (SNStableRefBlock *)aligned;
    for (uint32_t i = 0U; i < SN_STABLE_REF_SLOTS; i++) {
        atomic_init(&blk->slots[i], 0U);
    }
    atomic_init(&blk->claimedMask, 1ULL);
    atomic_init(&blk->activeMask, 0ULL);
    blk->rawAlloc = raw;
    blk->magic = SN_STABLE_REF_MAGIC;

    // Register the entire 64-slot array once as a GC root range BEFORE
    // publishing slots into it.
    scalanative_GC_add_roots((void *)&blk->slots[0],
                             (void *)&blk->slots[SN_STABLE_REF_SLOTS]);

    SNStableRefBlock *oldHead =
        atomic_load_explicit(&snStableRefHead, memory_order_acquire);
    for (;;) {
        atomic_store_explicit(&blk->next, oldHead, memory_order_relaxed);
        if (atomic_compare_exchange_weak_explicit(&snStableRefHead, &oldHead,
                                                  blk, memory_order_release,
                                                  memory_order_acquire)) {
            break;
        }
    }
    atomic_store_explicit(&snStableRefFreeHint, blk, memory_order_release);
    return blk;
}

void scalanative_GC_shutdown(void) {
    atomic_store_explicit(&snStableRefFreeHint, NULL, memory_order_release);
    SNStableRefBlock *cur =
        atomic_exchange_explicit(&snStableRefHead, NULL, memory_order_acq_rel);
    while (cur != NULL) {
        SNStableRefBlock *next =
            atomic_load_explicit(&cur->next, memory_order_acquire);
        scalanative_GC_remove_roots((void *)&cur->slots[0],
                                    (void *)&cur->slots[SN_STABLE_REF_SLOTS]);
        cur->magic = 0U;
        free(cur->rawAlloc);
        cur = next;
    }
}

void *scalanative_GC_pin_scoped(void *obj) { return obj; }

void scalanative_GC_unpin_scoped(void *pinnedObj) { (void)pinnedObj; }

void *scalanative_GC_stable_ref_create(void *obj) {
    if (obj == NULL) {
        return NULL;
    }
    uint32_t slotIdx = 0U;
    SNStableRefBlock *blk = NULL;
    SNStableRefBlock *hint =
        atomic_load_explicit(&snStableRefFreeHint, memory_order_acquire);
    if (hint != NULL && snStableRefTryClaimInBlock(hint, &slotIdx)) {
        blk = hint;
    } else {
        for (SNStableRefBlock *cur =
                 atomic_load_explicit(&snStableRefHead, memory_order_acquire);
             cur != NULL;
             cur = atomic_load_explicit(&cur->next, memory_order_acquire)) {
            if (cur == hint) {
                continue;
            }
            if (snStableRefTryClaimInBlock(cur, &slotIdx)) {
                blk = cur;
                atomic_store_explicit(&snStableRefFreeHint, cur,
                                      memory_order_release);
                break;
            }
        }
        if (blk == NULL) {
            blk = snStableRefAllocBlockAndClaim0();
            if (blk == NULL) {
                return NULL;
            }
            slotIdx = 0U;
        }
    }

    atomic_store_explicit(&blk->slots[slotIdx], (uintptr_t)obj,
                          memory_order_release);
    atomic_fetch_or_explicit(&blk->activeMask, 1ULL << slotIdx,
                             memory_order_seq_cst);
    return (void *)&blk->slots[slotIdx];
}

void *scalanative_GC_stable_ref_get(void *handle) {
    SNStableRefBlock *blk = NULL;
    uint32_t slotIdx = 0U;
    if (!snStableRefDecode(handle, &blk, &slotIdx)) {
        return NULL;
    }
    return (void *)atomic_load_explicit(&blk->slots[slotIdx],
                                        memory_order_acquire);
}

void scalanative_GC_stable_ref_dispose(void *handle) {
    SNStableRefBlock *blk = NULL;
    uint32_t slotIdx = 0U;
    if (!snStableRefDecode(handle, &blk, &slotIdx)) {
        return;
    }
    uint64_t bit = 1ULL << slotIdx;
    uint64_t prevActive =
        atomic_fetch_and_explicit(&blk->activeMask, ~bit, memory_order_acq_rel);
    if ((prevActive & bit) == 0ULL) {
        return;
    }
    atomic_store_explicit(&blk->slots[slotIdx], 0U, memory_order_release);
    atomic_fetch_and_explicit(&blk->claimedMask, ~bit, memory_order_release);
    atomic_store_explicit(&snStableRefFreeHint, blk, memory_order_release);
}

#endif // !defined(SCALANATIVE_GC_HELIX)
