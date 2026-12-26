#ifndef HELIX_STABLE_REF_H
#define HELIX_STABLE_REF_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "objectHeader.h"
#include "HelixConstants.h"

struct HelixHeap;

// =============================================================================
// Helix Bitmap-Segmented Movable Indirect Root Handles (`StableRef[T]`)
// =============================================================================
// Provides lock-free, O(1) indirect off-heap GC root slots (`void *` handles
// safe to pass through C `void *userdata` callbacks) with ZERO region pinning:
//
// 1. Power-of-two aligned 64-slot blocks (`slots[0..63]` at offset 0):
//    handle -> `(block, slotIdx)` decodes via a single bitmask AND + shift
//    with zero hash table, zero global lock, and zero binary search.
// 2. Lock-free 2-mask slot lifecycle (`activeMask ⊆ claimedMask`):
//    - `create`:  claim `claimedMask` 0->1 -> LVB evacuate `obj` to To-Space
//                 -> store `slots[i] = obj` -> publish `activeMask` 0->1.
//    - `get`:     bitmask decode -> atomic load `slots[i]` -> LVB evacuate +
//                 CAS self-heal if active CSet.
//    - `dispose`: atomic `activeMask` 1->0 (idempotent single-winner guard) ->
//                 atomic exchange `slots[i] = 0` -> Yuasa SATB pre-write
//                 barrier if concurrent Old Mark is active -> clear
//                 `claimedMask` 1->0 -> update non-owning `freeHint`.
// 3. Movable GC root integration:
//    - Init-Young / Init-Group-g STW: evacuates CSet targets directly into
//      To-Space and updates `slots[i]` in place without pinning their regions.
//    - Init-Old-Mark / Full-STW: marks live without pinning.
//    - Finish-Young / Finish-Group-g / Full-STW compaction: updates forwarded
//      pointers so zero CSet or stale addresses survive.
//    - O(1) fast-skip when `head == NULL` (zero overhead when unused).

#define HELIX_STABLE_REF_SLOTS 64U
#define HELIX_STABLE_REF_MAGIC 0x53545246U /* "STRF" */

#if UINTPTR_MAX > 0xFFFFFFFFULL
#define HELIX_STABLE_REF_BLOCK_ALIGN ((size_t)1024U)
#else
#define HELIX_STABLE_REF_BLOCK_ALIGN ((size_t)512U)
#endif

typedef struct HelixStableRefBlock {
    _Atomic(uintptr_t) slots[HELIX_STABLE_REF_SLOTS];
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint64_t) claimedMask;
    _Atomic(uint64_t) activeMask;
    _Atomic(struct HelixStableRefBlock *) next;
    void *rawAlloc;
    uint32_t magic;
} HelixStableRefBlock;

_Static_assert(offsetof(HelixStableRefBlock, slots) == 0U,
               "HelixStableRefBlock.slots must sit at offset 0");
_Static_assert(
    sizeof(HelixStableRefBlock) <= HELIX_STABLE_REF_BLOCK_ALIGN,
    "HelixStableRefBlock must fit within its power-of-two alignment");
_Static_assert((HELIX_STABLE_REF_BLOCK_ALIGN &
                (HELIX_STABLE_REF_BLOCK_ALIGN - 1U)) == 0U,
               "HELIX_STABLE_REF_BLOCK_ALIGN must be a power of two");

typedef struct HelixStableRefRegistry {
    _Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(HelixStableRefBlock *) head;
    _Atomic(HelixStableRefBlock *) freeHint;
    _Atomic(size_t) activeCount;
    _Atomic(uint32_t) blockCount;
} HelixStableRefRegistry;

typedef void (*HelixStableRefRootCb)(struct HelixHeap *heap, Object *obj,
                                     void *userCtx);
typedef void (*HelixStableRefSlotCb)(void *handle, Object *obj, void *userCtx);

static inline bool HelixStableRef_DecodeHandle(void *handle,
                                               HelixStableRefBlock **outBlk,
                                               uint32_t *outIdx) {
    if (UNLIKELY(handle == NULL)) {
        return false;
    }
    uintptr_t addr = (uintptr_t)handle;
    if (UNLIKELY((addr & (sizeof(uintptr_t) - 1U)) != 0U)) {
        return false;
    }
    uintptr_t base = addr & ~(uintptr_t)(HELIX_STABLE_REF_BLOCK_ALIGN - 1U);
    size_t byteOff = (size_t)(addr - base);
    if (UNLIKELY(byteOff >= HELIX_STABLE_REF_SLOTS * sizeof(uintptr_t))) {
        return false;
    }
    HelixStableRefBlock *blk = (HelixStableRefBlock *)base;
    if (UNLIKELY(blk->magic != HELIX_STABLE_REF_MAGIC)) {
        return false;
    }
    *outBlk = blk;
    *outIdx = (uint32_t)(byteOff / sizeof(uintptr_t));
    return true;
}

void HelixStableRef_Init(HelixStableRefRegistry *reg);
void HelixStableRef_Shutdown(HelixStableRefRegistry *reg);

// STW GC root integration (O(1) fast-skip when `reg->head == NULL`).
void HelixStableRef_MarkRootsSTW(struct HelixHeap *heap);
void HelixStableRef_EvacuateCSetRootsSTW(struct HelixHeap *heap,
                                         uint8_t csetTag);
void HelixStableRef_UpdateForwardedSTW(struct HelixHeap *heap, uint8_t csetTag,
                                       uint8_t pinDomainMask);
void HelixStableRef_VisitRootsSTW(struct HelixHeap *heap,
                                  HelixStableRefRootCb onRoot, void *userCtx);
void HelixStableRef_ForEachActiveSTW(struct HelixHeap *heap,
                                     HelixStableRefSlotCb cb, void *userCtx);

#endif // HELIX_STABLE_REF_H
