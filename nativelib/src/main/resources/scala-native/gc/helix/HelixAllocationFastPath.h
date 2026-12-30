#ifndef HELIX_ALLOCATION_FAST_PATH_H
#define HELIX_ALLOCATION_FAST_PATH_H

// Generated code allocates small Helix objects and arrays inline from
// `helixCurrentTlab_storage` (pre-zeroed Young TLAB slice with a single
// 512B-aligned anchor bit set on refill, so zero `allocBitmap` RMWs are needed
// on the fast path) and calls `scalanative_GC_helix_alloc_small_*`,
// `scalanative_GC_alloc_small`, `scalanative_GC_helix_alloc_small_array`, or
// `scalanative_GC_alloc_array` when the allocation does not fit or exceeds
// `SCALANATIVE_HELIX_INLINE_ALLOC_MAX_SIZE`. The build passes the layout
// constants that generated LLVM IR relies on; see `codegen.AllocationFastPath`.

#ifdef SCALANATIVE_HELIX_INLINE_ALLOC
#include <stddef.h>
#include <stdint.h>
#include "objectHeader.h"
#include "HelixConstants.h"
#include "HelixMutator.h"

#define CHECK_HELIX_INLINE_ALLOC(actual, name)                                 \
    _Static_assert((actual) == SCALANATIVE_HELIX_INLINE_ALLOC_##name,          \
                   "generated Helix inline alloc expects another " #name)

CHECK_HELIX_INLINE_ALLOC(offsetof(HelixAllocBuffer, cursor), CURSOR);
CHECK_HELIX_INLINE_ALLOC(offsetof(HelixAllocBuffer, limit), LIMIT);
CHECK_HELIX_INLINE_ALLOC(HELIX_ALLOC_ALIGNMENT, ALIGNMENT);

// PITFALL: Inline TLAB bump checks `start + size <= limit` where unattached
// and STW-retired TLABs have `start == 0, limit == 0`. Requiring
// `HELIX_ALLOC_ALIGNMENT >= 8` and `MAX_SIZE <= 8192` guarantees `size >= 8 >
// 0` (so an empty 0/0 TLAB always takes the slow path) and prevents 64-bit
// `start + size` wraparound on canonical virtual addresses.
_Static_assert(sizeof(uintptr_t) == 8U,
               "Helix inline alloc requires a 64-bit target");
_Static_assert(HELIX_ALLOC_ALIGNMENT >= 8U,
               "Helix inline alloc requires >= 8-byte alignment");
_Static_assert(SCALANATIVE_HELIX_INLINE_ALLOC_MAX_SIZE <= 8192U,
               "Helix inline alloc max size must stay <= 8192 bytes");
_Static_assert(sizeof(ArrayHeader) >= 16U,
               "Helix inline array alloc expects ArrayHeader >= 16 bytes");

#undef CHECK_HELIX_INLINE_ALLOC
#endif

#endif // HELIX_ALLOCATION_FAST_PATH_H
