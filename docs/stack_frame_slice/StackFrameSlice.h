/*
 * StackFrameSlice.h - GC-agnostic continuation / copied stack-frame slice.
 *
 * License: Apache-2.0
 * Clean-room design intended to work identically across Commix, Immix, and
 * Helix collectors via visitor callbacks (read-only scanning or in-place
 * pointer relocation).
 */

#ifndef SCALANATIVE_STACK_FRAME_SLICE_H
#define SCALANATIVE_STACK_FRAME_SLICE_H

#include "ReferenceMap.h"

#include <stdbool.h>
#include <stdint.h>

/* Portable atomic helpers across C11, C++17, C99 (GCC/Clang), and MSVC. */
#if defined(__cplusplus)
#include <atomic>
#define SFS_ATOMIC(T) std::atomic<T>
#define SFS_ATOMIC_LOAD_ACQ(ptr) \
  ((ptr)->load(std::memory_order_acquire))
#define SFS_ATOMIC_STORE_REL(ptr, val) \
  ((ptr)->store((val), std::memory_order_release))
#define SFS_ATOMIC_FETCH_OR_REL(ptr, mask) \
  ((ptr)->fetch_or((mask), std::memory_order_release))
#define SFS_ATOMIC_FETCH_AND_ACQ_REL(ptr, mask) \
  ((ptr)->fetch_and((mask), std::memory_order_acq_rel))
#elif defined(__STDC_VERSION__) && (__STDC_VERSION__ >= 201112L) && \
    !defined(__STDC_NO_ATOMICS__)
#include <stdatomic.h>
#define SFS_ATOMIC(T) _Atomic T
#define SFS_ATOMIC_LOAD_ACQ(ptr) \
  atomic_load_explicit((ptr), memory_order_acquire)
#define SFS_ATOMIC_STORE_REL(ptr, val) \
  atomic_store_explicit((ptr), (val), memory_order_release)
#define SFS_ATOMIC_FETCH_OR_REL(ptr, mask) \
  atomic_fetch_or_explicit((ptr), (mask), memory_order_release)
#define SFS_ATOMIC_FETCH_AND_ACQ_REL(ptr, mask) \
  atomic_fetch_and_explicit((ptr), (mask), memory_order_acq_rel)
#elif defined(__GNUC__) || defined(__clang__)
#define SFS_ATOMIC(T) T
#define SFS_ATOMIC_LOAD_ACQ(ptr) \
  __atomic_load_n((ptr), __ATOMIC_ACQUIRE)
#define SFS_ATOMIC_STORE_REL(ptr, val) \
  __atomic_store_n((ptr), (val), __ATOMIC_RELEASE)
#define SFS_ATOMIC_FETCH_OR_REL(ptr, mask) \
  __atomic_fetch_or((ptr), (mask), __ATOMIC_RELEASE)
#define SFS_ATOMIC_FETCH_AND_ACQ_REL(ptr, mask) \
  __atomic_fetch_and((ptr), (mask), __ATOMIC_ACQ_REL)
#elif defined(_MSC_VER)
#include <intrin.h>
#define SFS_ATOMIC(T) volatile T
#define SFS_ATOMIC_LOAD_ACQ(ptr) (*(ptr))
#define SFS_ATOMIC_STORE_REL(ptr, val) \
  do { _WriteBarrier(); *(ptr) = (val); } while (0)
#define SFS_ATOMIC_FETCH_OR_REL(ptr, mask) \
  ((uint32_t)_InterlockedOr((volatile long *)(ptr), (long)(mask)))
#define SFS_ATOMIC_FETCH_AND_ACQ_REL(ptr, mask) \
  ((uint32_t)_InterlockedAnd((volatile long *)(ptr), (long)(mask)))
#else
#error "Unsupported compiler: atomics required for StackFrameSlice.h"
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Slice header flags. */
#define STACK_FRAME_SLICE_FLAG_NONE      ((uint32_t)0x00U)
#define STACK_FRAME_SLICE_FLAG_IMMUTABLE ((uint32_t)0x01U) /* Image/static slice: skip walk & dirty */
#define STACK_FRAME_SLICE_FLAG_DIRTY     ((uint32_t)0x02U) /* Filled/thawed slice awaiting GC scan */

typedef struct StackFrameSlice {
  SFS_ATOMIC(uintptr_t) ip;       /* Resume/return PC; 0 means unpublished */
  uintptr_t frameBase;            /* Base address of the stack frame payload */
  uint32_t frameSizeBytes;        /* Payload size in bytes */
  SFS_ATOMIC(uint32_t) flags;     /* STACK_FRAME_SLICE_FLAG_* */
  struct StackFrameSlice *parent; /* Optional chained parent slice */
} StackFrameSlice;

/*
 * Lookup callback mapping a return/resume PC (`ip`) to a byte offset inside
 * the compact ReferenceMap table. Returns:
 *   - valid pool byte offset (including 0) when live refs exist
 *   - REFMAP_EMPTY_OFFSET when `ip` is a precise safepoint with zero live refs
 *   - REFMAP_LOOKUP_UNKNOWN when `ip` is unknown (e.g. C/FFI frame)
 */
typedef uint32_t (*StackFrameSliceLookupFn)(uintptr_t ip, void *lookupCtx);

/*
 * Initialize a slice header with `ip = 0` using explicit atomic stores.
 * Contract: does NOT zero the frame payload before `ip` is published.
 */
void StackFrameSlice_Init(StackFrameSlice *slice,
                          uintptr_t frameBase,
                          uint32_t frameSizeBytes,
                          uint32_t flags);

/*
 * Unpublish `ip = 0` with release ordering before overwriting the payload.
 */
void StackFrameSlice_BeginFill(StackFrameSlice *slice);

/*
 * Publish the return/resume PC `ip` after the frame payload has been written.
 * A single release store ensures prior payload writes are visible to any
 * collector thread that acquire-loads a non-zero `ip`.
 */
void StackFrameSlice_PublishIP(StackFrameSlice *slice, uintptr_t ip);

/*
 * Mark a mutable slice dirty after filling/copying frames into it.
 * Immutable slices are left untouched.
 */
void StackFrameSlice_AfterFill(StackFrameSlice *slice);

/*
 * Atomically clear STACK_FRAME_SLICE_FLAG_DIRTY (acq_rel ordering).
 * Returns true if DIRTY was set before clearing; false for NULL, immutable,
 * or already-clean slices.
 */
bool StackFrameSlice_ConsumeDirty(StackFrameSlice *slice);

/*
 * Return true if the slice must be walked by GC (non-null, published
 * `ip != 0`, and not marked IMMUTABLE).
 */
bool StackFrameSlice_ShouldWalk(const StackFrameSlice *slice);

/*
 * Zero-allocation walker for both read-only scanning (Commix/Immix) and
 * in-place pointer updating/relocation (Helix) via `slotVisitor` and optional
 * `derivedVisitor`.
 */
int StackFrameSlice_WalkRefs(const StackFrameSlice *slice,
                             const uint8_t *refMapTable,
                             uint32_t refMapTableSize,
                             StackFrameSliceLookupFn ipToRefMapFn,
                             void *lookupCtx,
                             ReferenceMapSlotVisitor slotVisitor,
                             ReferenceMapDerivedVisitor derivedVisitor,
                             void *visitorCtx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_STACK_FRAME_SLICE_H */
