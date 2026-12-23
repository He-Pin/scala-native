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

#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Slice header flags. */
#define STACK_FRAME_SLICE_FLAG_NONE      ((uint32_t)0x00U)
#define STACK_FRAME_SLICE_FLAG_IMMUTABLE ((uint32_t)0x01U) /* Image/static slice: skip walk & dirty */
#define STACK_FRAME_SLICE_FLAG_DIRTY     ((uint32_t)0x02U) /* Filled/thawed slice awaiting GC scan */

typedef struct StackFrameSlice {
  _Atomic uintptr_t ip;       /* Resume/return PC; 0 means uninitialized */
  uintptr_t frameBase;        /* Base address of the stack frame payload */
  uint32_t frameSizeBytes;    /* Payload size in bytes */
  _Atomic uint32_t flags;     /* STACK_FRAME_SLICE_FLAG_* */
  struct StackFrameSlice *parent; /* Optional chained parent slice */
} StackFrameSlice;

/*
 * Lookup callback mapping a return/resume PC (`ip`) to a byte offset inside
 * the compact ReferenceMap table. Returns REFMAP_EMPTY_OFFSET when no refs
 * are live at `ip`.
 */
typedef uint32_t (*StackFrameSliceLookupFn)(uintptr_t ip, void *lookupCtx);

/*
 * Initialize a slice header with `ip = 0`.
 * Contract: does NOT zero the frame payload before `ip` is published.
 */
void StackFrameSlice_Init(StackFrameSlice *slice,
                          uintptr_t frameBase,
                          uint32_t frameSizeBytes,
                          uint32_t flags);

/*
 * Publish the return/resume PC `ip` after the frame payload has been written.
 * Issues an explicit STORE_STORE release fence before storing `ip`.
 */
void StackFrameSlice_PublishIP(StackFrameSlice *slice, uintptr_t ip);

/*
 * Mark a mutable slice dirty after filling/copying frames into it.
 * Immutable slices are left untouched.
 */
void StackFrameSlice_AfterFill(StackFrameSlice *slice);

/*
 * Return true if the slice must be walked by GC (non-null, initialized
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
