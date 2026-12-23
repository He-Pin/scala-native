/*
 * StackFrameSlice.c - GC-agnostic continuation / copied stack-frame slice.
 *
 * License: Apache-2.0
 */

#include "StackFrameSlice.h"

void StackFrameSlice_Init(StackFrameSlice *slice,
                          uintptr_t frameBase,
                          uint32_t frameSizeBytes,
                          uint32_t flags) {
  if (slice == NULL) {
    return;
  }
  /* Intentionally do NOT zero frame payload before `ip` publish. */
  slice->frameBase = frameBase;
  slice->frameSizeBytes = frameSizeBytes;
  slice->parent = NULL;
  SFS_ATOMIC_STORE_REL(&slice->flags, flags);
  SFS_ATOMIC_STORE_REL(&slice->ip, (uintptr_t)0U);
}

void StackFrameSlice_BeginFill(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  SFS_ATOMIC_STORE_REL(&slice->ip, (uintptr_t)0U);
}

void StackFrameSlice_PublishIP(StackFrameSlice *slice, uintptr_t ip) {
  if (slice == NULL) {
    return;
  }
  /* Single release store orders prior payload writes before `ip` becomes
   * observable to any collector thread performing an acquire load of `ip`. */
  SFS_ATOMIC_STORE_REL(&slice->ip, ip);
}

void StackFrameSlice_AfterFill(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  uint32_t cur = SFS_ATOMIC_LOAD_ACQ(&slice->flags);
  if ((cur & STACK_FRAME_SLICE_FLAG_IMMUTABLE) != 0U) {
    return;
  }
  (void)SFS_ATOMIC_FETCH_OR_REL(&slice->flags, STACK_FRAME_SLICE_FLAG_DIRTY);
}

bool StackFrameSlice_ConsumeDirty(StackFrameSlice *slice) {
  if (slice == NULL) {
    return false;
  }
  uint32_t cur = SFS_ATOMIC_LOAD_ACQ(&slice->flags);
  if ((cur & STACK_FRAME_SLICE_FLAG_IMMUTABLE) != 0U) {
    return false;
  }
  uint32_t prev = SFS_ATOMIC_FETCH_AND_ACQ_REL(
      &slice->flags, (uint32_t)(~STACK_FRAME_SLICE_FLAG_DIRTY));
  return (prev & STACK_FRAME_SLICE_FLAG_DIRTY) != 0U;
}

static uintptr_t load_walkable_ip(const StackFrameSlice *slice) {
  if (slice == NULL) {
    return (uintptr_t)0U;
  }
  /* Acquire-load `ip` FIRST to synchronize-with PublishIP's release store,
   * THEN acquire-load `flags`. */
  uintptr_t ip = SFS_ATOMIC_LOAD_ACQ(&slice->ip);
  if (ip == (uintptr_t)0U) {
    return (uintptr_t)0U;
  }
  uint32_t flags = SFS_ATOMIC_LOAD_ACQ(&slice->flags);
  if ((flags & STACK_FRAME_SLICE_FLAG_IMMUTABLE) != 0U) {
    return (uintptr_t)0U;
  }
  return ip;
}

bool StackFrameSlice_ShouldWalk(const StackFrameSlice *slice) {
  return load_walkable_ip(slice) != (uintptr_t)0U;
}

int StackFrameSlice_WalkRefs(const StackFrameSlice *slice,
                             const uint8_t *refMapTable,
                             uint32_t refMapTableSize,
                             StackFrameSliceLookupFn ipToRefMapFn,
                             void *lookupCtx,
                             ReferenceMapSlotVisitor slotVisitor,
                             ReferenceMapDerivedVisitor derivedVisitor,
                             void *visitorCtx) {
  uintptr_t ip = load_walkable_ip(slice);
  if (ip == (uintptr_t)0U) {
    return REFMAP_OK;
  }
  if (ipToRefMapFn == NULL) {
    return REFMAP_ERR_ARG;
  }
  uint32_t mapOffset = ipToRefMapFn(ip, lookupCtx);
  if (mapOffset == REFMAP_EMPTY_OFFSET) {
    return REFMAP_OK;
  }
  if (mapOffset == REFMAP_LOOKUP_UNKNOWN) {
    return REFMAP_ERR_NOT_FOUND;
  }
  return ReferenceMap_WalkBounded(refMapTable, refMapTableSize, mapOffset,
                                  slice->frameBase, slice->frameSizeBytes,
                                  slotVisitor, derivedVisitor, visitorCtx);
}
