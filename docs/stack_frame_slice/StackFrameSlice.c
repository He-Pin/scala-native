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
  atomic_init(&slice->ip, (uintptr_t)0U);
  slice->frameBase = frameBase;
  slice->frameSizeBytes = frameSizeBytes;
  atomic_init(&slice->flags, flags);
  slice->parent = NULL;
}

void StackFrameSlice_PublishIP(StackFrameSlice *slice, uintptr_t ip) {
  if (slice == NULL) {
    return;
  }
  /* Explicit STORE_STORE release fence ensures frame payload writes are visible
   * before `ip` becomes observable to any collector thread. */
  atomic_thread_fence(memory_order_release);
  atomic_store_explicit(&slice->ip, ip, memory_order_release);
}

void StackFrameSlice_AfterFill(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  uint32_t cur = atomic_load_explicit(&slice->flags, memory_order_acquire);
  if ((cur & STACK_FRAME_SLICE_FLAG_IMMUTABLE) != 0U) {
    return;
  }
  atomic_fetch_or_explicit(&slice->flags, STACK_FRAME_SLICE_FLAG_DIRTY,
                           memory_order_release);
}

static uintptr_t load_walkable_ip(const StackFrameSlice *slice) {
  if (slice == NULL) {
    return (uintptr_t)0U;
  }
  uint32_t flags = atomic_load_explicit(&slice->flags, memory_order_acquire);
  if ((flags & STACK_FRAME_SLICE_FLAG_IMMUTABLE) != 0U) {
    return (uintptr_t)0U;
  }
  /* Acquire pairs with StackFrameSlice_PublishIP's release fence + store. */
  return atomic_load_explicit(&slice->ip, memory_order_acquire);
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
  return ReferenceMap_WalkBounded(refMapTable, refMapTableSize, mapOffset,
                                  slice->frameBase, slice->frameSizeBytes,
                                  slotVisitor, derivedVisitor, visitorCtx);
}
