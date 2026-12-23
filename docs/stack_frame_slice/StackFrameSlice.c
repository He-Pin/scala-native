/*
 * StackFrameSlice.c - GC-agnostic continuation / copied stack-frame slice (v2).
 *
 * License: Apache-2.0
 */

#include "StackFrameSlice.h"

static intptr_t compute_self_rel(const StackFrameSlice *slice,
                                 uintptr_t payloadAddr) {
  if (payloadAddr == (uintptr_t)0U) {
    return 0;
  }
  uintptr_t selfAddr = (uintptr_t)slice;
  uintptr_t diff = payloadAddr - selfAddr;
  intptr_t rel = 0;
  memcpy(&rel, &diff, sizeof(rel));
  return rel;
}

uintptr_t StackFrameSlice_PayloadBase(const StackFrameSlice *slice) {
  if (slice == NULL || slice->payloadRef == 0) {
    return (uintptr_t)0U;
  }
  uintptr_t selfAddr = (uintptr_t)slice;
  uintptr_t urel = 0U;
  memcpy(&urel, &slice->payloadRef, sizeof(urel));
  return selfAddr + urel;
}

void StackFrameSlice_Init(StackFrameSlice *slice,
                          uintptr_t payloadAddr,
                          uint32_t payloadSizeBytes,
                          uint32_t flags,
                          void *parentSliceObj) {
  if (slice == NULL) {
    return;
  }
  /* Intentionally do NOT zero frame payload before `ip` is published. */
  slice->payloadRef = compute_self_rel(slice, payloadAddr);
  slice->payloadSizeBytes = payloadSizeBytes;
  slice->parentSliceObj = parentSliceObj;
  memset(slice->topRegSaveSlots, 0, sizeof(slice->topRegSaveSlots));
  uint32_t initFlags = (flags & ~SFS_STATE_MASK) | SFS_STATE_UNPUBLISHED;
  SFS_STORE_RELAXED(&slice->flags, initFlags);
  SFS_STORE_RELEASE(&slice->ip, (uintptr_t)0U);
}

void StackFrameSlice_BeginModify(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  for (;;) {
    uint32_t cur = SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st == SFS_STATE_GC_BUSY || st == SFS_STATE_MODIFYING) {
      SFS_CPU_PAUSE();
      continue;
    }
    uint32_t desired = (cur & ~SFS_STATE_MASK) | SFS_STATE_MODIFYING;
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, desired)) {
      SFS_STORE_RELEASE(&slice->ip, (uintptr_t)0U);
      return;
    }
  }
}

void StackFrameSlice_Publish(StackFrameSlice *slice,
                             uintptr_t ip,
                             bool markDirty,
                             StackFrameSliceWriteBarrierFn writeBarrierFn,
                             void *wbCtx) {
  if (slice == NULL) {
    return;
  }
  for (;;) {
    uint32_t cur = SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t next = (cur & ~SFS_STATE_MASK) | SFS_STATE_PUBLISHED;
    if (markDirty && (cur & SFS_FLAG_IMMUTABLE) == 0U) {
      next |= SFS_FLAG_DIRTY;
    }
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, next)) {
      break;
    }
  }
  /* Single release store orders payload + flags writes before `ip` publish. */
  SFS_STORE_RELEASE(&slice->ip, ip);
  if (writeBarrierFn != NULL && slice->parentSliceObj != NULL) {
    writeBarrierFn(slice, slice->parentSliceObj, wbCtx);
  }
}

static uintptr_t load_walkable_ip(const StackFrameSlice *slice) {
  if (slice == NULL) {
    return (uintptr_t)0U;
  }
  /* Acquire-load `ip` FIRST to synchronize-with Publish's release store,
   * THEN acquire-load `flags`. */
  uintptr_t ip = SFS_LOAD_ACQUIRE(&slice->ip);
  if (ip == (uintptr_t)0U) {
    return (uintptr_t)0U;
  }
  uint32_t flags = SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & SFS_FLAG_IMMUTABLE) != 0U) {
    return (uintptr_t)0U;
  }
  return ip;
}

bool StackFrameSlice_ShouldWalk(const StackFrameSlice *slice) {
  return load_walkable_ip(slice) != (uintptr_t)0U;
}

bool StackFrameSlice_ConsumeDirty(StackFrameSlice *slice) {
  if (slice == NULL) {
    return false;
  }
  uint32_t cur = SFS_LOAD_ACQUIRE(&slice->flags);
  if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
    return false;
  }
  uint32_t prev = SFS_FETCH_AND_ACQ_REL(&slice->flags, (uint32_t)(~SFS_FLAG_DIRTY));
  return (prev & SFS_FLAG_DIRTY) != 0U;
}

void StackFrameSlice_VisitHeaderRefs(StackFrameSlice *slice,
                                     ReferenceMapSlotVisitor slotVisitor,
                                     void *ctx) {
  if (slice == NULL || slotVisitor == NULL) {
    return;
  }
  if (slice->parentSliceObj != NULL) {
    slotVisitor(&slice->parentSliceObj,
                (int32_t)offsetof(StackFrameSlice, parentSliceObj),
                false, false, ctx);
  }
}

static int walk_chain_frames(StackFrameSlice *slice,
                             uintptr_t initialIP,
                             const uint8_t *refMapTable,
                             uint32_t refMapTableSize,
                             StackFrameSliceLookupFn lookupFn,
                             void *lookupCtx,
                             StackFrameConservativeFallbackFn fallbackFn,
                             void *fallbackCtx,
                             ReferenceMapWalkMode mode,
                             ReferenceMapSlotVisitor slotVisitor,
                             ReferenceMapDerivedObserver derivedObserver,
                             void *visitorCtx,
                             uint32_t *outFramesWalked) {
  if (outFramesWalked != NULL) {
    *outFramesWalked = 0U;
  }
  if (lookupFn == NULL) {
    return REFMAP_ERR_ARG;
  }

  uintptr_t curSp = StackFrameSlice_PayloadBase(slice);
  if (curSp == (uintptr_t)0U ||
      slice->payloadSizeBytes > UINTPTR_MAX - curSp) {
    return REFMAP_ERR_BOUNDS;
  }
  uintptr_t sliceEnd = curSp + (uintptr_t)slice->payloadSizeBytes;
  uintptr_t curIP = initialIP;

  void *regAddrs[REFMAP_MAX_CSR_REGS];
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    regAddrs[r] = &slice->topRegSaveSlots[r];
  }

  uint32_t framesWalked = 0U;
  while (curIP != (uintptr_t)0U) {
    if (framesWalked >= SFS_MAX_FRAMES_PER_SLICE) {
      return SFS_ERR_LOOP;
    }
    uintptr_t strippedIP = SFS_StripCodePtr(curIP);
    SafepointFrameInfo info;
    memset(&info, 0, sizeof(info));
    StackFrameLookupStatus status = lookupFn(strippedIP, &info, lookupCtx);

    if (status == SFS_LOOKUP_UNKNOWN) {
      if (fallbackFn == NULL) {
        return REFMAP_ERR_UNKNOWN_IP;
      }
      uint32_t remaining = (uint32_t)(sliceEnd - curSp);
      int frc = fallbackFn(curSp, remaining, strippedIP, fallbackCtx);
      if (frc != REFMAP_OK) {
        return frc;
      }
      framesWalked++;
      break;
    }

    /* Strict forward-progress & bounds guard. */
    if (info.frameSizeBytes > (uint32_t)(sliceEnd - curSp)) {
      return REFMAP_ERR_BOUNDS;
    }
    if (info.callerReturnIP != (uintptr_t)0U) {
      if (info.callerSpDeltaBytes == 0U ||
          info.callerSpDeltaBytes < info.frameSizeBytes ||
          info.callerSpDeltaBytes > (uint32_t)(sliceEnd - curSp)) {
        return SFS_ERR_LOOP;
      }
    }

    int rc = ReferenceMap_WalkBounded(
        refMapTable, refMapTableSize, info.mapOffset, curSp,
        info.frameSizeBytes, regAddrs, REFMAP_MAX_CSR_REGS, mode,
        slotVisitor, derivedObserver, visitorCtx);
    if (rc != REFMAP_OK) {
      return rc;
    }
    framesWalked++;

    if (info.callerReturnIP == (uintptr_t)0U) {
      break;
    }

    /* Advance to caller frame and redirect CSR save addresses if provided. */
    curSp += (uintptr_t)info.callerSpDeltaBytes;
    curIP = info.callerReturnIP;
    uint32_t callerRemaining = (uint32_t)(sliceEnd - curSp);
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((info.csrPresentMask & (1U << r)) != 0U) {
        if (info.csrSaveOffsets[r] > callerRemaining ||
            (callerRemaining - info.csrSaveOffsets[r]) < sizeof(uintptr_t)) {
          return REFMAP_ERR_BOUNDS;
        }
        regAddrs[r] = (void *)(curSp + (uintptr_t)info.csrSaveOffsets[r]);
      }
    }
  }

  if (outFramesWalked != NULL) {
    *outFramesWalked = framesWalked;
  }
  return REFMAP_OK;
}

int StackFrameSlice_WalkChainSTW(const StackFrameSlice *slice,
                                 const uint8_t *refMapTable,
                                 uint32_t refMapTableSize,
                                 StackFrameSliceLookupFn lookupFn,
                                 void *lookupCtx,
                                 StackFrameConservativeFallbackFn fallbackFn,
                                 void *fallbackCtx,
                                 ReferenceMapWalkMode mode,
                                 ReferenceMapSlotVisitor slotVisitor,
                                 ReferenceMapDerivedObserver derivedObserver,
                                 void *visitorCtx,
                                 uint32_t *outFramesWalked) {
  if (outFramesWalked != NULL) {
    *outFramesWalked = 0U;
  }
  uintptr_t ip = load_walkable_ip(slice);
  if (ip == (uintptr_t)0U) {
    return REFMAP_OK;
  }
  return walk_chain_frames((StackFrameSlice *)slice, ip, refMapTable,
                           refMapTableSize, lookupFn, lookupCtx, fallbackFn,
                           fallbackCtx, mode, slotVisitor, derivedObserver,
                           visitorCtx, outFramesWalked);
}

int StackFrameSlice_WalkChainConcurrent(
    StackFrameSlice *slice,
    const uint8_t *refMapTable,
    uint32_t refMapTableSize,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    StackFrameConservativeFallbackFn fallbackFn,
    void *fallbackCtx,
    ReferenceMapWalkMode mode,
    ReferenceMapSlotVisitor slotVisitor,
    ReferenceMapDerivedObserver derivedObserver,
    void *visitorCtx,
    uint32_t *outFramesWalked) {
  if (outFramesWalked != NULL) {
    *outFramesWalked = 0U;
  }
  uintptr_t ip = load_walkable_ip(slice);
  if (ip == (uintptr_t)0U) {
    return REFMAP_OK;
  }

  /* Atomically transition PUBLISHED -> GC_BUSY. */
  uint32_t cur = SFS_LOAD_ACQUIRE(&slice->flags);
  if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
    return REFMAP_OK;
  }
  if ((cur & SFS_STATE_MASK) != SFS_STATE_PUBLISHED) {
    return SFS_ERR_BUSY;
  }
  uint32_t busy = (cur & ~SFS_STATE_MASK) | SFS_STATE_GC_BUSY;
  if (!SFS_CAS_ACQ_REL(&slice->flags, &cur, busy)) {
    return SFS_ERR_BUSY;
  }

  /* Re-verify `ip` after acquiring GC_BUSY. */
  ip = SFS_LOAD_ACQUIRE(&slice->ip);
  int rc = REFMAP_OK;
  if (ip != (uintptr_t)0U) {
    rc = walk_chain_frames(slice, ip, refMapTable, refMapTableSize, lookupFn,
                           lookupCtx, fallbackFn, fallbackCtx, mode,
                           slotVisitor, derivedObserver, visitorCtx,
                           outFramesWalked);
  }

  /* Restore GC_BUSY -> PUBLISHED preserving any concurrent DIRTY bit. */
  for (;;) {
    uint32_t f = SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t restored = (f & ~SFS_STATE_MASK) | SFS_STATE_PUBLISHED;
    if (SFS_CAS_ACQ_REL(&slice->flags, &f, restored)) {
      break;
    }
  }
  return rc;
}
