/*
 * StackFrameSlice.c - GC-agnostic continuation / copied stack-frame slice (v2).
 *
 * SPDX-License-Identifier: Apache-2.0
 */


#if defined(SCALANATIVE_HELIX_STACKFRAME) || defined(SCALANATIVE_PRECISE_STACK)

#include "StackFrameSlice.h"

static intptr_t encode_payload_ref(const StackFrameSlice *slice,
                                   uintptr_t payloadAddr,
                                   uint32_t flags) {
  if (payloadAddr == (uintptr_t)0U) {
    return 0;
  }
  uintptr_t stored = payloadAddr;
  if ((flags & SFS_FLAG_INLINE_PAYLOAD) != 0U) {
    stored = payloadAddr - (uintptr_t)slice;
  }
  intptr_t rel = 0;
  memcpy(&rel, &stored, sizeof(rel));
  return rel;
}

uintptr_t StackFrameSlice_PayloadBase(const StackFrameSlice *slice) {
  if (slice == NULL || slice->payloadRef == 0) {
    return (uintptr_t)0U;
  }
  uintptr_t uval = 0U;
  memcpy(&uval, &slice->payloadRef, sizeof(uval));
  uint32_t flags = (uint32_t)SFS_LOAD_RELAXED(&slice->flags);
  if ((flags & SFS_FLAG_INLINE_PAYLOAD) != 0U) {
    return (uintptr_t)slice + uval;
  }
  return uval;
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
  slice->payloadRef = encode_payload_ref(slice, payloadAddr, flags);
  slice->payloadSizeBytes = payloadSizeBytes;
  slice->topCsrValidMask = 0U;
  slice->strippedCsrAddrMask = 0U;
  slice->reserved32 = 0U;
  slice->parentSliceObj = parentSliceObj;
  memset(slice->topRegSaveSlots, 0, sizeof(slice->topRegSaveSlots));
  memset(slice->strippedCsrRelOffsets, 0, sizeof(slice->strippedCsrRelOffsets));
  slice->reservedPad = (uintptr_t)0U;
  uint32_t initFlags = (flags & ~SFS_STATE_MASK) | SFS_STATE_UNPUBLISHED;
  SFS_STORE_RELAXED(&slice->flags, initFlags);
  SFS_STORE_RELEASE(&slice->ip, (uintptr_t)0U);
}

void StackFrameSlice_BeginModify(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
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

static void sfs_publish_owned(StackFrameSlice *slice,
                              uint32_t cur,
                              uintptr_t ip,
                              bool markDirty,
                              StackFrameSliceWriteBarrierFn writeBarrierFn,
                              void *wbCtx) {
  /* Reject ip == 0: transition MODIFYING -> UNPUBLISHED without write barrier. */
  if (ip == (uintptr_t)0U) {
    SFS_STORE_RELEASE(&slice->ip, (uintptr_t)0U);
    for (;;) {
      if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
        return;
      }
      uint32_t st = cur & SFS_STATE_MASK;
      if (st != SFS_STATE_MODIFYING) {
        return;
      }
      uint32_t unpub = (cur & ~SFS_STATE_MASK) | SFS_STATE_UNPUBLISHED;
      if (SFS_CAS_ACQ_REL(&slice->flags, &cur, unpub)) {
        return;
      }
    }
  }

  /* Step 1: release-store `ip` while holding exclusive MODIFYING ownership. */
  SFS_STORE_RELEASE(&slice->ip, ip);
  void *parentSnap = (void *)SFS_LOAD_ACQUIRE(&slice->parentSliceObj);

  /* Step 2: transition MODIFYING -> PUBLISHED (with optional DIRTY). */
  uint32_t nextFlags = 0U;
  for (;;) {
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st != SFS_STATE_MODIFYING) {
      return;
    }
    nextFlags = (cur & ~SFS_STATE_MASK) | SFS_STATE_PUBLISHED;
    if (markDirty) {
      nextFlags |= SFS_FLAG_DIRTY;
    }
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, nextFlags)) {
      break;
    }
  }

  if (writeBarrierFn != NULL && (nextFlags & SFS_FLAG_IMMUTABLE) == 0U) {
    writeBarrierFn(slice, parentSnap, wbCtx);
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
  /* Only UNPUBLISHED -> CAS(UNPUBLISHED -> MODIFYING) acquires ownership.
   * Callers observing MODIFYING or PUBLISHED must return immediately without
   * touching `slice->ip` or invoking `writeBarrierFn`. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st == SFS_STATE_GC_BUSY) {
      SFS_CPU_PAUSE();
      continue;
    }
    if (st != SFS_STATE_UNPUBLISHED) {
      return;
    }
    uint32_t mod = (cur & ~SFS_STATE_MASK) | SFS_STATE_MODIFYING;
    if (!SFS_CAS_ACQ_REL(&slice->flags, &cur, mod)) {
      /* Re-check updated flags (e.g. concurrent ConsumeDirty cleared DIRTY,
       * or another publisher won and transitioned out of UNPUBLISHED). */
      continue;
    }
    sfs_publish_owned(slice, mod, ip, markDirty, writeBarrierFn, wbCtx);
    return;
  }
}

void StackFrameSlice_CommitModified(
    StackFrameSlice *slice,
    uintptr_t ip,
    bool markDirty,
    StackFrameSliceWriteBarrierFn writeBarrierFn,
    void *wbCtx) {
  if (slice == NULL) {
    return;
  }
  uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
    return;
  }
  if ((cur & SFS_STATE_MASK) != SFS_STATE_MODIFYING) {
    return;
  }
  sfs_publish_owned(slice, cur, ip, markDirty, writeBarrierFn, wbCtx);
}

static uintptr_t decode_payload_base(const StackFrameSlice *slice,
                                     uint32_t flags) {
  if (slice->payloadRef == 0) {
    return (uintptr_t)0U;
  }
  uintptr_t uval = 0U;
  memcpy(&uval, &slice->payloadRef, sizeof(uval));
  if ((flags & SFS_FLAG_INLINE_PAYLOAD) != 0U) {
    return (uintptr_t)slice + uval;
  }
  return uval;
}

static uintptr_t load_walkable_ip(const StackFrameSlice *slice) {
  if (slice == NULL) {
    return (uintptr_t)0U;
  }
  /* Step 1: acquire-load `flags` FIRST; only PUBLISHED non-IMMUTABLE slices
   * expose a valid `ip` (eliminating any [PUBLISHED, ip==0] window). */
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & SFS_FLAG_IMMUTABLE) != 0U) {
    return (uintptr_t)0U;
  }
  if ((flags & SFS_STATE_MASK) != SFS_STATE_PUBLISHED) {
    return (uintptr_t)0U;
  }
  /* Step 2: acquire-load `ip`. */
  return (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
}

static uintptr_t load_walkable_header(const StackFrameSlice *slice,
                                      uintptr_t *outPayloadBase,
                                      uint32_t *outPayloadSize) {
  if (slice == NULL) {
    return (uintptr_t)0U;
  }
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & SFS_FLAG_IMMUTABLE) != 0U ||
      (flags & SFS_STATE_MASK) != SFS_STATE_PUBLISHED) {
    return (uintptr_t)0U;
  }
  uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
  if (ip == (uintptr_t)0U) {
    return (uintptr_t)0U;
  }
  *outPayloadBase = decode_payload_base(slice, flags);
  *outPayloadSize = slice->payloadSizeBytes;
  return ip;
}

bool StackFrameSlice_ShouldWalk(const StackFrameSlice *slice) {
  return load_walkable_ip(slice) != (uintptr_t)0U;
}

bool StackFrameSlice_ConsumeDirty(StackFrameSlice *slice) {
  if (slice == NULL) {
    return false;
  }
  uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
    return false;
  }
  uint32_t prev = (uint32_t)SFS_FETCH_AND_ACQ_REL(
      &slice->flags, (uint32_t)(~SFS_FLAG_DIRTY));
  return (prev & SFS_FLAG_DIRTY) != 0U;
}

bool StackFrameSlice_IsPinned(const StackFrameSlice *slice) {
  if (slice == NULL) {
    return false;
  }
  uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  return (cur & SFS_FLAG_PINNED) != 0U;
}

void StackFrameSlice_Pin(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
    return;
  }
  (void)SFS_FETCH_OR_ACQ_REL(&slice->flags, SFS_FLAG_PINNED);
}

static int validate_chain_relocatable_impl(
    const StackFrameSlice *slice,
    const uint8_t *refMapTable,
    uint32_t refMapTableSize,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    bool allowDerived,
    bool allowGcBusy,
    uint32_t *outFramesValidated) {
  if (outFramesValidated != NULL) {
    *outFramesValidated = 0U;
  }
  if (slice == NULL || lookupFn == NULL) {
    return REFMAP_ERR_ARG;
  }
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & (SFS_FLAG_IMMUTABLE | SFS_FLAG_PINNED)) != 0U) {
    return SFS_ERR_PINNED;
  }
  /* Matches HELIX_MS_COPY_MASK (bits 16..31) for inline multi-shot slices. */
  const uint32_t inlineCopyMask = (uint32_t)0xFFFF0000U;
  if ((flags & SFS_FLAG_INLINE_PAYLOAD) != 0U &&
      (flags & inlineCopyMask) != 0U) {
    return SFS_ERR_BUSY;
  }
  uint32_t st = flags & SFS_STATE_MASK;
  if ((!allowGcBusy && st == SFS_STATE_GC_BUSY) || st == SFS_STATE_MODIFYING ||
      st == SFS_STATE_UNPUBLISHED) {
    return SFS_ERR_BUSY;
  }
  if (st != SFS_STATE_PUBLISHED &&
      !(allowGcBusy && st == SFS_STATE_GC_BUSY)) {
    return SFS_ERR_PINNED;
  }
  uintptr_t curIP = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
  uintptr_t payloadBase = decode_payload_base(slice, flags);
  uint32_t payloadSizeBytes = slice->payloadSizeBytes;
  if (curIP == (uintptr_t)0U || payloadBase == (uintptr_t)0U ||
      payloadSizeBytes == 0U || payloadSizeBytes > UINTPTR_MAX - payloadBase) {
    return SFS_ERR_PINNED;
  }

  void *regAddrs[REFMAP_MAX_CSR_REGS];
  bool haveRegAddrs = false;
  if (slice->topCsrValidMask != 0U) {
    const void *regAddrsConst[REFMAP_MAX_CSR_REGS];
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((slice->topCsrValidMask & (uint16_t)(1U << r)) != 0U) {
        regAddrsConst[r] = &slice->topRegSaveSlots[r];
      } else {
        regAddrsConst[r] = NULL;
      }
    }
    memcpy(regAddrs, regAddrsConst, sizeof(regAddrs));
    haveRegAddrs = true;
  }

  uintptr_t curSp = payloadBase;
  uintptr_t sliceEnd = payloadBase + (uintptr_t)payloadSizeBytes;
  uint32_t framesValidated = 0U;

  while (curIP != (uintptr_t)0U) {
    if (framesValidated >= SFS_MAX_FRAMES_PER_SLICE) {
      return SFS_ERR_LOOP;
    }
    uintptr_t oldSp = curSp;
    uintptr_t strippedIP = SFS_StripCodePtr(curIP);
    SafepointFrameInfo info;
    memset(&info, 0, sizeof(info));
    StackFrameLookupStatus status = lookupFn(strippedIP, &info, lookupCtx);
    /* Fail closed on any C-transition or unknown frame. */
    if (status != SFS_LOOKUP_EXACT || info.mapOffset == REFMAP_UNKNOWN_OFFSET) {
        return SFS_ERR_PINNED;
    }

    uint32_t remaining = (uint32_t)(sliceEnd - oldSp);
    if (info.frameSizeBytes > remaining) {
      return REFMAP_ERR_BOUNDS;
    }
    if (info.callerSpDeltaBytes == 0U ||
        info.callerSpDeltaBytes < info.frameSizeBytes) {
      return SFS_ERR_LOOP;
    }
    if (remaining > info.frameSizeBytes && remaining < info.callerSpDeltaBytes) {
      return REFMAP_ERR_BOUNDS;
    }

    if (info.mapOffset != REFMAP_EMPTY_OFFSET) {
      if (refMapTable == NULL || refMapTableSize > REFMAP_MAX_TABLE_SIZE ||
          info.mapOffset >= refMapTableSize) {
        return REFMAP_ERR_BOUNDS;
      }
      uint8_t entryFlags = refMapTable[info.mapOffset];
      if ((entryFlags & (uint8_t)(~REFMAP_FLAG_MASK)) != 0U) {
        return REFMAP_ERR_FORMAT;
      }
      if ((entryFlags & REFMAP_FLAG_NARROW_SLOTS) != 0U) {
        return SFS_ERR_PINNED;
      }
      if (!allowDerived && (entryFlags & REFMAP_FLAG_HAS_DERIVED) != 0U) {
        return SFS_ERR_PINNED;
      }
      int rc = ReferenceMap_WalkBounded(
          refMapTable, refMapTableSize, info.mapOffset, oldSp,
          info.frameSizeBytes, haveRegAddrs ? regAddrs : NULL,
          haveRegAddrs ? REFMAP_MAX_CSR_REGS : 0U, REFMAP_WALK_SCAN_ONLY,
          NULL, NULL, NULL);
      if (rc != REFMAP_OK) {
        return rc;
      }
    }
    framesValidated++;

    if (remaining == info.frameSizeBytes || remaining == info.callerSpDeltaBytes) {
      break;
    }

    if (info.returnAddrOffset < 0 ||
        (uint32_t)info.returnAddrOffset > info.callerSpDeltaBytes ||
        (info.callerSpDeltaBytes - (uint32_t)info.returnAddrOffset) < sizeof(uintptr_t)) {
      return REFMAP_ERR_BOUNDS;
    }
    if (((uint32_t)info.returnAddrOffset & (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
      return REFMAP_ERR_ALIGNMENT;
    }
    uintptr_t nextIP =
        SFS_LoadPtrSlot((const void *)(oldSp + (uintptr_t)(uint32_t)info.returnAddrOffset));

    if (info.csrPresentMask != 0U) {
      if ((info.csrPresentMask & ~((1U << REFMAP_MAX_CSR_REGS) - 1U)) != 0U) {
        return REFMAP_ERR_LIMIT;
      }
      if (!haveRegAddrs) {
        memset(regAddrs, 0, sizeof(regAddrs));
        haveRegAddrs = true;
      }
      for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
        if ((info.csrPresentMask & (1U << r)) != 0U) {
          if ((info.csrSaveOffsets[r] & (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
            return REFMAP_ERR_ALIGNMENT;
          }
          if (info.csrSaveOffsets[r] > info.callerSpDeltaBytes ||
              (info.callerSpDeltaBytes - info.csrSaveOffsets[r]) < sizeof(uintptr_t)) {
            return REFMAP_ERR_BOUNDS;
          }
          if (info.csrSaveOffsets[r] == (uint32_t)info.returnAddrOffset) {
            return REFMAP_ERR_DISJOINT;
          }
          for (uint32_t r2 = 0U; r2 < r; ++r2) {
            if ((info.csrPresentMask & (1U << r2)) != 0U &&
                info.csrSaveOffsets[r2] == info.csrSaveOffsets[r]) {
              return REFMAP_ERR_DISJOINT;
            }
          }
          regAddrs[r] = (void *)(oldSp + (uintptr_t)info.csrSaveOffsets[r]);
        }
      }
    }

    curSp = oldSp + (uintptr_t)info.callerSpDeltaBytes;
    curIP = nextIP;
  }

  if (outFramesValidated != NULL) {
    *outFramesValidated = framesValidated;
  }
  return REFMAP_OK;
}

int StackFrameSlice_ValidateChainRelocatableSTW(
    const StackFrameSlice *slice,
    const uint8_t *refMapTable,
    uint32_t refMapTableSize,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    bool allowDerived,
    uint32_t *outFramesValidated) {
  return validate_chain_relocatable_impl(slice, refMapTable, refMapTableSize,
                                         lookupFn, lookupCtx, allowDerived,
                                         false, outFramesValidated);
}

void StackFrameSlice_VisitHeaderRefs(StackFrameSlice *slice,
                                     ReferenceMapSlotVisitor slotVisitor,
                                     void *ctx) {
  if (slice == NULL || slotVisitor == NULL) {
    return;
  }
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & SFS_FLAG_IMMUTABLE) != 0U) {
    return;
  }
  void *parent = (void *)SFS_LOAD_ACQUIRE(&slice->parentSliceObj);
  if (parent != NULL) {
    slotVisitor(&slice->parentSliceObj,
                (int32_t)offsetof(StackFrameSlice, parentSliceObj),
                false, false, ctx);
  }
}

static int walk_chain_frames(uintptr_t payloadBase,
                             uint32_t payloadSizeBytes,
                             uintptr_t initialIP,
                             void *const *initialRegAddrs,
                             const uint8_t *refMapTable,
                             uint32_t refMapTableSize,
                             StackFrameSliceLookupFn lookupFn,
                             void *lookupCtx,
                             StackFrameConservativeFallbackFn fallbackFn,
                             void *fallbackCtx,
                             ReferenceMapWalkMode mode,
                             ReferenceMapSlotBatchVisitor batchVisitor,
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
  if (payloadBase == (uintptr_t)0U ||
      payloadSizeBytes > UINTPTR_MAX - payloadBase) {
    return REFMAP_ERR_BOUNDS;
  }

  uintptr_t curSp = payloadBase;
  uintptr_t sliceEnd = payloadBase + (uintptr_t)payloadSizeBytes;
  uintptr_t curIP = initialIP;

  void *regAddrs[REFMAP_MAX_CSR_REGS];
  bool haveRegAddrs = (initialRegAddrs != NULL);
  if (haveRegAddrs) {
    memcpy(regAddrs, initialRegAddrs, sizeof(regAddrs));
  }

  uint32_t framesWalked = 0U;
  uint32_t cTransitionDepth = 0U;
  while (curIP != (uintptr_t)0U) {
    if (framesWalked >= SFS_MAX_FRAMES_PER_SLICE) {
      return SFS_ERR_LOOP;
    }
    uintptr_t oldSp = curSp;
    uintptr_t strippedIP = SFS_StripCodePtr(curIP);
    SafepointFrameInfo info;
    memset(&info, 0, sizeof(info));
    StackFrameLookupStatus status = lookupFn(strippedIP, &info, lookupCtx);

    if (status == SFS_LOOKUP_C_TRANSITION) {
      if (fallbackFn == NULL) {
        return REFMAP_ERR_UNKNOWN_IP;
      }
      uint32_t remaining = (uint32_t)(sliceEnd - oldSp);
      bool valid = (cTransitionDepth < SFS_MAX_C_TRANSITION_DEPTH) &&
                   (info.callerSpDeltaBytes > 0U) &&
                   ((info.callerSpDeltaBytes &
                     (uint32_t)(sizeof(uintptr_t) - 1U)) == 0U) &&
                   (info.callerSpDeltaBytes <= remaining) &&
                   (info.returnAddrOffset >= 0) &&
                   ((uint32_t)info.returnAddrOffset <= info.callerSpDeltaBytes) &&
                   ((info.callerSpDeltaBytes - (uint32_t)info.returnAddrOffset) >=
                    sizeof(uintptr_t)) &&
                   (((uint32_t)info.returnAddrOffset &
                     (uint32_t)(sizeof(uintptr_t) - 1U)) == 0U) &&
                   ((info.csrPresentMask & ~((1U << REFMAP_MAX_CSR_REGS) - 1U)) ==
                    0U);
      if (valid) {
        for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
          if ((info.csrPresentMask & (1U << r)) != 0U) {
            if ((info.csrSaveOffsets[r] &
                 (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U ||
                info.csrSaveOffsets[r] > info.callerSpDeltaBytes ||
                (info.callerSpDeltaBytes - info.csrSaveOffsets[r]) <
                    sizeof(uintptr_t) ||
                info.csrSaveOffsets[r] == (uint32_t)info.returnAddrOffset) {
              valid = false;
              break;
            }
            for (uint32_t r2 = 0U; r2 < r; ++r2) {
              if ((info.csrPresentMask & (1U << r2)) != 0U &&
                  info.csrSaveOffsets[r2] == info.csrSaveOffsets[r]) {
                valid = false;
                break;
              }
            }
            if (!valid) {
              break;
            }
          }
        }
      }
      if (!valid) {
        int frc = fallbackFn(oldSp, remaining, strippedIP, fallbackCtx);
        if (frc != REFMAP_OK) {
          return frc;
        }
        framesWalked++;
        break;
      }

      /* Conservatively scan/pin only this C transition frame. In RELOCATE
       * mode, slotVisitor must honor pins established by fallbackFn; callers
       * distinguishing SCAN_ONLY vs RELOCATE pass that mode via fallbackCtx. */
      int frc = fallbackFn(oldSp, info.callerSpDeltaBytes, strippedIP,
                           fallbackCtx);
      if (frc != REFMAP_OK) {
        return frc;
      }
      framesWalked++;
      cTransitionDepth++;

      if (remaining == info.callerSpDeltaBytes) {
        break;
      }

      uintptr_t nextIP = SFS_LoadPtrSlot(
          (const void *)(oldSp + (uintptr_t)(uint32_t)info.returnAddrOffset));
      if (info.csrPresentMask != 0U) {
        if (!haveRegAddrs) {
          memset(regAddrs, 0, sizeof(regAddrs));
          haveRegAddrs = true;
        }
        for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
          if ((info.csrPresentMask & (1U << r)) != 0U) {
            regAddrs[r] = (void *)(oldSp + (uintptr_t)info.csrSaveOffsets[r]);
          }
        }
      }
      curSp = oldSp + (uintptr_t)info.callerSpDeltaBytes;
      curIP = nextIP;
      continue;
    }

    if (status != SFS_LOOKUP_EXACT || info.mapOffset == REFMAP_UNKNOWN_OFFSET) {
        if (fallbackFn == NULL) {
            return REFMAP_ERR_UNKNOWN_IP;
        }
        uint32_t remaining = (uint32_t)(sliceEnd - oldSp);
        int frc = fallbackFn(oldSp, remaining, strippedIP, fallbackCtx);
        if (frc != REFMAP_OK) {
            return frc;
        }
        framesWalked++;
        break;
    }

    cTransitionDepth = 0U;

    uint32_t remaining = (uint32_t)(sliceEnd - oldSp);
    if (info.frameSizeBytes > remaining) {
      return REFMAP_ERR_BOUNDS;
    }
    if (info.callerSpDeltaBytes == 0U ||
        info.callerSpDeltaBytes < info.frameSizeBytes) {
      return SFS_ERR_LOOP;
    }
    if (remaining > info.frameSizeBytes && remaining < info.callerSpDeltaBytes) {
      return REFMAP_ERR_BOUNDS;
    }

    if (info.mapOffset != REFMAP_EMPTY_OFFSET) {
      int rc = ReferenceMap_WalkBoundedBatch(
          refMapTable, refMapTableSize, info.mapOffset, oldSp,
          info.frameSizeBytes, haveRegAddrs ? regAddrs : NULL,
          haveRegAddrs ? REFMAP_MAX_CSR_REGS : 0U, mode,
          batchVisitor, slotVisitor, derivedObserver, visitorCtx);
      if (rc != REFMAP_OK) {
        return rc;
      }
    }
    framesWalked++;

    /* Step 2: stop cleanly when reaching bottom of slice (including x86_64
     * bottom frames where caller return slot is not copied into slice). */
    if (remaining == info.frameSizeBytes || remaining == info.callerSpDeltaBytes) {
      break;
    }

    /* Step 3: BEFORE advancing curSp, read next return IP and CSR save
     * locations relative to oldSp. */
    if (info.returnAddrOffset < 0 ||
        (uint32_t)info.returnAddrOffset > info.callerSpDeltaBytes ||
        (info.callerSpDeltaBytes - (uint32_t)info.returnAddrOffset) < sizeof(uintptr_t)) {
      return REFMAP_ERR_BOUNDS;
    }
    if (((uint32_t)info.returnAddrOffset & (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
      return REFMAP_ERR_ALIGNMENT;
    }
    uintptr_t nextIP =
        SFS_LoadPtrSlot((const void *)(oldSp + (uintptr_t)(uint32_t)info.returnAddrOffset));

    if (info.csrPresentMask != 0U) {
      if ((info.csrPresentMask & ~((1U << REFMAP_MAX_CSR_REGS) - 1U)) != 0U) {
        return REFMAP_ERR_LIMIT;
      }
      if (!haveRegAddrs) {
        memset(regAddrs, 0, sizeof(regAddrs));
        haveRegAddrs = true;
      }
      for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
        if ((info.csrPresentMask & (1U << r)) != 0U) {
          if ((info.csrSaveOffsets[r] & (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
            return REFMAP_ERR_ALIGNMENT;
          }
          if (info.csrSaveOffsets[r] > info.callerSpDeltaBytes ||
              (info.callerSpDeltaBytes - info.csrSaveOffsets[r]) < sizeof(uintptr_t)) {
            return REFMAP_ERR_BOUNDS;
          }
          if (info.csrSaveOffsets[r] == (uint32_t)info.returnAddrOffset) {
            return REFMAP_ERR_DISJOINT;
          }
          for (uint32_t r2 = 0U; r2 < r; ++r2) {
            if ((info.csrPresentMask & (1U << r2)) != 0U &&
                info.csrSaveOffsets[r2] == info.csrSaveOffsets[r]) {
              return REFMAP_ERR_DISJOINT;
            }
          }
          regAddrs[r] = (void *)(oldSp + (uintptr_t)info.csrSaveOffsets[r]);
        }
      }
    }

    curSp = oldSp + (uintptr_t)info.callerSpDeltaBytes;
    curIP = nextIP;
  }

  if (outFramesWalked != NULL) {
    *outFramesWalked = framesWalked;
  }
  return REFMAP_OK;
}

static void populate_top_reg_addrs(StackFrameSlice *slice,
                                   void *outAddrs[REFMAP_MAX_CSR_REGS]) {
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    if ((slice->topCsrValidMask & (uint16_t)(1U << r)) != 0U) {
      outAddrs[r] = &slice->topRegSaveSlots[r];
    } else {
      outAddrs[r] = NULL;
    }
  }
}

int StackFrameSlice_ScanChainSTW(const StackFrameSlice *slice,
                                 const uint8_t *refMapTable,
                                 uint32_t refMapTableSize,
                                 StackFrameSliceLookupFn lookupFn,
                                 void *lookupCtx,
                                 StackFrameConservativeFallbackFn fallbackFn,
                                 void *fallbackCtx,
                                 ReferenceMapSlotVisitor slotVisitor,
                                 ReferenceMapDerivedObserver derivedObserver,
                                 void *visitorCtx,
                                 uint32_t *outFramesWalked) {
  if (outFramesWalked != NULL) {
    *outFramesWalked = 0U;
  }
  uintptr_t payloadBase = (uintptr_t)0U;
  uint32_t payloadSize = 0U;
  uintptr_t ip = load_walkable_header(slice, &payloadBase, &payloadSize);
  if (ip == (uintptr_t)0U) {
    return REFMAP_OK;
  }
  void *regAddrs[REFMAP_MAX_CSR_REGS];
  void *const *initRegs = NULL;
  if (slice->topCsrValidMask != 0U) {
    const void *regAddrsConst[REFMAP_MAX_CSR_REGS];
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((slice->topCsrValidMask & (uint16_t)(1U << r)) != 0U) {
        regAddrsConst[r] = &slice->topRegSaveSlots[r];
      } else {
        regAddrsConst[r] = NULL;
      }
    }
    /* Use memcpy into pointer array of void* only for uniform visitor signature
     * in SCAN_ONLY mode (WalkBounded guarantees zero writes). */
    memcpy(regAddrs, regAddrsConst, sizeof(regAddrs));
    initRegs = regAddrs;
  }

  return walk_chain_frames(payloadBase, payloadSize, ip, initRegs,
                           refMapTable, refMapTableSize, lookupFn, lookupCtx,
                           fallbackFn, fallbackCtx, REFMAP_WALK_SCAN_ONLY,
                           NULL, slotVisitor, derivedObserver, visitorCtx,
                           outFramesWalked);
}

int StackFrameSlice_ScanChainSTWBatch(
    const StackFrameSlice *slice,
    const uint8_t *refMapTable,
    uint32_t refMapTableSize,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    StackFrameConservativeFallbackFn fallbackFn,
    void *fallbackCtx,
    ReferenceMapSlotBatchVisitor batchVisitor,
    ReferenceMapSlotVisitor slotVisitor,
    ReferenceMapDerivedObserver derivedObserver,
    void *visitorCtx,
    uint32_t *outFramesWalked) {
  if (outFramesWalked != NULL) {
    *outFramesWalked = 0U;
  }
  uintptr_t payloadBase = (uintptr_t)0U;
  uint32_t payloadSize = 0U;
  uintptr_t ip = load_walkable_header(slice, &payloadBase, &payloadSize);
  if (ip == (uintptr_t)0U) {
    return REFMAP_OK;
  }
  void *regAddrs[REFMAP_MAX_CSR_REGS];
  void *const *initRegs = NULL;
  if (slice->topCsrValidMask != 0U) {
    const void *regAddrsConst[REFMAP_MAX_CSR_REGS];
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((slice->topCsrValidMask & (uint16_t)(1U << r)) != 0U) {
        regAddrsConst[r] = &slice->topRegSaveSlots[r];
      } else {
        regAddrsConst[r] = NULL;
      }
    }
    memcpy(regAddrs, regAddrsConst, sizeof(regAddrs));
    initRegs = regAddrs;
  }

  return walk_chain_frames(payloadBase, payloadSize, ip, initRegs,
                           refMapTable, refMapTableSize, lookupFn, lookupCtx,
                           fallbackFn, fallbackCtx, REFMAP_WALK_SCAN_ONLY,
                           batchVisitor, slotVisitor, derivedObserver,
                           visitorCtx, outFramesWalked);
}

static bool should_autopin_reloc_error(int rc) {
  switch (rc) {
    case SFS_ERR_PINNED:
    case SFS_ERR_LOOP:
    case REFMAP_ERR_BOUNDS:
    case REFMAP_ERR_FORMAT:
    case REFMAP_ERR_ALIGNMENT:
    case REFMAP_ERR_LIMIT:
    case REFMAP_ERR_DISJOINT:
    case REFMAP_ERR_UNKNOWN_IP:
      return true;
    default:
      return false;
  }
}

static int relocate_chain_validated_stw(
    StackFrameSlice *slice,
    const uint8_t *refMapTable,
    uint32_t refMapTableSize,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    StackFrameConservativeFallbackFn fallbackFn,
    void *fallbackCtx,
    ReferenceMapSlotVisitor slotVisitor,
    ReferenceMapDerivedObserver derivedObserver,
    void *visitorCtx,
    uint32_t *outFramesWalked) {
  if (outFramesWalked != NULL) {
    *outFramesWalked = 0U;
  }
  if (slice == NULL || lookupFn == NULL) {
    return REFMAP_ERR_ARG;
  }
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & SFS_FLAG_IMMUTABLE) != 0U) {
    return SFS_ERR_PINNED;
  }
  const uint32_t inlineCopyMask = (uint32_t)0xFFFF0000U;
  if ((flags & SFS_FLAG_INLINE_PAYLOAD) != 0U &&
      (flags & inlineCopyMask) != 0U) {
    return SFS_ERR_BUSY;
  }
  int vrc = StackFrameSlice_ValidateChainRelocatableSTW(
      slice, refMapTable, refMapTableSize, lookupFn, lookupCtx, true, NULL);
  if (vrc != REFMAP_OK) {
    if (should_autopin_reloc_error(vrc)) {
      StackFrameSlice_Pin(slice);
    }
    return vrc;
  }
  uintptr_t payloadBase = (uintptr_t)0U;
  uint32_t payloadSize = 0U;
  uintptr_t ip = load_walkable_header(slice, &payloadBase, &payloadSize);
  if (ip == (uintptr_t)0U) {
    return SFS_ERR_BUSY;
  }
  void *regAddrs[REFMAP_MAX_CSR_REGS];
  void *const *initRegs = NULL;
  if (slice->topCsrValidMask != 0U) {
    populate_top_reg_addrs(slice, regAddrs);
    initRegs = regAddrs;
  }
  return walk_chain_frames(payloadBase, payloadSize, ip, initRegs,
                           refMapTable, refMapTableSize, lookupFn, lookupCtx,
                           fallbackFn, fallbackCtx, REFMAP_WALK_RELOCATE,
                           NULL, slotVisitor, derivedObserver, visitorCtx,
                           outFramesWalked);
}

int StackFrameSlice_RelocateChainSTW(StackFrameSlice *slice,
                                     const uint8_t *refMapTable,
                                     uint32_t refMapTableSize,
                                     StackFrameSliceLookupFn lookupFn,
                                     void *lookupCtx,
                                     StackFrameConservativeFallbackFn fallbackFn,
                                     void *fallbackCtx,
                                     ReferenceMapSlotVisitor slotVisitor,
                                     ReferenceMapDerivedObserver derivedObserver,
                                     void *visitorCtx,
                                     uint32_t *outFramesWalked) {
  return relocate_chain_validated_stw(
      slice, refMapTable, refMapTableSize, lookupFn, lookupCtx, fallbackFn,
      fallbackCtx, slotVisitor, derivedObserver, visitorCtx, outFramesWalked);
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
  if (slice == NULL) {
    return REFMAP_OK;
  }

  /* Atomically claim PUBLISHED -> GC_BUSY. Because Publish stores `ip`
   * BEFORE flipping state to PUBLISHED, claiming PUBLISHED guarantees `ip`
   * and payload are completely published. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t st = cur & SFS_STATE_MASK;
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U || st == SFS_STATE_UNPUBLISHED) {
      return REFMAP_OK;
    }
    if (mode == REFMAP_WALK_RELOCATE) {
      if ((cur & SFS_FLAG_PINNED) != 0U) {
        return SFS_ERR_PINNED;
      }
      if ((cur & SFS_FLAG_INLINE_PAYLOAD) != 0U &&
          (cur & (uint32_t)0xFFFF0000U) != 0U) {
        return SFS_ERR_BUSY;
      }
    }
    if (st != SFS_STATE_PUBLISHED) {
      return SFS_ERR_BUSY;
    }
    uint32_t busy = (cur & ~SFS_STATE_MASK) | SFS_STATE_GC_BUSY;
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, busy)) {
      break;
    }
  }

  int rc = REFMAP_OK;
  if (mode == REFMAP_WALK_RELOCATE) {
    int vrc = validate_chain_relocatable_impl(
        slice, refMapTable, refMapTableSize, lookupFn, lookupCtx, true, true,
        NULL);
    if (vrc != REFMAP_OK) {
      if (should_autopin_reloc_error(vrc)) {
        StackFrameSlice_Pin(slice);
      }
      for (;;) {
        uint32_t f = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
        uint32_t restored = (f & ~SFS_STATE_MASK) | SFS_STATE_PUBLISHED;
        if (SFS_CAS_ACQ_REL(&slice->flags, &f, restored)) {
          break;
        }
      }
      return vrc;
    }
  }

  uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
  void *regAddrs[REFMAP_MAX_CSR_REGS];
  populate_top_reg_addrs(slice, regAddrs);
  rc = walk_chain_frames(StackFrameSlice_PayloadBase(slice),
                         slice->payloadSizeBytes, ip, regAddrs,
                         refMapTable, refMapTableSize, lookupFn, lookupCtx,
                         fallbackFn, fallbackCtx, mode, NULL, slotVisitor,
                         derivedObserver, visitorCtx, outFramesWalked);

  /* Restore GC_BUSY -> PUBLISHED preserving any concurrent DIRTY bit. */
  for (;;) {
    uint32_t f = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t restored = (f & ~SFS_STATE_MASK) | SFS_STATE_PUBLISHED;
    if (SFS_CAS_ACQ_REL(&slice->flags, &f, restored)) {
      break;
    }
  }
  return rc;
}

#else
typedef int stackslice_unused_tu_t;
#endif
