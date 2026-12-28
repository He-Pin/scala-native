/*
 * StackSliceDelimccMultishot.c - BlobArray-backed SFS_FLAG_INLINE_PAYLOAD
 * StackFrameSlice v2 integration shim for multi-shot continuations
 * (delimcc_multishot.c).
 *
 * SPDX-License-Identifier: Apache-2.0
 */


#if defined(SCALANATIVE_HELIX_STACKFRAME) || defined(SCALANATIVE_PRECISE_STACK)

#include "StackSliceDelimccMultishot.h"
#include "StackSliceDelimccOneshot.h"

static bool is_power_of_two(size_t value) {
  return value != 0U && (value & (value - 1U)) == 0U;
}

static intptr_t encode_inline_payload_ref(const StackFrameSlice *slice,
                                          uintptr_t payloadAddr) {
  /* Unsigned subtraction avoids signed overflow UB; StackFrameSlice_PayloadBase
   * reconstructs (uintptr_t)slice + uval using identical unsigned wraparound. */
  uintptr_t relU = payloadAddr - (uintptr_t)slice;
  intptr_t rel = 0;
  memcpy(&rel, &relU, sizeof(rel));
  return rel;
}

static int export_csr_slots(const StackFrameSlice *slice,
                            uintptr_t *outRelocatedRegs,
                            size_t maxRegs,
                            uint16_t *outCsrValidMask) {
  if (outCsrValidMask != NULL) {
    *outCsrValidMask = 0U;
  }
  if (outRelocatedRegs == NULL && maxRegs != 0U) {
    return REFMAP_ERR_ARG;
  }
  uint16_t mask = (uint16_t)SFS_LOAD_RELAXED(&slice->topCsrValidMask);
  if (outRelocatedRegs != NULL && mask != 0U) {
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uint16_t bit = (uint16_t)(1U << r);
      if ((mask & bit) != 0U && (size_t)r >= maxRegs) {
        return REFMAP_ERR_BOUNDS;
      }
    }
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uint16_t bit = (uint16_t)(1U << r);
      if ((mask & bit) != 0U) {
        outRelocatedRegs[r] = slice->topRegSaveSlots[r];
      }
    }
  }
  if (outCsrValidMask != NULL) {
    *outCsrValidMask = mask;
  }
  return REFMAP_OK;
}

static int walk_multishot_relocate_owned(
    StackFrameSlice *slice,
    uintptr_t initialIP,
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
  if (lookupFn == NULL) {
    return REFMAP_ERR_ARG;
  }
  uintptr_t payloadBase = StackFrameSlice_PayloadBase(slice);
  uint32_t payloadSizeBytes = slice->payloadSizeBytes;
  if (payloadBase == (uintptr_t)0U ||
      payloadSizeBytes > UINTPTR_MAX - payloadBase) {
    return REFMAP_ERR_BOUNDS;
  }

  uintptr_t curSp = payloadBase;
  uintptr_t sliceEnd = payloadBase + (uintptr_t)payloadSizeBytes;
  uintptr_t curIP = initialIP;

  void *regAddrs[REFMAP_MAX_CSR_REGS];
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    if ((slice->topCsrValidMask & (uint16_t)(1U << r)) != 0U) {
      regAddrs[r] = &slice->topRegSaveSlots[r];
    } else {
      regAddrs[r] = NULL;
    }
  }

  uint32_t framesWalked = 0U;
  while (curIP != (uintptr_t)0U) {
    if (framesWalked >= SFS_MAX_FRAMES_PER_SLICE) {
      return SFS_ERR_LOOP;
    }
    uintptr_t oldSp = curSp;
    uintptr_t strippedIP = SFS_StripCodePtr(curIP);
    SafepointFrameInfo info;
    memset(&info, 0, sizeof(info));
    StackFrameLookupStatus status = lookupFn(strippedIP, &info, lookupCtx);

    if (status == SFS_LOOKUP_UNKNOWN ||
        (status == SFS_LOOKUP_EXACT &&
         info.mapOffset == REFMAP_UNKNOWN_OFFSET)) {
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

    int rc = ReferenceMap_WalkBounded(
        refMapTable, refMapTableSize, info.mapOffset, oldSp,
        info.frameSizeBytes, regAddrs, REFMAP_MAX_CSR_REGS,
        REFMAP_WALK_RELOCATE, slotVisitor, derivedObserver, visitorCtx);
    if (rc != REFMAP_OK) {
      return rc;
    }
    framesWalked++;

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

    if ((info.csrPresentMask & ~((1U << REFMAP_MAX_CSR_REGS) - 1U)) != 0U) {
      return REFMAP_ERR_LIMIT;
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
        regAddrs[r] = (void *)(oldSp + (uintptr_t)info.csrSaveOffsets[r]);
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

size_t StackSliceDelimccMultishot_PayloadOffset(size_t payloadAlign) {
  size_t align = (payloadAlign == 0U) ? (size_t)16U : payloadAlign;
  if (!is_power_of_two(align)) {
    return 0U;
  }
  size_t base = sizeof(StackFrameSlice);
  size_t mask = align - 1U;
  if (base > SIZE_MAX - mask) {
    return 0U;
  }
  return (base + mask) & ~mask;
}

size_t StackSliceDelimccMultishot_CalcBufferSize(uint32_t payloadSizeBytes,
                                            size_t payloadAlign) {
  size_t headerOffset = StackSliceDelimccMultishot_PayloadOffset(payloadAlign);
  if (headerOffset == 0U) {
    return 0U;
  }
  size_t payload = (size_t)payloadSizeBytes;
  if (payload > SIZE_MAX - headerOffset) {
    return 0U;
  }
  return headerOffset + payload;
}

bool StackSliceDelimccMultishot_StripCShimFrames(
    uintptr_t initialPayloadBase,
    uint32_t initialPayloadSize,
    uintptr_t initialIP,
    uint16_t initialCsrMask,
    const uintptr_t *initialRegSaveSlots,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    uint32_t maxCFrames,
    uintptr_t *outPayloadBase,
    uint32_t *outPayloadSize,
    uintptr_t *outIP,
    uint16_t *outCsrValidMask,
    uintptr_t *outRegSaveSlots,
    uint16_t *outCsrAddrMask,
    uint32_t *outCsrRelOffsets) {
  if (outPayloadBase == NULL || outPayloadSize == NULL ||
      initialPayloadBase == (uintptr_t)0U || initialPayloadSize == 0U ||
      (uintptr_t)initialPayloadSize > UINTPTR_MAX - initialPayloadBase) {
    return false;
  }
  uintptr_t payloadEnd = initialPayloadBase + (uintptr_t)initialPayloadSize;
  uintptr_t strippedSp = (uintptr_t)0U;
  uintptr_t strippedIP = (uintptr_t)0U;
  uint16_t strippedMask = 0U;
  uintptr_t strippedSlots[REFMAP_MAX_CSR_REGS];
  uintptr_t strippedAddrs[REFMAP_MAX_CSR_REGS];
  memset(strippedSlots, 0, sizeof(strippedSlots));
  memset(strippedAddrs, 0, sizeof(strippedAddrs));
  if (!StackSliceDelimccOneshot_StripCShimFrames(
          initialPayloadBase, payloadEnd, initialIP, initialCsrMask,
          initialRegSaveSlots, lookupFn, lookupCtx, maxCFrames, &strippedSp,
          &strippedIP, &strippedMask, strippedSlots, strippedAddrs)) {
    return false;
  }
  if (strippedSp <= initialPayloadBase || strippedSp >= payloadEnd) {
    return false;
  }
  *outPayloadBase = strippedSp;
  *outPayloadSize = (uint32_t)(payloadEnd - strippedSp);
  *outIP = strippedIP;
  *outCsrValidMask = strippedMask;
  memcpy(outRegSaveSlots, strippedSlots, sizeof(strippedSlots));
  if (outCsrAddrMask != NULL && outCsrRelOffsets != NULL) {
    uint16_t addrMask = 0U;
    uint32_t relOffsets[REFMAP_MAX_CSR_REGS];
    memset(relOffsets, 0, sizeof(relOffsets));
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uintptr_t a = strippedAddrs[r];
      if (a != (uintptr_t)0U && a >= initialPayloadBase &&
          a <= payloadEnd - sizeof(uintptr_t) &&
          (a - initialPayloadBase) <= (uintptr_t)UINT32_MAX) {
        relOffsets[r] = (uint32_t)(a - initialPayloadBase);
        addrMask = (uint16_t)(addrMask | (uint16_t)(1U << r));
      }
    }
    *outCsrAddrMask = addrMask;
    memcpy(outCsrRelOffsets, relOffsets, sizeof(relOffsets));
  }
  return true;
}

int StackSliceDelimccMultishot_CaptureAfterMemcpy(
    StackFrameSlice *slice,
    uintptr_t payloadAddr,
    uint32_t payloadSizeBytes,
    uintptr_t resumeIP,
    uint16_t topCsrValidMask,
    const uintptr_t *topRegSaveSlots,
    void *parentSliceObj,
    StackFrameSliceWriteBarrierFn writeBarrierFn,
    void *wbCtx) {
  if (slice == NULL) {
    return REFMAP_OK;
  }
  if (payloadAddr == (uintptr_t)0U || payloadSizeBytes == 0U) {
    return REFMAP_ERR_BOUNDS;
  }
  uintptr_t strippedIP = SFS_StripCodePtr(resumeIP);
  if (strippedIP == (uintptr_t)0U) {
    return REFMAP_ERR_ARG;
  }
  if (topCsrValidMask != 0U && topRegSaveSlots == NULL) {
    return REFMAP_ERR_ARG;
  }

  /* Reject payload overlapping the StackFrameSlice header itself. */
  uintptr_t sliceAddr = (uintptr_t)slice;
  if (payloadAddr >= sliceAddr &&
      (payloadAddr - sliceAddr) < sizeof(StackFrameSlice)) {
    return REFMAP_ERR_BOUNDS;
  }
  if (payloadSizeBytes > UINTPTR_MAX - payloadAddr) {
    return REFMAP_ERR_BOUNDS;
  }
  uintptr_t payloadEnd = payloadAddr + (uintptr_t)payloadSizeBytes;
  if (payloadAddr < sliceAddr && payloadEnd > sliceAddr) {
    return REFMAP_ERR_BOUNDS;
  }

  /* Atomically claim exclusive ownership: only UNPUBLISHED (with zero active
   * resume-copy readers) -> MODIFYING, setting SFS_FLAG_INLINE_PAYLOAD before
   * populating self-relative offset. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return REFMAP_ERR_ARG;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st != SFS_STATE_UNPUBLISHED || (cur & HELIX_MS_COPY_MASK) != 0U) {
      return SFS_ERR_BUSY;
    }
    uint32_t mod = (cur & ~SFS_STATE_MASK) | SFS_FLAG_INLINE_PAYLOAD |
                   SFS_STATE_MODIFYING;
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, mod)) {
      break;
    }
  }

  /* Populate all fields under exclusive SFS_STATE_MODIFYING ownership. */
  slice->payloadRef = encode_inline_payload_ref(slice, payloadAddr);
  slice->payloadSizeBytes = payloadSizeBytes;
  slice->reserved32 = 0U;
  slice->parentSliceObj = parentSliceObj;
  memset(slice->topRegSaveSlots, 0, sizeof(slice->topRegSaveSlots));
  slice->reservedPad = (uintptr_t)0U;

  uint16_t appliedMask = 0U;
  if (topCsrValidMask != 0U) {
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uint16_t bit = (uint16_t)(1U << r);
      if ((topCsrValidMask & bit) != 0U) {
        slice->topRegSaveSlots[r] = topRegSaveSlots[r];
        appliedMask = (uint16_t)(appliedMask | bit);
      }
    }
  }
  slice->topCsrValidMask = appliedMask;

  StackFrameSlice_CommitModified(slice,
                                 strippedIP,
                                 true,
                                 writeBarrierFn,
                                 wbCtx);
  return REFMAP_OK;
}

int StackSliceDelimccMultishot_PrepareResume(const StackFrameSlice *slice,
                                        uintptr_t *outPayloadBase,
                                        uintptr_t *outRelocatedRegs,
                                        size_t maxRegs,
                                        uint16_t *outCsrValidMask) {
  if (outPayloadBase != NULL) {
    *outPayloadBase = (uintptr_t)0U;
  }
  if (outCsrValidMask != NULL) {
    *outCsrValidMask = 0U;
  }
  if (outRelocatedRegs == NULL && maxRegs != 0U) {
    return REFMAP_ERR_ARG;
  }
  if (slice == NULL) {
    return REFMAP_OK;
  }

  /* Single acquire-load of `flags` avoids TOCTOU between state checks and
   * allows SFS_FLAG_IMMUTABLE snapshots when PUBLISHED with non-zero ip. */
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  uint32_t state = flags & SFS_STATE_MASK;
  if (state == SFS_STATE_GC_BUSY || state == SFS_STATE_MODIFYING) {
    return SFS_ERR_BUSY;
  }
  if (state != SFS_STATE_PUBLISHED) {
    return REFMAP_ERR_ARG;
  }
  uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
  if (ip == (uintptr_t)0U) {
    return REFMAP_ERR_ARG;
  }

  uint32_t payloadSize = (uint32_t)SFS_LOAD_RELAXED(&slice->payloadSizeBytes);
  uintptr_t payloadBase = StackFrameSlice_PayloadBase(slice);
  if (payloadSize > 0U && payloadBase == (uintptr_t)0U) {
    return REFMAP_ERR_BOUNDS;
  }

  int csrRc = export_csr_slots(slice, outRelocatedRegs, maxRegs, outCsrValidMask);
  if (csrRc != REFMAP_OK) {
    return csrRc;
  }
  if (outPayloadBase != NULL) {
    *outPayloadBase = payloadBase;
  }
  return REFMAP_OK;
}

int StackSliceDelimccMultishot_BeginResumeCopy(StackFrameSlice *slice,
                                          uintptr_t *outPayloadBase,
                                          uintptr_t *outRelocatedRegs,
                                          size_t maxRegs,
                                          uint16_t *outCsrValidMask) {
  if (outPayloadBase != NULL) {
    *outPayloadBase = (uintptr_t)0U;
  }
  if (outCsrValidMask != NULL) {
    *outCsrValidMask = 0U;
  }
  if (outRelocatedRegs == NULL && maxRegs != 0U) {
    return REFMAP_ERR_ARG;
  }
  if (slice == NULL) {
    return REFMAP_OK;
  }

  /* Atomically increment resume-copy reader count while PUBLISHED.
   * Mutually exclusive with WalkConcurrent(..., REFMAP_WALK_RELOCATE), which
   * requires copyCount == 0 to transition PUBLISHED -> GC_BUSY. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t state = cur & SFS_STATE_MASK;
    if (state == SFS_STATE_GC_BUSY || state == SFS_STATE_MODIFYING) {
      return SFS_ERR_BUSY;
    }
    if (state != SFS_STATE_PUBLISHED) {
      return REFMAP_ERR_ARG;
    }
    uint32_t count = (cur & HELIX_MS_COPY_MASK) >> HELIX_MS_COPY_SHIFT;
    if (count >= HELIX_MS_COPY_MAX) {
      return SFS_ERR_BUSY;
    }
    uint32_t next = (cur & ~HELIX_MS_COPY_MASK) |
                    ((count + 1U) << HELIX_MS_COPY_SHIFT);
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, next)) {
      break;
    }
  }

  uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
  if (ip == (uintptr_t)0U) {
    (void)StackSliceDelimccMultishot_EndResumeCopy(slice);
    return REFMAP_ERR_ARG;
  }

  uint32_t payloadSize = (uint32_t)SFS_LOAD_RELAXED(&slice->payloadSizeBytes);
  uintptr_t payloadBase = StackFrameSlice_PayloadBase(slice);
  if (payloadSize > 0U && payloadBase == (uintptr_t)0U) {
    (void)StackSliceDelimccMultishot_EndResumeCopy(slice);
    return REFMAP_ERR_BOUNDS;
  }

  int csrRc = export_csr_slots(slice, outRelocatedRegs, maxRegs, outCsrValidMask);
  if (csrRc != REFMAP_OK) {
    (void)StackSliceDelimccMultishot_EndResumeCopy(slice);
    return csrRc;
  }
  if (outPayloadBase != NULL) {
    *outPayloadBase = payloadBase;
  }
  return REFMAP_OK;
}

int StackSliceDelimccMultishot_EndResumeCopy(StackFrameSlice *slice) {
  if (slice == NULL) {
    return REFMAP_OK;
  }
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t count = (cur & HELIX_MS_COPY_MASK) >> HELIX_MS_COPY_SHIFT;
    if (count == 0U) {
      return REFMAP_ERR_ARG;
    }
    uint32_t next = (cur & ~HELIX_MS_COPY_MASK) |
                    ((count - 1U) << HELIX_MS_COPY_SHIFT);
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, next)) {
      return REFMAP_OK;
    }
  }
}

int StackSliceDelimccMultishot_ScanSTW(const StackFrameSlice *slice,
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
  if (slice == NULL) {
    if (outFramesWalked != NULL) {
      *outFramesWalked = 0U;
    }
    return REFMAP_OK;
  }
  return StackFrameSlice_ScanChainSTW(slice,
                                      refMapTable,
                                      refMapTableSize,
                                      lookupFn,
                                      lookupCtx,
                                      fallbackFn,
                                      fallbackCtx,
                                      slotVisitor,
                                      derivedObserver,
                                      visitorCtx,
                                      outFramesWalked);
}

int StackSliceDelimccMultishot_RelocateSTW(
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
  if (slice == NULL) {
    if (outFramesWalked != NULL) {
      *outFramesWalked = 0U;
    }
    return REFMAP_OK;
  }
  uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
  if ((flags & HELIX_MS_COPY_MASK) != 0U) {
    if (outFramesWalked != NULL) {
      *outFramesWalked = 0U;
    }
    return SFS_ERR_BUSY;
  }
  return StackFrameSlice_RelocateChainSTW(slice,
                                          refMapTable,
                                          refMapTableSize,
                                          lookupFn,
                                          lookupCtx,
                                          fallbackFn,
                                          fallbackCtx,
                                          slotVisitor,
                                          derivedObserver,
                                          visitorCtx,
                                          outFramesWalked);
}

int StackSliceDelimccMultishot_WalkConcurrent(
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

  if (mode != REFMAP_WALK_RELOCATE) {
    return StackFrameSlice_WalkChainConcurrent(slice,
                                               refMapTable,
                                               refMapTableSize,
                                               lookupFn,
                                               lookupCtx,
                                               fallbackFn,
                                               fallbackCtx,
                                               mode,
                                               slotVisitor,
                                               derivedObserver,
                                               visitorCtx,
                                               outFramesWalked);
  }

  /* Atomically claim PUBLISHED -> GC_BUSY only when zero resume-copy readers
   * are active. This prevents Phase 1 in-place derived-pointer unbiasing from
   * tearing a concurrent memcpy in the mutator. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    uint32_t st = cur & SFS_STATE_MASK;
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U || st == SFS_STATE_UNPUBLISHED) {
      return REFMAP_OK;
    }
    if (st != SFS_STATE_PUBLISHED || (cur & HELIX_MS_COPY_MASK) != 0U) {
      return SFS_ERR_BUSY;
    }
    uint32_t busy = (cur & ~SFS_STATE_MASK) | SFS_STATE_GC_BUSY;
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, busy)) {
      break;
    }
  }

  uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&slice->ip);
  int rc = walk_multishot_relocate_owned(slice,
                                         ip,
                                         refMapTable,
                                         refMapTableSize,
                                         lookupFn,
                                         lookupCtx,
                                         fallbackFn,
                                         fallbackCtx,
                                         slotVisitor,
                                         derivedObserver,
                                         visitorCtx,
                                         outFramesWalked);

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

void StackSliceDelimccMultishot_VisitHeaderRefs(StackFrameSlice *slice,
                                           ReferenceMapSlotVisitor slotVisitor,
                                           void *ctx) {
  if (slice == NULL) {
    return;
  }
  StackFrameSlice_VisitHeaderRefs(slice, slotVisitor, ctx);
}

#else
typedef int stackslice_unused_tu_t;
#endif
