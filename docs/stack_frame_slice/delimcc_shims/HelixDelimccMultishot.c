/*
 * HelixDelimccMultishot.c - BlobArray-backed SFS_FLAG_INLINE_PAYLOAD
 * StackFrameSlice v2 integration shim for multi-shot continuations
 * (delimcc_multishot.c).
 *
 * License: Apache-2.0
 */

#include "HelixDelimccMultishot.h"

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

size_t HelixDelimccMultishot_PayloadOffset(size_t payloadAlign) {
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

size_t HelixDelimccMultishot_CalcBufferSize(uint32_t payloadSizeBytes,
                                            size_t payloadAlign) {
  size_t headerOffset = HelixDelimccMultishot_PayloadOffset(payloadAlign);
  if (headerOffset == 0U) {
    return 0U;
  }
  size_t payload = (size_t)payloadSizeBytes;
  if (payload > SIZE_MAX - headerOffset) {
    return 0U;
  }
  return headerOffset + payload;
}

int HelixDelimccMultishot_CaptureAfterMemcpy(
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

  /* Atomically claim exclusive ownership: only UNPUBLISHED -> MODIFYING,
   * setting SFS_FLAG_INLINE_PAYLOAD before populating self-relative offset. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return REFMAP_ERR_ARG;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st != SFS_STATE_UNPUBLISHED) {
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
  slice->reserved16 = 0U;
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

int HelixDelimccMultishot_PrepareResume(const StackFrameSlice *slice,
                                        uintptr_t *outPayloadBase) {
  if (outPayloadBase != NULL) {
    *outPayloadBase = (uintptr_t)0U;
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
  if (outPayloadBase != NULL) {
    *outPayloadBase = payloadBase;
  }
  return REFMAP_OK;
}

int HelixDelimccMultishot_ScanSTW(const StackFrameSlice *slice,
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

int HelixDelimccMultishot_RelocateSTW(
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

int HelixDelimccMultishot_WalkConcurrent(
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
  if (slice == NULL) {
    if (outFramesWalked != NULL) {
      *outFramesWalked = 0U;
    }
    return REFMAP_OK;
  }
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

void HelixDelimccMultishot_VisitHeaderRefs(StackFrameSlice *slice,
                                           ReferenceMapSlotVisitor slotVisitor,
                                           void *ctx) {
  if (slice == NULL) {
    return;
  }
  StackFrameSlice_VisitHeaderRefs(slice, slotVisitor, ctx);
}
