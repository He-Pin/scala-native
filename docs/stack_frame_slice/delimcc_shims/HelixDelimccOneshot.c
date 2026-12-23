/*
 * HelixDelimccOneshot.c - Dedicated-stack StackFrameSlice v2 integration shim
 * for one-shot delimited continuations (delimcc_oneshot.c).
 *
 * License: Apache-2.0
 */

#include "HelixDelimccOneshot.h"

#include <assert.h>
#include <stdlib.h>

static intptr_t encode_abs_payload(uintptr_t payloadAddr) {
  intptr_t val = 0;
  memcpy(&val, &payloadAddr, sizeof(val));
  return val;
}

StackFrameSlice *HelixDelimccOneshot_Create(void) {
  StackFrameSlice *slice = (StackFrameSlice *)calloc(1U, sizeof(StackFrameSlice));
  return slice;
}

void HelixDelimccOneshot_Destroy(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  assert(((uint32_t)SFS_LOAD_ACQUIRE(&slice->flags) & SFS_STATE_MASK) ==
         SFS_STATE_UNPUBLISHED);
  free(slice);
}

int HelixDelimccOneshot_Park(StackFrameSlice *slice,
                             uintptr_t topSp,
                             uintptr_t stackBottom,
                             uintptr_t returnIP,
                             uint16_t topCsrValidMask,
                             const uintptr_t *topRegSaveSlots,
                             void *parentSliceObj,
                             StackFrameSliceWriteBarrierFn writeBarrierFn,
                             void *wbCtx) {
  if (slice == NULL) {
    return REFMAP_OK;
  }
  if (topSp == (uintptr_t)0U || stackBottom <= topSp) {
    return REFMAP_ERR_BOUNDS;
  }
  uintptr_t span = stackBottom - topSp;
  if (span > (uintptr_t)UINT32_MAX) {
    return REFMAP_ERR_BOUNDS;
  }
  uintptr_t strippedIP = SFS_StripCodePtr(returnIP);
  if (strippedIP == (uintptr_t)0U) {
    return REFMAP_ERR_ARG;
  }
  if (topCsrValidMask != 0U && topRegSaveSlots == NULL) {
    return REFMAP_ERR_ARG;
  }

  /* Atomically claim exclusive ownership: only UNPUBLISHED -> MODIFYING.
   * Reject IMMUTABLE (REFMAP_ERR_ARG) and PUBLISHED/GC_BUSY/MODIFYING
   * (SFS_ERR_BUSY) without touching slice fields. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return REFMAP_ERR_ARG;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st != SFS_STATE_UNPUBLISHED) {
      return SFS_ERR_BUSY;
    }
    uint32_t mod = (cur & ~SFS_STATE_MASK) | SFS_STATE_MODIFYING;
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, mod)) {
      break;
    }
  }

  /* Populate all fields under exclusive SFS_STATE_MODIFYING ownership.
   * External dedicated stack uses absolute payload address (no INLINE_PAYLOAD). */
  slice->payloadRef = encode_abs_payload(topSp);
  slice->payloadSizeBytes = (uint32_t)span;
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

void HelixDelimccOneshot_Resume(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  StackFrameSlice_BeginModify(slice);
  StackFrameSlice_CommitModified(slice, (uintptr_t)0U, false, NULL, NULL);
}

int HelixDelimccOneshot_ScanSTW(const StackFrameSlice *slice,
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

int HelixDelimccOneshot_RelocateSTW(StackFrameSlice *slice,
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

int HelixDelimccOneshot_WalkConcurrent(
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

void HelixDelimccOneshot_VisitHeaderRefs(StackFrameSlice *slice,
                                         ReferenceMapSlotVisitor slotVisitor,
                                         void *ctx) {
  if (slice == NULL) {
    return;
  }
  StackFrameSlice_VisitHeaderRefs(slice, slotVisitor, ctx);
}
