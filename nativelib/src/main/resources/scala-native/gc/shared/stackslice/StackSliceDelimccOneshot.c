/*
 * StackSliceDelimccOneshot.c - Dedicated-stack StackFrameSlice v2 integration shim
 * for one-shot delimited continuations (delimcc_oneshot.c).
 *
 * SPDX-License-Identifier: Apache-2.0
 */


#if defined(SCALANATIVE_HELIX_STACKFRAME) || defined(SCALANATIVE_PRECISE_STACK)

#include "StackSliceDelimccOneshot.h"

#include <assert.h>
#include <stdlib.h>

static intptr_t encode_abs_payload(uintptr_t payloadAddr) {
  intptr_t val = 0;
  memcpy(&val, &payloadAddr, sizeof(val));
  return val;
}

uintptr_t StackSliceDelimccOneshot_AdjustedTopSp(uintptr_t rawCoroSp,
                                            size_t switchFrameBytes,
                                            uintptr_t stackBottom) {
  if (rawCoroSp == (uintptr_t)0U || switchFrameBytes == 0U) {
    return (uintptr_t)0U;
  }
  if ((uintptr_t)switchFrameBytes > UINTPTR_MAX - rawCoroSp) {
    return (uintptr_t)0U;
  }
  uintptr_t adjusted = rawCoroSp + (uintptr_t)switchFrameBytes;
  if ((adjusted & (uintptr_t)(sizeof(uintptr_t) - 1U)) != (uintptr_t)0U) {
    return (uintptr_t)0U;
  }
  if (stackBottom != (uintptr_t)0U && adjusted >= stackBottom) {
    return (uintptr_t)0U;
  }
  return adjusted;
}

bool StackSliceDelimccOneshot_StripCShimFrames(
    uintptr_t initialTopSp,
    uintptr_t stackBottom,
    uintptr_t initialIP,
    uint16_t initialCsrMask,
    const uintptr_t *initialRegSaveSlots,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    uint32_t maxCFrames,
    uintptr_t *outTopSp,
    uintptr_t *outIP,
    uint16_t *outCsrValidMask,
    uintptr_t *outRegSaveSlots,
    uintptr_t *outCsrSaveAddrs) {
  if (lookupFn == NULL || outTopSp == NULL || outIP == NULL ||
      outCsrValidMask == NULL || outRegSaveSlots == NULL) {
    return false;
  }
  if (initialTopSp == (uintptr_t)0U || stackBottom <= initialTopSp) {
    return false;
  }
  if (initialCsrMask != 0U && initialRegSaveSlots == NULL) {
    return false;
  }
  uintptr_t curIP = SFS_StripCodePtr(initialIP);
  if (curIP == (uintptr_t)0U) {
    return false;
  }
  if (maxCFrames == 0U) {
    return false;
  }

  uintptr_t curSp = initialTopSp;
  uint16_t csrMask = 0U;
  uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
  uintptr_t csrAddrs[REFMAP_MAX_CSR_REGS];
  memset(csrSlots, 0, sizeof(csrSlots));
  memset(csrAddrs, 0, sizeof(csrAddrs));
  if (initialCsrMask != 0U) {
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uint16_t bit = (uint16_t)(1U << r);
      if ((initialCsrMask & bit) != 0U) {
        csrSlots[r] = initialRegSaveSlots[r];
        csrMask = (uint16_t)(csrMask | bit);
      }
    }
  }

  for (uint32_t step = 0U;; ++step) {
    SafepointFrameInfo info;
    memset(&info, 0, sizeof(info));
    StackFrameLookupStatus status = lookupFn(curIP, &info, lookupCtx);
    if (status == SFS_LOOKUP_EXACT) {
      if (step == 0U) {
        return false;
      }
      *outTopSp = curSp;
      *outIP = curIP;
      *outCsrValidMask = csrMask;
      memcpy(outRegSaveSlots, csrSlots, sizeof(csrSlots));
      if (outCsrSaveAddrs != NULL) {
        memcpy(outCsrSaveAddrs, csrAddrs, sizeof(csrAddrs));
      }
      return true;
    }
    if (status != SFS_LOOKUP_C_TRANSITION || step >= maxCFrames) {
      return false;
    }
    if (stackBottom <= curSp) {
      return false;
    }
    uintptr_t remaining = stackBottom - curSp;
    if (info.callerSpDeltaBytes == 0U ||
        (uintptr_t)info.callerSpDeltaBytes >= remaining) {
      return false;
    }
    if (((uint32_t)info.callerSpDeltaBytes &
         (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
      return false;
    }
    if (info.returnAddrOffset < 0 ||
        (uint32_t)info.returnAddrOffset > info.callerSpDeltaBytes ||
        (info.callerSpDeltaBytes - (uint32_t)info.returnAddrOffset) <
            sizeof(uintptr_t)) {
      return false;
    }
    if (((uint32_t)info.returnAddrOffset &
         (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
      return false;
    }
    if ((info.csrPresentMask & ~((1U << REFMAP_MAX_CSR_REGS) - 1U)) != 0U) {
      return false;
    }
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uint16_t bit = (uint16_t)(1U << r);
      if ((info.csrPresentMask & bit) != 0U) {
        uint32_t off = info.csrSaveOffsets[r];
        if ((off & (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U ||
            off > info.callerSpDeltaBytes ||
            (info.callerSpDeltaBytes - off) < sizeof(uintptr_t) ||
            off == (uint32_t)info.returnAddrOffset) {
          return false;
        }
        uintptr_t slotAddr = curSp + (uintptr_t)off;
        csrSlots[r] = SFS_LoadPtrSlot((const void *)slotAddr);
        csrAddrs[r] = slotAddr;
        csrMask = (uint16_t)(csrMask | bit);
      }
    }
    uintptr_t nextIP = SFS_StripCodePtr(SFS_LoadPtrSlot(
        (const void *)(curSp + (uintptr_t)(uint32_t)info.returnAddrOffset)));
    if (nextIP == (uintptr_t)0U) {
      return false;
    }
    uintptr_t nextSp = curSp + (uintptr_t)info.callerSpDeltaBytes;
    if (nextSp >= stackBottom ||
        (nextSp & (uintptr_t)(sizeof(uintptr_t) - 1U)) != 0U) {
      return false;
    }
    curSp = nextSp;
    curIP = nextIP;
  }
}

int StackSliceDelimccOneshot_GuardSkippingFallback(uintptr_t curSp,
                                              uint32_t remainingBytes,
                                              uintptr_t curIP,
                                              void *fallbackCtx) {
  if (fallbackCtx == NULL) {
    return REFMAP_ERR_ARG;
  }
  const StackSliceDelimccOneshotGuardCtx *gctx =
      (const StackSliceDelimccOneshotGuardCtx *)fallbackCtx;
  if (gctx->innerFallbackFn == NULL) {
    return REFMAP_OK;
  }
  if (remainingBytes == 0U) {
    return REFMAP_OK;
  }
  if (curSp == (uintptr_t)0U ||
      (uintptr_t)remainingBytes > UINTPTR_MAX - curSp) {
    return REFMAP_ERR_BOUNDS;
  }
  if (gctx->guardPageSize == 0U) {
    return gctx->innerFallbackFn(curSp, remainingBytes, curIP,
                                 gctx->innerFallbackCtx);
  }
  if (gctx->guardPageAddr == (uintptr_t)0U) {
    return REFMAP_ERR_ARG;
  }
  if ((uintptr_t)gctx->guardPageSize > UINTPTR_MAX - gctx->guardPageAddr) {
    return REFMAP_ERR_BOUNDS;
  }

  uintptr_t rangeEnd = curSp + (uintptr_t)remainingBytes;
  uintptr_t guardStart = gctx->guardPageAddr;
  uintptr_t guardEnd = guardStart + (uintptr_t)gctx->guardPageSize;

  /* Disjoint guard page: forward the full interval unchanged. */
  if (guardEnd <= curSp || guardStart >= rangeEnd) {
    return gctx->innerFallbackFn(curSp, remainingBytes, curIP,
                                 gctx->innerFallbackCtx);
  }

  /* Scan readable prefix before the guard page. */
  if (curSp < guardStart) {
    uint32_t prefixBytes = (uint32_t)(guardStart - curSp);
    int rc = gctx->innerFallbackFn(curSp, prefixBytes, curIP,
                                   gctx->innerFallbackCtx);
    if (rc != REFMAP_OK) {
      return rc;
    }
  }

  /* Skip [guardStart, guardEnd) and scan readable suffix after the guard page. */
  if (guardEnd < rangeEnd) {
    uint32_t suffixBytes = (uint32_t)(rangeEnd - guardEnd);
    return gctx->innerFallbackFn(guardEnd, suffixBytes, curIP,
                                 gctx->innerFallbackCtx);
  }

  return REFMAP_OK;
}

StackFrameSlice *StackSliceDelimccOneshot_Create(void) {
  StackFrameSlice *slice = (StackFrameSlice *)calloc(1U, sizeof(StackFrameSlice));
  return slice;
}

void StackSliceDelimccOneshot_Destroy(StackFrameSlice *slice) {
  if (slice == NULL) {
    return;
  }
  assert(((uint32_t)SFS_LOAD_ACQUIRE(&slice->flags) & SFS_STATE_MASK) ==
         SFS_STATE_UNPUBLISHED);
  free(slice);
}

int StackSliceDelimccOneshot_Park(StackFrameSlice *slice,
                             uintptr_t topSp,
                             uintptr_t stackBottom,
                             uintptr_t returnIP,
                             uint16_t topCsrValidMask,
                             const uintptr_t *topRegSaveSlots,
                             uintptr_t guardPageAddr,
                             size_t guardPageSize,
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
  if (guardPageSize != 0U && guardPageAddr == (uintptr_t)0U) {
    return REFMAP_ERR_ARG;
  }
  if (guardPageAddr != (uintptr_t)0U && guardPageSize != 0U) {
    if ((uintptr_t)guardPageSize > UINTPTR_MAX - guardPageAddr) {
      return REFMAP_ERR_BOUNDS;
    }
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
  slice->strippedCsrAddrMask = 0U;
  slice->reserved32 = 0U;
  slice->parentSliceObj = parentSliceObj;
  memset(slice->topRegSaveSlots, 0, sizeof(slice->topRegSaveSlots));
  memset(slice->strippedCsrRelOffsets, 0, sizeof(slice->strippedCsrRelOffsets));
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

int StackSliceDelimccOneshot_Resume(StackFrameSlice *slice,
                               uintptr_t *outRelocatedRegs,
                               size_t maxRegs,
                               uint16_t *outCsrValidMask) {
  if (outCsrValidMask != NULL) {
    *outCsrValidMask = 0U;
  }
  if (outRelocatedRegs == NULL && maxRegs != 0U) {
    return REFMAP_ERR_ARG;
  }
  if (slice == NULL) {
    return REFMAP_OK;
  }

  /* Atomically claim exclusive ownership: PUBLISHED -> MODIFYING.
   * If already UNPUBLISHED or IMMUTABLE, return cleanly as a no-op.
   * Spin while GC_BUSY or MODIFYING is held by another thread. */
  for (;;) {
    uint32_t cur = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((cur & SFS_FLAG_IMMUTABLE) != 0U) {
      return REFMAP_OK;
    }
    uint32_t st = cur & SFS_STATE_MASK;
    if (st == SFS_STATE_UNPUBLISHED) {
      return REFMAP_OK;
    }
    if (st == SFS_STATE_GC_BUSY || st == SFS_STATE_MODIFYING) {
      SFS_CPU_PAUSE();
      continue;
    }
    uint32_t mod = (cur & ~SFS_STATE_MASK) | SFS_STATE_MODIFYING;
    if (SFS_CAS_ACQ_REL(&slice->flags, &cur, mod)) {
      break;
    }
  }

  /* Load savedIP only after acquiring exclusive SFS_STATE_MODIFYING ownership
   * to avoid any ABA race against a concurrent unpark/re-park cycle. */
  uintptr_t savedIP = (uintptr_t)SFS_LOAD_RELAXED(&slice->ip);

  uint16_t mask = slice->topCsrValidMask;
  if (outRelocatedRegs != NULL && mask != 0U) {
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      uint16_t bit = (uint16_t)(1U << r);
      if ((mask & bit) != 0U && (size_t)r >= maxRegs) {
        /* Preserve parked slice state and relocated CSR roots on bounds error. */
        StackFrameSlice_CommitModified(slice, savedIP, false, NULL, NULL);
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

  memset(slice->topRegSaveSlots, 0, sizeof(slice->topRegSaveSlots));
  slice->topCsrValidMask = 0U;
  StackFrameSlice_CommitModified(slice, (uintptr_t)0U, false, NULL, NULL);
  return REFMAP_OK;
}

int StackSliceDelimccOneshot_ScanSTW(const StackFrameSlice *slice,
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

int StackSliceDelimccOneshot_RelocateSTW(StackFrameSlice *slice,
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

int StackSliceDelimccOneshot_WalkConcurrent(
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

void StackSliceDelimccOneshot_VisitHeaderRefs(StackFrameSlice *slice,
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
