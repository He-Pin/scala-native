/*
 * StackFrameSlice.h - GC-agnostic continuation / copied stack-frame slice (v2).
 *
 * SPDX-License-Identifier: Apache-2.0
 * Clean-room design working uniformly across Commix, Immix, and Helix via
 * ReferenceMap v2 visitor callbacks. Public headers contain no bare _Atomic
 * or <stdatomic.h>.
 */

#ifndef SCALANATIVE_STACK_FRAME_SLICE_H
#define SCALANATIVE_STACK_FRAME_SLICE_H

#include "ReferenceMap.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Lower 2 bits of `flags` encode the atomic state machine. */
#define SFS_STATE_MASK         ((uint32_t)0x03U)
#define SFS_STATE_UNPUBLISHED  ((uint32_t)0x00U)
#define SFS_STATE_PUBLISHED    ((uint32_t)0x01U)
#define SFS_STATE_GC_BUSY      ((uint32_t)0x02U)
#define SFS_STATE_MODIFYING    ((uint32_t)0x03U)

/* Upper flag bits. */
#define SFS_FLAG_IMMUTABLE      ((uint32_t)0x04U) /* Static/image slice: skip walk & dirty */
#define SFS_FLAG_DIRTY          ((uint32_t)0x08U) /* Modified/thawed slice awaiting GC scan */
#define SFS_FLAG_INLINE_PAYLOAD ((uint32_t)0x10U) /* Payload is self-relative to &slice */
#define SFS_FLAG_UNPINNED_SCAN  ((uint32_t)0x100U) /* Cycle bypassed Init-STW pinning */
#define SFS_FLAG_PINNED         ((uint32_t)0x80U) /* Fail-closed: skip relocation */

#define SFS_MAX_FRAMES_PER_SLICE     ((uint32_t)4096U)
#define SFS_MAX_C_TRANSITION_DEPTH   ((uint32_t)64U)

/* Return codes specific to StackFrameSlice operations. */
#define SFS_ERR_BUSY    (-11)
#define SFS_ERR_LOOP    (-12)
#define SFS_ERR_PINNED  (-13)

typedef enum {
  SFS_LOOKUP_EXACT        = 0,
  SFS_LOOKUP_UNKNOWN      = 1,
  SFS_LOOKUP_C_TRANSITION = 2
} StackFrameLookupStatus;

typedef struct {
  uint32_t mapOffset;          /* REFMAP_EMPTY_OFFSET or pool byte offset */
  uint32_t frameSizeBytes;     /* Current frame payload size in bytes */
  uint32_t callerSpDeltaBytes; /* Distance from curSp (oldSp) to caller Sp */
  int32_t returnAddrOffset;    /* Offset of saved caller return PC relative to oldSp */
  uint32_t csrSaveOffsets[REFMAP_MAX_CSR_REGS]; /* Offsets relative to oldSp */
  uint32_t csrPresentMask;     /* Bits indicating valid csrSaveOffsets[] */
} SafepointFrameInfo;

/* Optional write-barrier hook invoked after publishing a non-immutable slice. */
typedef void (*StackFrameSliceWriteBarrierFn)(void *sliceObj,
                                              void *parentSliceObj,
                                              void *ctx);

typedef StackFrameLookupStatus (*StackFrameSliceLookupFn)(
    uintptr_t strippedIP,
    SafepointFrameInfo *outInfo,
    void *lookupCtx);

/*
 * Conservative fallback scanner. For SFS_LOOKUP_UNKNOWN it receives the
 * entire remaining slice; for SFS_LOOKUP_C_TRANSITION it receives only the
 * single C transition frame [curSp, curSp + callerSpDeltaBytes). In
 * RELOCATE walks (RelocateChainSTW or WalkChainConcurrent with
 * REFMAP_WALK_RELOCATE), slotVisitor must honor any object pins established
 * by fallbackFn during the same walk. Callers needing to distinguish
 * SCAN_ONLY vs RELOCATE inside fallbackFn should encode the mode in
 * fallbackCtx.
 */
typedef int (*StackFrameConservativeFallbackFn)(uintptr_t curSp,
                                                uint32_t remainingBytes,
                                                uintptr_t curIP,
                                                void *fallbackCtx);

typedef struct StackFrameSlice {
  uintptr_t ip;                    /* Published top resume/return PC; 0 = unpublished */
  intptr_t payloadRef;             /* Self-relative offset if INLINE_PAYLOAD, else absolute addr */
  uint32_t payloadSizeBytes;       /* Total slice payload size in bytes */
  uint32_t flags;                  /* SFS_STATE_* | SFS_FLAG_* */
  uint16_t topCsrValidMask;        /* Bits valid in topRegSaveSlots[] */
  uint16_t strippedCsrAddrMask;    /* Bits valid in strippedCsrRelOffsets[] */
  uint32_t reserved32;             /* Explicit zero padding */
  void *parentSliceObj;            /* Optional chained parent slice (heap object) */
  uintptr_t topRegSaveSlots[REFMAP_MAX_CSR_REGS]; /* Top-frame CSR save area */
  uint32_t strippedCsrRelOffsets[REFMAP_MAX_CSR_REGS]; /* Payload-relative stripped C-shim CSR slot offsets */
  uintptr_t reservedPad;           /* Keeps sizeof(StackFrameSlice) % 16 == 0 (240B on 64-bit) */
} StackFrameSlice;

void StackFrameSlice_Init(StackFrameSlice *slice,
                          uintptr_t payloadAddr,
                          uint32_t payloadSizeBytes,
                          uint32_t flags,
                          void *parentSliceObj);

void StackFrameSlice_BeginModify(StackFrameSlice *slice);

/* Publish an UNPUBLISHED slice. Callers contend via CAS
 * UNPUBLISHED -> MODIFYING; losers (and callers observing MODIFYING or
 * PUBLISHED) return immediately without touching `ip` or calling
 * `writeBarrierFn`. After StackFrameSlice_BeginModify, use
 * StackFrameSlice_CommitModified instead. Passing `ip == 0` transitions back
 * to UNPUBLISHED without invoking `writeBarrierFn`. */
void StackFrameSlice_Publish(StackFrameSlice *slice,
                             uintptr_t ip,
                             bool markDirty,
                             StackFrameSliceWriteBarrierFn writeBarrierFn,
                             void *wbCtx);

/* Commit and publish a slice for which the caller already holds exclusive
 * SFS_STATE_MODIFYING ownership from StackFrameSlice_BeginModify. Returns
 * immediately without side effects if IMMUTABLE or not in SFS_STATE_MODIFYING.
 * Passing `ip == 0` transitions back to UNPUBLISHED without invoking
 * `writeBarrierFn`. */
void StackFrameSlice_CommitModified(
    StackFrameSlice *slice,
    uintptr_t ip,
    bool markDirty,
    StackFrameSliceWriteBarrierFn writeBarrierFn,
    void *wbCtx);

bool StackFrameSlice_ShouldWalk(const StackFrameSlice *slice);

bool StackFrameSlice_ConsumeDirty(StackFrameSlice *slice);

bool StackFrameSlice_IsPinned(const StackFrameSlice *slice);

void StackFrameSlice_Pin(StackFrameSlice *slice);

/* Read-only pre-flight relocatability gate over the entire parked slice chain.
 * Returns REFMAP_OK only when the slice is PUBLISHED (not IMMUTABLE or PINNED),
 * every frame resolves to SFS_LOOKUP_EXACT (zero C-transition frames, zero
 * unknown PCs), and every non-empty ReferenceMap validates cleanly with zero
 * narrow-only slots (and zero derived pointers when allowDerived is false). */
int StackFrameSlice_ValidateChainRelocatableSTW(
    const StackFrameSlice *slice,
    const uint8_t *refMapTable,
    uint32_t refMapTableSize,
    StackFrameSliceLookupFn lookupFn,
    void *lookupCtx,
    bool allowDerived,
    uint32_t *outFramesValidated);

/* Visit GC header reference fields (parentSliceObj). Requires STW or
 * external exclusion against concurrent StackFrameSlice_Publish/Init. */
void StackFrameSlice_VisitHeaderRefs(StackFrameSlice *slice,
                                     ReferenceMapSlotVisitor slotVisitor,
                                     void *ctx);

uintptr_t StackFrameSlice_PayloadBase(const StackFrameSlice *slice);

/* Const-safe read-only STW scanner (zero const-cast UB). */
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
                                 uint32_t *outFramesWalked);

/* Const-safe read-only STW scanner with batched direct-root callback. */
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
    uint32_t *outFramesWalked);

/* Non-const relocating STW walker. */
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
                                     uint32_t *outFramesWalked);

/* Concurrent multi-frame walker claiming PUBLISHED -> GC_BUSY via CAS. */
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
    uint32_t *outFramesWalked);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_STACK_FRAME_SLICE_H */
