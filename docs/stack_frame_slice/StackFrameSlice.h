/*
 * StackFrameSlice.h - GC-agnostic continuation / copied stack-frame slice (v2).
 *
 * License: Apache-2.0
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
#define SFS_FLAG_INLINE_PAYLOAD ((uint32_t)0x10U) /* Payload stored inline/self-relative */

#define SFS_MAX_FRAMES_PER_SLICE ((uint32_t)4096U)

/* Return codes specific to StackFrameSlice operations. */
#define SFS_ERR_BUSY    (-10)
#define SFS_ERR_LOOP    (-11)

typedef enum {
  SFS_LOOKUP_EXACT   = 0,
  SFS_LOOKUP_UNKNOWN = 1
} StackFrameLookupStatus;

typedef struct {
  uint32_t mapOffset;          /* REFMAP_EMPTY_OFFSET or pool byte offset */
  uint32_t frameSizeBytes;     /* Current frame payload size in bytes */
  uint32_t callerSpDeltaBytes; /* Byte distance from curSp to caller Sp */
  uintptr_t callerReturnIP;    /* Saved return PC of caller (0 if slice end) */
  uint32_t csrSaveOffsets[REFMAP_MAX_CSR_REGS]; /* Byte offsets in caller frame */
  uint32_t csrPresentMask;     /* Bits indicating valid csrSaveOffsets[] */
} SafepointFrameInfo;

/* Optional write-barrier hook invoked after publishing/updating parent link. */
typedef void (*StackFrameSliceWriteBarrierFn)(void *sliceObj,
                                              void *parentSliceObj,
                                              void *ctx);

/*
 * Lookup mapping stripped return PC (`ip`) to frame metadata.
 */
typedef StackFrameLookupStatus (*StackFrameSliceLookupFn)(
    uintptr_t strippedIP,
    SafepointFrameInfo *outInfo,
    void *lookupCtx);

/*
 * Optional conservative fallback hook invoked for SFS_LOOKUP_UNKNOWN frames
 * (e.g., native C/FFI frames).
 */
typedef int (*StackFrameConservativeFallbackFn)(uintptr_t curSp,
                                                uint32_t remainingBytes,
                                                uintptr_t curIP,
                                                void *fallbackCtx);

typedef struct StackFrameSlice {
  uintptr_t ip;                    /* Published top resume/return PC; 0 = unpublished */
  intptr_t payloadRef;             /* Self-relative byte offset from &slice to payload */
  uint32_t payloadSizeBytes;       /* Total slice payload size in bytes */
  uint32_t flags;                  /* SFS_STATE_* | SFS_FLAG_* */
  void *parentSliceObj;            /* Optional chained parent slice (heap object) */
  uintptr_t topRegSaveSlots[REFMAP_MAX_CSR_REGS]; /* Top-frame CSR save area */
} StackFrameSlice;

/*
 * Initialize slice header without zeroing the frame payload.
 * Computes self-relative payloadRef = (intptr_t)(payloadAddr - (uintptr_t)slice).
 */
void StackFrameSlice_Init(StackFrameSlice *slice,
                          uintptr_t payloadAddr,
                          uint32_t payloadSizeBytes,
                          uint32_t flags,
                          void *parentSliceObj);

/*
 * Unpublish slice before overwriting payload: spins on SFS_STATE_GC_BUSY with
 * SFS_CPU_PAUSE(), CAS transitions state to SFS_STATE_MODIFYING, and release-
 * stores ip = 0.
 */
void StackFrameSlice_BeginModify(StackFrameSlice *slice);

/*
 * Publish slice after payload and topRegSaveSlots[] writes complete:
 * stores flags (relaxed) with SFS_STATE_PUBLISHED | optional DIRTY, then
 * executes a single release store of `ip`, and invokes optional writeBarrierFn.
 */
void StackFrameSlice_Publish(StackFrameSlice *slice,
                             uintptr_t ip,
                             bool markDirty,
                             StackFrameSliceWriteBarrierFn writeBarrierFn,
                             void *wbCtx);

/*
 * Return true if slice is non-null, published (ip != 0), and not IMMUTABLE.
 */
bool StackFrameSlice_ShouldWalk(const StackFrameSlice *slice);

/*
 * Atomically clear SFS_FLAG_DIRTY (acq_rel ordering).
 * Returns true if DIRTY was previously set; false for NULL, IMMUTABLE, or clean.
 */
bool StackFrameSlice_ConsumeDirty(StackFrameSlice *slice);

/*
 * Visit GC header reference fields inside the slice (currently parentSliceObj).
 */
void StackFrameSlice_VisitHeaderRefs(StackFrameSlice *slice,
                                     ReferenceMapSlotVisitor slotVisitor,
                                     void *ctx);

/*
 * Resolve absolute payload base from self-relative payloadRef.
 */
uintptr_t StackFrameSlice_PayloadBase(const StackFrameSlice *slice);

/*
 * STW multi-frame chain walker (assumes mutator is stopped; does not CAS).
 */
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
                                 uint32_t *outFramesWalked);

/*
 * Concurrent multi-frame chain walker: acquires PUBLISHED -> GC_BUSY via CAS
 * before walking and restores PUBLISHED on exit. Returns SFS_ERR_BUSY if
 * slice is currently being modified or walked concurrently.
 */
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
