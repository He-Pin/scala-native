/*
 * StackSliceDelimccOneshot.h - Dedicated-stack StackFrameSlice v2 integration shim
 * for one-shot delimited continuations (delimcc_oneshot.c).
 *
 * SPDX-License-Identifier: Apache-2.0
 *
 * Keeps upstream delimcc_oneshot.c changes to 1-3 line guarded hooks while
 * encapsulating external (non-inline-payload) StackFrameSlice lifecycle and
 * GC walking/relocation forwarding. Safe when StackFrameSlice is NULL or
 * disabled (all operations degrade cleanly to no-ops returning REFMAP_OK).
 *
 * Public headers intentionally avoid _Atomic and <stdatomic.h> so C99, C11,
 * and C++17 share an identical ABI.
 */

#ifndef SCALANATIVE_STACKSLICE_DELIMCC_ONESHOT_H
#define SCALANATIVE_STACKSLICE_DELIMCC_ONESHOT_H

#include "StackFrameSlice.h"

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Context wrapper for skipping a PROT_NONE guard page inside [topSp, stackBottom)
 * during conservative fallback scanning of unknown frames.
 */
typedef struct StackSliceDelimccOneshotGuardCtx {
  uintptr_t guardPageAddr; /* Base address of PROT_NONE guard page (0 = none) */
  size_t guardPageSize;    /* Size in bytes of guard page (0 = none) */
  StackFrameConservativeFallbackFn innerFallbackFn;
  void *innerFallbackCtx;
} StackSliceDelimccOneshotGuardCtx;

/*
 * Compute the managed frame's real stack pointer from a parked coroutine's raw
 * saved SP (coro->sp), advancing past the register/context switch frame
 * (switchFrameBytes = sizeof(SWITCH_FRAME)) pushed when parking:
 *
 *   topSp = rawCoroSp + switchFrameBytes
 *
 * Callers MUST pass this adjusted topSp (NOT raw coro->sp) to
 * StackSliceDelimccOneshot_Park() so ReferenceMap v2 frame offsets align with the
 * suspended managed frame.
 *
 * Returns 0 if rawCoroSp == 0, switchFrameBytes == 0, on uintptr_t overflow, if
 * the resulting pointer is not sizeof(uintptr_t)-aligned, or (when
 * stackBottom != 0) if rawCoroSp + switchFrameBytes >= stackBottom.
 */
/*
 * Default upper bound on internal C-shim frames stripped on park/capture.
 */
#define SFS_C_SHIM_MAX_FRAMES ((uint32_t)4U)

/*
 * Step upward past 1..maxCFrames pure C-transition frames
 * (SFS_LOOKUP_C_TRANSITION) to anchor a parked slice directly at the first
 * managed frame hitting SFS_LOOKUP_EXACT. Records any resolved CSR save slots
 * into *outCsrValidMask / outRegSaveSlots[] (outer frames override inner ones
 * so values match the entry register state of the anchored managed frame).
 * Optional outCsrSaveAddrs[] (may be NULL) records the stack slot addresses
 * from which each CSR value was loaded so live oneshot resume can write back
 * GC-relocated CSR roots into the C epilogue save slots. Duplicate-CSR
 * invariant: when an outer C frame re-saves the same CSR, both its value and
 * its save-slot address override the inner frame's entry so writeback targets
 * only the outermost live save slot read by the anchored frame's entry state.
 *
 * Fail-closed: returns false (leaving all outputs untouched) if initialIP is
 * already SFS_LOOKUP_EXACT, if lookupFn hits SFS_LOOKUP_UNKNOWN or any
 * malformed/bounds/alignment/loop error, or if maxCFrames is exceeded without
 * reaching SFS_LOOKUP_EXACT.
 */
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
    uintptr_t *outCsrSaveAddrs);

uintptr_t StackSliceDelimccOneshot_AdjustedTopSp(uintptr_t rawCoroSp,
                                                 size_t switchFrameBytes,
                                                 uintptr_t stackBottom);

/*
 * Conservative fallback callback that splits [curSp, curSp + remainingBytes)
 * around [guardPageAddr, guardPageAddr + guardPageSize) so a PROT_NONE guard
 * page inside the stack range is never dereferenced.
 *
 * Pass a pointer to StackSliceDelimccOneshotGuardCtx as fallbackCtx. When
 * guardPageSize == 0, forwards the entire range directly to innerFallbackFn.
 * Returns REFMAP_ERR_ARG when guardPageSize != 0 and guardPageAddr == 0.
 */
int StackSliceDelimccOneshot_GuardSkippingFallback(uintptr_t curSp,
                                              uint32_t remainingBytes,
                                              uintptr_t curIP,
                                              void *fallbackCtx);

/*
 * Allocate and initialize a zeroed StackFrameSlice handle for a StackSlot,
 * SuspendedStack, or Coroutine. Returns NULL on allocation failure.
 * Caller owns the returned handle and releases it via
 * StackSliceDelimccOneshot_Destroy().
 */
StackFrameSlice *StackSliceDelimccOneshot_Create(void);

/*
 * Release a StackFrameSlice handle previously returned by
 * StackSliceDelimccOneshot_Create(). Passing NULL is a safe no-op.
 *
 * Precondition: the slice MUST be in SFS_STATE_UNPUBLISHED (e.g., never parked
 * or already transitioned back via StackSliceDelimccOneshot_Resume()) with no
 * concurrent GC walkers or mutators accessing it.
 */
void StackSliceDelimccOneshot_Destroy(StackFrameSlice *slice);

/*
 * Record and publish an external dedicated-stack frame slice on park/suspend.
 * Uses flags = 0 (no SFS_FLAG_INLINE_PAYLOAD) because one-shot coroutine
 * stacks occupy fixed virtual address ranges that never move.
 *
 * Caller MUST pass topSp = StackSliceDelimccOneshot_AdjustedTopSp(
 *   (uintptr_t)coro->sp, sizeof(SWITCH_FRAME), stackBottom), NOT raw coro->sp.
 *
 * Optional guardPageAddr/guardPageSize describe a PROT_NONE guard page interval
 * [guardPageAddr, guardPageAddr + guardPageSize) inside [topSp, stackBottom);
 * pass (0, 0) when no guard page exists. Non-zero guard intervals are validated
 * against uintptr_t overflow and missing base address.
 *
 * Atomically claims SFS_STATE_UNPUBLISHED -> SFS_STATE_MODIFYING before
 * writing any slice fields, populates all header/CSR fields under exclusive
 * ownership, and publishes via StackFrameSlice_CommitModified().
 *
 * Returns:
 * - REFMAP_OK on success or when slice is NULL (no-op)
 * - REFMAP_ERR_BOUNDS when topSp == 0, stackBottom <= topSp, span > UINT32_MAX,
 *   or guardPageAddr + guardPageSize overflows uintptr_t
 * - REFMAP_ERR_ARG when SFS_StripCodePtr(returnIP) == 0, when
 *   topCsrValidMask != 0 with NULL topRegSaveSlots, when guardPageSize != 0
 *   with guardPageAddr == 0, or when slice is IMMUTABLE
 * - SFS_ERR_BUSY when slice is already PUBLISHED, GC_BUSY, or MODIFYING
 */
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
                             void *wbCtx);

/*
 * Export relocated top-frame CSR roots from slice->topRegSaveSlots[] and
 * transition a parked slice back to SFS_STATE_UNPUBLISHED before resuming
 * execution on its dedicated stack.
 *
 * While holding exclusive SFS_STATE_MODIFYING ownership, copies every valid
 * slot indicated by slice->topCsrValidMask into outRelocatedRegs[r], records
 * the mask in *outCsrValidMask (when non-NULL), clears slice->topRegSaveSlots
 * and slice->topCsrValidMask, and commits ip = 0 with markDirty = false.
 *
 * If outRelocatedRegs != NULL and any set bit in slice->topCsrValidMask has
 * index >= maxRegs, restores the previous published ip and returns
 * REFMAP_ERR_BOUNDS without discarding relocated CSR roots.
 *
 * Passing NULL slice is a safe no-op returning REFMAP_OK. Calling Resume on an
 * already UNPUBLISHED or IMMUTABLE slice is a no-op returning REFMAP_OK. Must
 * NOT be called re-entrantly while GC_BUSY is held on the same thread.
 *
 * Returns:
 * - REFMAP_OK on success or no-op
 * - REFMAP_ERR_ARG when outRelocatedRegs == NULL and maxRegs != 0
 * - REFMAP_ERR_BOUNDS when maxRegs is smaller than required by topCsrValidMask
 */
int StackSliceDelimccOneshot_Resume(StackFrameSlice *slice,
                               uintptr_t *outRelocatedRegs,
                               size_t maxRegs,
                               uint16_t *outCsrValidMask);

/*
 * Read-only stop-the-world chain scan forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
                                uint32_t *outFramesWalked);

/*
 * Relocating stop-the-world chain walk forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
                                    uint32_t *outFramesWalked);

/*
 * Concurrent multi-frame chain walk forwarding wrapper.
 * Claims PUBLISHED -> GC_BUSY via CAS before walking.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
    uint32_t *outFramesWalked);

/*
 * Visit GC header reference fields (parentSliceObj) on the slice handle.
 * Passing NULL slice is a safe no-op.
 */
void StackSliceDelimccOneshot_VisitHeaderRefs(StackFrameSlice *slice,
                                         ReferenceMapSlotVisitor slotVisitor,
                                         void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_STACKSLICE_DELIMCC_ONESHOT_H */
