/*
 * HelixDelimccOneshot.h - Dedicated-stack StackFrameSlice v2 integration shim
 * for one-shot delimited continuations (delimcc_oneshot.c).
 *
 * License: Apache-2.0
 *
 * Keeps upstream delimcc_oneshot.c changes to 1-3 line guarded hooks while
 * encapsulating external (non-inline-payload) StackFrameSlice lifecycle and
 * GC walking/relocation forwarding. Safe when StackFrameSlice is NULL or
 * disabled (all operations degrade cleanly to no-ops returning REFMAP_OK).
 *
 * Public headers intentionally avoid _Atomic and <stdatomic.h> so C99, C11,
 * and C++17 share an identical ABI.
 */

#ifndef SCALANATIVE_HELIX_DELIMCC_ONESHOT_H
#define SCALANATIVE_HELIX_DELIMCC_ONESHOT_H

#include "StackFrameSlice.h"

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Allocate and initialize a zeroed StackFrameSlice handle for a StackSlot,
 * SuspendedStack, or Coroutine. Returns NULL on allocation failure.
 * Caller owns the returned handle and releases it via
 * HelixDelimccOneshot_Destroy().
 */
StackFrameSlice *HelixDelimccOneshot_Create(void);

/*
 * Release a StackFrameSlice handle previously returned by
 * HelixDelimccOneshot_Create(). Passing NULL is a safe no-op.
 *
 * Precondition: the slice MUST be in SFS_STATE_UNPUBLISHED (e.g., never parked
 * or already transitioned back via HelixDelimccOneshot_Resume()) with no
 * concurrent GC walkers or mutators accessing it.
 */
void HelixDelimccOneshot_Destroy(StackFrameSlice *slice);

/*
 * Record and publish an external dedicated-stack frame slice on park/suspend.
 * Uses flags = 0 (no SFS_FLAG_INLINE_PAYLOAD) because one-shot coroutine
 * stacks occupy fixed virtual address ranges that never move.
 *
 * Atomically claims SFS_STATE_UNPUBLISHED -> SFS_STATE_MODIFYING before
 * writing any slice fields, populates all header/CSR fields under exclusive
 * ownership, and publishes via StackFrameSlice_CommitModified().
 *
 * Returns:
 * - REFMAP_OK on success or when slice is NULL (no-op)
 * - REFMAP_ERR_BOUNDS when topSp == 0, stackBottom <= topSp, or span > UINT32_MAX
 * - REFMAP_ERR_ARG when SFS_StripCodePtr(returnIP) == 0, when
 *   topCsrValidMask != 0 with NULL topRegSaveSlots, or when slice is IMMUTABLE
 * - SFS_ERR_BUSY when slice is already PUBLISHED, GC_BUSY, or MODIFYING
 */
int HelixDelimccOneshot_Park(StackFrameSlice *slice,
                             uintptr_t topSp,
                             uintptr_t stackBottom,
                             uintptr_t returnIP,
                             uint16_t topCsrValidMask,
                             const uintptr_t *topRegSaveSlots,
                             void *parentSliceObj,
                             StackFrameSliceWriteBarrierFn writeBarrierFn,
                             void *wbCtx);

/*
 * Transition a parked slice back to SFS_STATE_UNPUBLISHED before resuming
 * execution on its dedicated stack (BeginModify + CommitModified with ip = 0,
 * markDirty = false, zero write-barrier traffic).
 *
 * Passing NULL is a safe no-op. Calling Resume on an already UNPUBLISHED or
 * IMMUTABLE slice is a no-op. Must NOT be called re-entrantly while GC_BUSY is
 * held on the same thread (BeginModify spins until GC_BUSY clears).
 */
void HelixDelimccOneshot_Resume(StackFrameSlice *slice);

/*
 * Read-only stop-the-world chain scan forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
                                uint32_t *outFramesWalked);

/*
 * Relocating stop-the-world chain walk forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
                                    uint32_t *outFramesWalked);

/*
 * Concurrent multi-frame chain walk forwarding wrapper.
 * Claims PUBLISHED -> GC_BUSY via CAS before walking.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
    uint32_t *outFramesWalked);

/*
 * Visit GC header reference fields (parentSliceObj) on the slice handle.
 * Passing NULL slice is a safe no-op.
 */
void HelixDelimccOneshot_VisitHeaderRefs(StackFrameSlice *slice,
                                         ReferenceMapSlotVisitor slotVisitor,
                                         void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_HELIX_DELIMCC_ONESHOT_H */
