/*
 * StackSliceDelimccMultishot.h - BlobArray-backed SFS_FLAG_INLINE_PAYLOAD
 * StackFrameSlice v2 integration shim for multi-shot continuations
 * (delimcc_multishot.c).
 *
 * SPDX-License-Identifier: Apache-2.0
 *
 * Multi-shot continuations copy stack frames into a heap-allocated BlobArray.
 * Because a moving GC may relocate the entire BlobArray as a single contiguous
 * object, this shim stores a self-relative payload offset via
 * SFS_FLAG_INLINE_PAYLOAD so walking and relocation remain valid after any
 * object move without fixing up absolute internal pointers.
 *
 * Concurrent resume-copy safety: the upper 16 bits of slice->flags hold an
 * atomic reader count (up to 65535 concurrent resume copies). Both
 * StackSliceDelimccMultishot_BeginResumeCopy() and
 * StackSliceDelimccMultishot_WalkConcurrent(..., REFMAP_WALK_RELOCATE) CAS on
 * slice->flags so in-place relocation cannot mutate livePayload while any
 * mutator is copying frames out.
 *
 * Public headers intentionally avoid _Atomic and <stdatomic.h> so C99, C11,
 * and C++17 share an identical ABI.
 */

#ifndef SCALANATIVE_STACKSLICE_DELIMCC_MULTISHOT_H
#define SCALANATIVE_STACKSLICE_DELIMCC_MULTISHOT_H

#include "StackFrameSlice.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Upper 16 bits of StackFrameSlice.flags store the active resume-copy count. */
#define HELIX_MS_COPY_SHIFT ((uint32_t)16U)
#define HELIX_MS_COPY_MASK  ((uint32_t)0xFFFF0000U)
#define HELIX_MS_COPY_ONE   ((uint32_t)0x00010000U)
#define HELIX_MS_COPY_MAX   ((uint32_t)0xFFFFU)

/*
 * Return the byte offset from the start of a StackFrameSlice header to the
 * start of the inline payload region, rounded up to payloadAlign.
 *
 * Passing payloadAlign == 0 selects the default 16-byte alignment. Because
 * sizeof(StackFrameSlice) is already 176 bytes on 64-bit targets (176 % 16 == 0),
 * the default offset equals sizeof(StackFrameSlice) with zero wasted padding.
 *
 * Returns 0 if payloadAlign is not a power of two or on size_t overflow.
 */
size_t StackSliceDelimccMultishot_PayloadOffset(size_t payloadAlign);

/*
 * Compute the total byte size required for a contiguous BlobArray backing
 * buffer containing [StackFrameSlice header][optional padding][copied payload].
 * Passing payloadAlign == 0 selects the default 16-byte alignment.
 *
 * Returns 0 on invalid alignment or size_t overflow.
 */
size_t StackSliceDelimccMultishot_CalcBufferSize(uint32_t payloadSizeBytes,
                                            size_t payloadAlign);

/*
 * Initialize and publish an inline-payload StackFrameSlice immediately after
 * copying the suspended stack bytes into the BlobArray (i.e., after
 * memcpy(continuation->stack, ...)).
 *
 * Uses SFS_FLAG_INLINE_PAYLOAD so slice->payloadRef stores the self-relative
 * offset (payloadAddr - (uintptr_t)slice). payloadAddr may reside either after
 * or before slice inside the same contiguous container as long as
 * [payloadAddr, payloadAddr + payloadSizeBytes) does not overlap
 * [slice, slice + sizeof(StackFrameSlice)).
 *
 * Atomically claims SFS_STATE_UNPUBLISHED -> SFS_STATE_MODIFYING (setting
 * SFS_FLAG_INLINE_PAYLOAD) before writing any slice fields, then publishes via
 * StackFrameSlice_CommitModified(). The caller must ensure `slice->flags` is
 * zero-initialized (e.g., freshly zeroed BlobArray) before the first capture.
 *
 * Returns:
 * - REFMAP_OK on success or when slice is NULL (no-op)
 * - REFMAP_ERR_BOUNDS when payloadAddr == 0, payloadSizeBytes == 0, or payload
 *   overlaps the header / wraps uintptr_t
 * - REFMAP_ERR_ARG when SFS_StripCodePtr(resumeIP) == 0, when
 *   topCsrValidMask != 0 with NULL topRegSaveSlots, or when slice is IMMUTABLE
 * - SFS_ERR_BUSY when slice is already PUBLISHED, GC_BUSY, MODIFYING, or has
 *   active resume-copy readers
 */
/*
 * Step upward past 1..maxCFrames pure C-transition frames inside a copied
 * multi-shot stack payload buffer so the inline StackFrameSlice anchors
 * directly at the first managed frame hitting SFS_LOOKUP_EXACT. Records any
 * resolved CSR save slots into *outCsrValidMask / outRegSaveSlots[].
 * Fail-closed: returns false (leaving outputs untouched) on any error.
 */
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
    uint32_t *outCsrRelOffsets);

int StackSliceDelimccMultishot_CaptureAfterMemcpy(
    StackFrameSlice *slice,
    uintptr_t payloadAddr,
    uint32_t payloadSizeBytes,
    uintptr_t resumeIP,
    uint16_t topCsrValidMask,
    const uintptr_t *topRegSaveSlots,
    void *parentSliceObj,
    StackFrameSliceWriteBarrierFn writeBarrierFn,
    void *wbCtx);

/*
 * Validate an inline-payload slice and export relocated top-frame CSR roots
 * before copying stack bytes back onto the execution stack in
 * __continuation_resume_impl.
 *
 * Performs a single acquire-load of `flags` to avoid TOCTOU state mismatches.
 * Both mutable and SFS_FLAG_IMMUTABLE snapshots are accepted when in
 * SFS_STATE_PUBLISHED with a non-zero `ip`.
 *
 * Exports updated slice->topRegSaveSlots[r] into outRelocatedRegs[r] for every
 * set bit in slice->topCsrValidMask (and writes the mask to *outCsrValidMask
 * when non-NULL) so the caller can restore relocated CSR roots into return_buf
 * before _lh_longjmp.
 *
 * Synchronization requirement: when copying from `*outPayloadBase` concurrently
 * with a moving GC, callers MUST use StackSliceDelimccMultishot_BeginResumeCopy() /
 * StackSliceDelimccMultishot_EndResumeCopy() (or execute inside a no-GC /
 * safepoint-excluded section) so in-place REFMAP_WALK_RELOCATE cannot mutate
 * livePayload mid-copy.
 *
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 *
 * Returns:
 * - REFMAP_OK on success or NULL slice
 * - SFS_ERR_BUSY when slice is GC_BUSY or MODIFYING
 * - REFMAP_ERR_ARG when state is not PUBLISHED, ip == 0, or
 *   outRelocatedRegs == NULL with maxRegs != 0
 * - REFMAP_ERR_BOUNDS when payloadBase is 0 for non-zero payloadSizeBytes or
 *   maxRegs is smaller than required by topCsrValidMask
 */
int StackSliceDelimccMultishot_PrepareResume(const StackFrameSlice *slice,
                                        uintptr_t *outPayloadBase,
                                        uintptr_t *outRelocatedRegs,
                                        size_t maxRegs,
                                        uint16_t *outCsrValidMask);

/*
 * Atomically acquire a resume-copy reader guard on slice->flags, validate the
 * slice, and export livePayload plus relocated top-frame CSR roots.
 *
 * While one or more resume-copy guards are active (copy count > 0),
 * StackSliceDelimccMultishot_WalkConcurrent(..., REFMAP_WALK_RELOCATE) and
 * StackSliceDelimccMultishot_RelocateSTW() return SFS_ERR_BUSY instead of mutating
 * livePayload or slice->topRegSaveSlots[] in place. A moving GC must also pin
 * or defer evacuating the backing BlobArray while
 * (slice->flags & HELIX_MS_COPY_MASK) != 0U. Multiple mutators may hold
 * resume-copy guards concurrently (up to HELIX_MS_COPY_MAX).
 *
 * Every call returning REFMAP_OK (with non-NULL slice) MUST be paired with
 * StackSliceDelimccMultishot_EndResumeCopy(slice) after memcpy completes.
 * On any error return, the reader count is NOT left incremented.
 *
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
int StackSliceDelimccMultishot_BeginResumeCopy(StackFrameSlice *slice,
                                          uintptr_t *outPayloadBase,
                                          uintptr_t *outRelocatedRegs,
                                          size_t maxRegs,
                                          uint16_t *outCsrValidMask);

/*
 * Release a resume-copy reader guard previously acquired by
 * StackSliceDelimccMultishot_BeginResumeCopy().
 *
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 * Returns REFMAP_ERR_ARG if the active resume-copy count is already zero.
 */
int StackSliceDelimccMultishot_EndResumeCopy(StackFrameSlice *slice);

/*
 * Read-only stop-the-world chain scan forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
                                  uint32_t *outFramesWalked);

/*
 * Relocating stop-the-world chain walk forwarding wrapper.
 * Defensively returns SFS_ERR_BUSY if a resume-copy reader guard is active.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
    uint32_t *outFramesWalked);

/*
 * Concurrent multi-frame chain walk wrapper.
 *
 * For REFMAP_WALK_RELOCATE, atomically checks that the slice is PUBLISHED with
 * zero active resume-copy readers before claiming SFS_STATE_GC_BUSY; returns
 * SFS_ERR_BUSY if a resume-copy is active (caller should retry or fall back to
 * STW). For REFMAP_WALK_SCAN_ONLY, forwards to
 * StackFrameSlice_WalkChainConcurrent().
 *
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
    uint32_t *outFramesWalked);

/*
 * Visit GC header reference fields (parentSliceObj) on the inline slice.
 * Passing NULL slice is a safe no-op.
 */
void StackSliceDelimccMultishot_VisitHeaderRefs(StackFrameSlice *slice,
                                           ReferenceMapSlotVisitor slotVisitor,
                                           void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_STACKSLICE_DELIMCC_MULTISHOT_H */
