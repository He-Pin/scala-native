/*
 * HelixDelimccMultishot.h - BlobArray-backed SFS_FLAG_INLINE_PAYLOAD
 * StackFrameSlice v2 integration shim for multi-shot continuations
 * (delimcc_multishot.c).
 *
 * License: Apache-2.0
 *
 * Multi-shot continuations copy stack frames into a heap-allocated BlobArray.
 * Because a moving GC may relocate the entire BlobArray as a single contiguous
 * object, this shim stores a self-relative payload offset via
 * SFS_FLAG_INLINE_PAYLOAD so walking and relocation remain valid after any
 * object move without fixing up absolute internal pointers.
 *
 * Public headers intentionally avoid _Atomic and <stdatomic.h> so C99, C11,
 * and C++17 share an identical ABI.
 */

#ifndef SCALANATIVE_HELIX_DELIMCC_MULTISHOT_H
#define SCALANATIVE_HELIX_DELIMCC_MULTISHOT_H

#include "StackFrameSlice.h"

#ifdef __cplusplus
extern "C" {
#endif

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
size_t HelixDelimccMultishot_PayloadOffset(size_t payloadAlign);

/*
 * Compute the total byte size required for a contiguous BlobArray backing
 * buffer containing [StackFrameSlice header][optional padding][copied payload].
 * Passing payloadAlign == 0 selects the default 16-byte alignment.
 *
 * Returns 0 on invalid alignment or size_t overflow.
 */
size_t HelixDelimccMultishot_CalcBufferSize(uint32_t payloadSizeBytes,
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
 * - SFS_ERR_BUSY when slice is already PUBLISHED, GC_BUSY, or MODIFYING
 */
int HelixDelimccMultishot_CaptureAfterMemcpy(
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
 * Validate an inline-payload slice before copying stack bytes back onto the
 * execution stack in __continuation_resume_impl.
 *
 * Performs a single acquire-load of `flags` to avoid TOCTOU state mismatches.
 * Both mutable and SFS_FLAG_IMMUTABLE snapshots are accepted when in
 * SFS_STATE_PUBLISHED with a non-zero `ip`.
 *
 * Because multi-shot continuations may be resumed repeatedly, this function
 * intentionally does NOT unpublish or mutate the slice state; it keeps the
 * slice PUBLISHED so subsequent resumes and concurrent/STW scans observe the
 * same immutable snapshot.
 *
 * Synchronization requirement: while copying from `*outPayloadBase`, the caller
 * must synchronize with moving GC relocation (e.g., execute the memcpy inside a
 * no-GC / safepoint-excluded section) so the returned address cannot be moved
 * mid-copy.
 *
 * Passing NULL slice is a safe no-op returning REFMAP_OK (setting
 * *outPayloadBase = 0 if provided).
 */
int HelixDelimccMultishot_PrepareResume(const StackFrameSlice *slice,
                                        uintptr_t *outPayloadBase);

/*
 * Read-only stop-the-world chain scan forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
                                  uint32_t *outFramesWalked);

/*
 * Relocating stop-the-world chain walk forwarding wrapper.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
    uint32_t *outFramesWalked);

/*
 * Concurrent multi-frame chain walk forwarding wrapper.
 * Claims PUBLISHED -> GC_BUSY via CAS before walking.
 * Passing NULL slice is a safe no-op returning REFMAP_OK.
 */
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
    uint32_t *outFramesWalked);

/*
 * Visit GC header reference fields (parentSliceObj) on the inline slice.
 * Passing NULL slice is a safe no-op.
 */
void HelixDelimccMultishot_VisitHeaderRefs(StackFrameSlice *slice,
                                           ReferenceMapSlotVisitor slotVisitor,
                                           void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_HELIX_DELIMCC_MULTISHOT_H */
