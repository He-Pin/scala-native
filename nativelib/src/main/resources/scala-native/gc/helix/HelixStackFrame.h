/*
 * HelixStackFrame.h - Stage 1 bridge wiring StackFrameSlice v2,
 * StackMapAdapter, and CfiCsrExtractor into Helix root scanning.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#ifndef HELIX_STACK_FRAME_H
#define HELIX_STACK_FRAME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(SCALANATIVE_HELIX_STACKFRAME)

#include "StackFrameSlice.h"
#include "StackMapAdapter.h"
#include "CfiCsrExtractor.h"
#include "StackSliceDelimccOneshot.h"
#include "StackSliceDelimccMultishot.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Callback used for exact direct and derived slots discovered during a walk. */
typedef void (*HelixSfSlotFn)(void **slot, bool isDerived, void **baseSlot,
                              void *ctx);

/* Forwarding callback used by REFMAP_WALK_RELOCATE: given the current managed
 * object pointer stored in a direct slot, returns the forwarded address (or
 * `obj` unchanged if pinned / not evacuated). */
typedef void *(*HelixSfForwardFn)(void *obj, void *ctx);

/* Callback used for conservative fallback on SFS_LOOKUP_C_TRANSITION frames
 * and SFS_LOOKUP_UNKNOWN tails. Must be read-only on active carrier stacks and
 * return 0 on success (non-zero aborts the walk and triggers fail-closed
 * conservative scan of the remaining stack range). */
typedef int (*HelixSfFallbackFn)(uintptr_t curSp, uint32_t remainingBytes,
                                 uintptr_t curIP, void *ctx);

typedef struct HelixStackFrameState {
    StackMapIndex smIndex;
    CfiCsrIndex cfiIndex;
    uintptr_t pieSlide;
    uint8_t *ehFrameOwned;
    size_t ehFrameSize;
    size_t accountedBytes;
    bool smReady;
    bool cfiReady;
    bool initialized;
} HelixStackFrameState;

typedef struct HelixSfWalkResult {
    int status;
    uint32_t framesWalked;
    uint32_t slotsVisited;
    uint32_t fallbackFrames;
    bool fellBack;
} HelixSfWalkResult;

/* Load `.llvm_stackmaps` and `.eh_frame` from the running executable image
 * (ELF on Linux/BSD, Mach-O on macOS). Fail-closed: if `.llvm_stackmaps` is
 * absent or invalid, returns false and leaves `st->smReady = false`. If
 * `.eh_frame` is absent or invalid, leaves `st->cfiReady = false` and disables
 * `transitionHook` so C transition frames conservatively fall back.
 * Thread-safety: caller must externally serialize concurrent calls to
 * `HelixStackFrame_LoadSelf` / `HelixStackFrame_Destroy` on the same `st`
 * (or call once during init-once setup such as `HelixRoots_InitStackMap`). */
bool HelixStackFrame_LoadSelf(HelixStackFrameState *st);

/* Initialize a state from caller-supplied raw `.llvm_stackmaps` and optional
 * `.eh_frame` buffers (useful for tests and non-self-image fixtures). */
bool HelixStackFrame_InitFromBuffers(HelixStackFrameState *st,
                                     const uint8_t *stackmapRaw,
                                     size_t stackmapSize,
                                     const uint8_t *ehFrameRaw,
                                     size_t ehFrameSize, uint64_t ehFrameVAddr,
                                     uintptr_t pieSlide, CfiArch arch);

/* Dynamic heap bytes currently owned by `st`. */
size_t HelixStackFrame_AccountedBytes(const HelixStackFrameState *st);

/* Release all resources owned by `st`. Safe on zeroed states. */
void HelixStackFrame_Destroy(HelixStackFrameState *st);

/* Walk an active carrier thread stack starting at `(curIP, curSp)` up to
 * `stackEnd` using `StackFrameSlice_ScanChainSTW` (const-safe, zero writes to
 * active carrier stack frames). Returns true if the walk reached a valid
 * completion (including conservative handling of C transition frames or
 * unknown tails via `fallbackFn`), false if inputs or state are invalid. */
bool HelixStackFrame_WalkCarrierStackSTW(
    const HelixStackFrameState *st, uintptr_t curIP, uintptr_t curSp,
    uintptr_t stackEnd, HelixSfSlotFn slotFn, HelixSfFallbackFn fallbackFn,
    void *ctx, HelixSfWalkResult *outResult);

/* Lookup a single runtime IP (PAC/TBI-stripped, PIE slide subtracted) against
 * the Stage 1 StackMap + CfiCsr transition bridge. */
StackFrameLookupStatus HelixStackFrame_Lookup(const HelixStackFrameState *st,
                                              uintptr_t runtimeIP,
                                              SafepointFrameInfo *outInfo);

/* Per-phase dirty bits stored in unused StackFrameSlice::flags bits (5 and 6)
 * so Young GC and Old Final-Mark STW consume dirty state independently without
 * cross-phase stealing or breaking StackFrameSlice ABI. */
#define HELIX_SFS_FLAG_DIRTY_YOUNG ((uint32_t)0x20U)
#define HELIX_SFS_FLAG_DIRTY_OLD ((uint32_t)0x40U)

typedef enum HelixSfDirtyPhase {
    HELIX_SF_DIRTY_YOUNG = 0,
    HELIX_SF_DIRTY_OLD = 1
} HelixSfDirtyPhase;

/* Optional chain visitor registered by delimcc_oneshot.c to inspect every
 * SuspendedStack node in a chain (ss->next) without coupling gc/helix to
 * private delimcc struct layouts. Returns true if any node is dirty or lacks
 * a valid slice. */
typedef bool (*HelixSfVisitSliceFn)(void *sfs, void *ctx);
typedef bool (*HelixSfVisitHandleChainFn)(void *suspendedStackHandle,
                                          HelixSfVisitSliceFn visitFn,
                                          void *ctx);
typedef bool (*HelixStackFrameVisitWaitingFn)(HelixSfVisitSliceFn visitFn,
                                              void *ctx);

void HelixStackFrame_RegisterOneshotChainVisitor(HelixSfVisitHandleChainFn fn);
void HelixStackFrame_RegisterOneshotWaitingVisitor(
    HelixStackFrameVisitWaitingFn fn);
bool HelixStackFrame_VisitWaitingStacks(HelixSfVisitSliceFn visitFn, void *ctx);
void HelixStackFrame_SetActiveState(const HelixStackFrameState *st);
const HelixStackFrameState *HelixStackFrame_GetActiveState(void);

/* Atomically consume ONLY the requested phase's dirty bit across every node
 * in the `suspendedStackHandle` chain. Returns false when no visitor is
 * registered or when every node in the chain has a valid slice that is clean
 * for `phase`. Returns true if any node is dirty for `phase` or lacks a slice.
 */
bool HelixStackFrame_ConsumeDirtyForHandle(void *suspendedStackHandle,
                                           HelixSfDirtyPhase phase);

/* Invoke `visitFn(sfs, ctx)` across every node in `suspendedStackHandle` via
 * the registered oneshot chain visitor. Returns false when no visitor is
 * registered or `suspendedStackHandle` is NULL. */
bool HelixStackFrame_VisitOneshotChain(void *suspendedStackHandle,
                                       HelixSfVisitSliceFn visitFn, void *ctx);

/* Walk a parked one-shot coroutine StackFrameSlice in STW (read-only) with
 * optional PROT_NONE guard-page skipping in the conservative fallback path.
 * Fails closed (returns false) if the slice is unpublished, missing stackmap,
 * encounters unsupported narrow locations, or returns a non-OK status. */
bool HelixStackFrame_WalkOneshotSliceSTW(
    const HelixStackFrameState *st, const StackFrameSlice *slice,
    uintptr_t guardPageAddr, size_t guardPageSize, HelixSfSlotFn slotFn,
    HelixSfFallbackFn fallbackFn, void *ctx, HelixSfWalkResult *outResult);

/* Thin C hooks exported to delimcc_oneshot.c (no extra include paths needed in
 * delimcc_oneshot.c). */
void scalanative_helix_oneshot_register_chain_visitor(
    HelixSfVisitHandleChainFn fn);
void scalanative_helix_oneshot_register_waiting_visitor(
    HelixStackFrameVisitWaitingFn fn);
void *scalanative_helix_oneshot_sfs_create(void);
void scalanative_helix_oneshot_sfs_destroy(void *sfs);
/* Returns true if the slice was cleanly parked/published with both Young and
 * Old dirty bits set; returns false on any error (caller must fall back
 * conservatively and NOT attach stale sfs metadata to the waiting slot). */
bool scalanative_helix_oneshot_sfs_park(void *sfs, void *rawSp,
                                        size_t switchFrameBytes,
                                        void *stackBottom, void *returnIP,
                                        void *guardPage, size_t guardPageSize);
bool scalanative_helix_oneshot_sfs_park_ex(
    void *sfs, void *rawSp, size_t switchFrameBytes, void *stackBottom,
    void *returnIP, void *guardPage, size_t guardPageSize,
    uint16_t *outCsrAddrMask, uintptr_t *outCsrSaveAddrs,
    uintptr_t *outOrigCsrVals);
void scalanative_helix_oneshot_sfs_resume(void *sfs);
void scalanative_helix_oneshot_sfs_resume_ex(void *sfs, uint16_t csrAddrMask,
                                             const uintptr_t *csrSaveAddrs,
                                             const uintptr_t *origCsrVals);

/* Walk an inline-payload multi-shot continuation StackFrameSlice in STW
 * (read-only when relocate == false, relocating when relocate == true).
 * Fails closed (returns false) on missing stackmap, unverified/non-inline
 * layout, SFS_LOOKUP_UNKNOWN, REFMAP_ERR_FORMAT, unsupported narrow slots, or
 * active resume-copy guard (SFS_ERR_BUSY). */
bool HelixStackFrame_WalkMultishotSliceSTW(const HelixStackFrameState *st,
                                           StackFrameSlice *slice,
                                           bool relocate, HelixSfSlotFn slotFn,
                                           HelixSfFallbackFn fallbackFn,
                                           void *ctx,
                                           HelixSfWalkResult *outResult);

/* Relocate all exact direct (and derived base+offset) slots in a parked Helix
 * StackFrameSlice using REFMAP_WALK_RELOCATE with fail-closed auto-pinning.
 * Validates the entire frame chain read-only before rewriting any slot; on any
 * C-transition frame, unknown PC, narrow-only/invalid map, active resume-copy
 * guard, or non-PUBLISHED slice, auto-pins the slice (SFS_FLAG_PINNED),
 * rewrites zero slots, and returns false. Preserves HELIX_SFS_FLAG_DIRTY_YOUNG
 * and HELIX_SFS_FLAG_DIRTY_OLD untouched. */
bool HelixStackFrame_RelocateSliceSTW(const HelixStackFrameState *st,
                                      StackFrameSlice *slice,
                                      HelixSfForwardFn forwardFn, void *ctx,
                                      HelixSfWalkResult *outResult);

/* Thin C hooks exported to delimcc_multishot.c (zero extra -I paths needed).
 * All CSR byte offsets match delimcc/setjmp.S for x86_64 SysV and AArch64
 * non-Windows. */
size_t scalanative_helix_multishot_sfs_payload_offset(void);
size_t scalanative_helix_multishot_sfs_buffer_size(size_t stackSize);
bool scalanative_helix_multishot_sfs_capture(void *sfs, const void *payload,
                                             size_t stackSize,
                                             const void *jmpbuf,
                                             size_t jmpbufSize);
bool scalanative_helix_multishot_sfs_validate_inline(
    const void *sfs, size_t expectedPayRel, uint32_t expectedPayloadSize);
bool scalanative_helix_multishot_sfs_begin_resume_copy(void *sfs,
                                                       const void **outPayload,
                                                       const void *origJmpbuf,
                                                       void *outJmpbuf,
                                                       size_t jmpbufSize);
void scalanative_helix_multishot_sfs_end_resume_copy(void *sfs);

/* Optional BlobArray resolver registered by delimcc_multishot.c so gc/helix
 * can locate an inline StackFrameSlice inside a multi-shot Continuation
 * BlobArray without coupling to private delimcc struct layouts. */
typedef void *(*HelixSfResolveBlobFn)(const void *blobPayload,
                                      size_t byteLength);

void HelixStackFrame_RegisterMultishotBlobResolver(HelixSfResolveBlobFn fn);
void *HelixStackFrame_ResolveMultishotSliceForBlob(const void *blobPayload,
                                                   size_t byteLength);
void scalanative_helix_multishot_register_blob_resolver(
    HelixSfResolveBlobFn fn);

/* Implemented in HelixRoots.c: scan a multi-shot inline StackFrameSlice with
 * snapshot rollback for non-relocating precise scans and SpecialScanCtx
 * counters. Returns false to fall back to the conservative BlobArray scan. */
bool scalanative_helix_multishot_sfs_scan(void *sfs, bool relocate,
                                          void (*scan)(void *ctx, void *low,
                                                       void *high),
                                          void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_HELIX_STACKFRAME */

#endif /* HELIX_STACK_FRAME_H */
