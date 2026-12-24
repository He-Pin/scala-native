/*
 * ImmixPreciseStack.h - Opt-in exact stack scanning bridge for Immix.
 *
 * SPDX-License-Identifier: Apache-2.0
 *
 * Bridges Immix's non-relocating root marking callbacks to the shared
 * gc/shared/stackslice/ infrastructure using REFMAP_WALK_SCAN_ONLY and
 * derivedObserver = NULL. Immix does not relocate objects or maintain
 * dirty-bit skipping on its default path.
 *
 * Public headers avoid _Atomic and <stdatomic.h> for C99/C11/C++17 ABI
 * compatibility.
 */

#ifndef IMMIX_PRECISE_STACK_H
#define IMMIX_PRECISE_STACK_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(SCALANATIVE_PRECISE_STACK) && !defined(_WIN32) && \
    (UINTPTR_MAX == UINT64_MAX) && \
    (defined(__x86_64__) || defined(__aarch64__))
#define IMMIX_PRECISE_STACK_ENABLED 1
#else
#define IMMIX_PRECISE_STACK_ENABLED 0
#endif

#if IMMIX_PRECISE_STACK_ENABLED

#include "StackFrameSlice.h"
#include "StackMapAdapter.h"
#include "CfiCsrExtractor.h"
#include "StackSliceDelimccOneshot.h"
#include "StackSliceDelimccMultishot.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Exact direct-root slot visitor callback for Immix marking.
 * Contract: REFMAP_WALK_SCAN_ONLY direct slots MUST hold exact managed
 * object-start references (never unbased interior pointers). */
typedef void (*ImmixPreciseMarkSlotFn)(void **slot, void *ctx);

/* Forwarding callback for Immix defragmentation/evacuation
 * (REFMAP_WALK_RELOCATE): given the current object pointer stored in a direct
 * slot, returns the forwarded address (or `obj` unchanged if not evacuated /
 * pinned). */
typedef void *(*ImmixPreciseForwardFn)(void *obj, void *ctx);

/* Conservative fallback callback invoked for C-transition frames and unknown
 * tails. Must return 0 on success; non-zero aborts the walk. */
typedef int (*ImmixPreciseFallbackFn)(uintptr_t curSp,
                                      uint32_t remainingBytes,
                                      uintptr_t curIP,
                                      void *ctx);

/* Optional BlobArray resolver registered by multi-shot continuation runtime. */
typedef void *(*ImmixPreciseResolveBlobFn)(const void *blobPayload,
                                           size_t byteLength);

typedef struct ImmixPreciseStackState {
    StackMapIndex smIndex;
    CfiCsrIndex cfiIndex;
    uintptr_t pieSlide;
    uint8_t *ehFrameOwned;
    size_t ehFrameSize;
    bool smReady;
    bool cfiReady;
    bool initialized;
} ImmixPreciseStackState;

typedef struct ImmixPreciseWalkResult {
    int status;
    uint32_t framesWalked;
    uint32_t slotsVisited;
    uint32_t fallbackFrames;
    bool fellBack;
} ImmixPreciseWalkResult;

/* Load `.llvm_stackmaps` and optional `.eh_frame` from the running executable
 * (ELF on Linux/BSD, Mach-O on macOS). Fail-closed when stackmaps are absent
 * or malformed. Caller must serialize Init/LoadSelf/Destroy on the same state. */
bool ImmixPreciseStack_LoadSelf(ImmixPreciseStackState *st);

/* Initialize from caller-supplied raw `.llvm_stackmaps` and optional
 * `.eh_frame` buffers (used by standalone tests and embedded fixtures). */
bool ImmixPreciseStack_InitFromBuffers(ImmixPreciseStackState *st,
                                       const uint8_t *stackmapRaw,
                                       size_t stackmapSize,
                                       const uint8_t *ehFrameRaw,
                                       size_t ehFrameSize,
                                       uint64_t ehFrameVAddr,
                                       uintptr_t pieSlide,
                                       CfiArch arch);

/* Release all resources owned by `st`. Safe on zeroed states. */
void ImmixPreciseStack_Destroy(ImmixPreciseStackState *st);

/* Global singleton helpers used by Immix Marker.c. */
bool ImmixPreciseStack_InitGlobal(void);
const ImmixPreciseStackState *ImmixPreciseStack_GetGlobal(void);

/* Lookup a single runtime IP against the StackMap + optional CFI bridge. */
StackFrameLookupStatus ImmixPreciseStack_Lookup(
    const ImmixPreciseStackState *st,
    uintptr_t runtimeIP,
    SafepointFrameInfo *outInfo);

/* Find the index of the scan range [rangeFroms[i], rangeTos[i]) containing
 * trappedSp (requiring rangeFroms[i] < rangeTos[i]). Returns -1 if trappedPc
 * or trappedSp is 0 or no range contains trappedSp. */
static inline int ImmixPreciseStack_FindActiveRange(const uintptr_t *rangeFroms,
                                                    const uintptr_t *rangeTos,
                                                    int nRanges,
                                                    uintptr_t trappedPc,
                                                    uintptr_t trappedSp) {
    if (trappedPc == 0 || trappedSp == 0 || rangeFroms == NULL ||
        rangeTos == NULL || nRanges <= 0) {
        return -1;
    }
    for (int i = 0; i < nRanges; i++) {
        uintptr_t rFrom = rangeFroms[i];
        uintptr_t rTo = rangeTos[i];
        if (rFrom < rTo && trappedSp >= rFrom && trappedSp < rTo) {
            return i;
        }
    }
    return -1;
}

/* Read-only exact root scan over an active carrier stack range [curSp, stackEnd)
 * starting at `curIP`. Optional `topCsrValidMask`/`topRegSaveSlots` seed the
 * top-frame callee-saved register snapshot from a safepoint trap context so
 * caller register roots remain resolvable across DW_CFA_same_value frames.
 * Always uses REFMAP_WALK_SCAN_ONLY and derivedObserver = NULL. Returns true
 * if the walk completed with REFMAP_OK. */
bool ImmixPreciseStack_ScanChainSTW(const ImmixPreciseStackState *st,
                                    uintptr_t curIP,
                                    uintptr_t curSp,
                                    uintptr_t stackEnd,
                                    uint16_t topCsrValidMask,
                                    const uintptr_t *topRegSaveSlots,
                                    ImmixPreciseMarkSlotFn markSlotFn,
                                    ImmixPreciseFallbackFn fallbackFn,
                                    void *ctx,
                                    ImmixPreciseWalkResult *outResult);

/* Callback invoked for each stack range that must be scanned conservatively. */
typedef void (*ImmixConservativeRangeFn)(uintptr_t from, uintptr_t to,
                                          void *ctx);

/* Select the active range containing trappedSp, scan it precisely via
 * ImmixPreciseStack_ScanChainSTW, and scan all other ranges conservatively.
 * Falls back to conservatively scanning ALL ranges if nRanges is not in [1, 2],
 * no range contains trappedSp, preciseState is NULL, or ScanChainSTW fails.
 * Returns the range index scanned precisely, or -1 on full conservative fallback. */
static inline int ImmixPreciseStack_ScanRangesSTW(
    const ImmixPreciseStackState *preciseState, const uintptr_t *rangeFroms,
    const uintptr_t *rangeTos, int nRanges, uintptr_t trappedPc,
    uintptr_t trappedSp, uint16_t csrMask, const uintptr_t *csrSlots,
    ImmixPreciseMarkSlotFn markSlotFn, ImmixPreciseFallbackFn fallbackFn,
    ImmixConservativeRangeFn conservativeRangeFn, void *ctx,
    ImmixPreciseWalkResult *outResult) {
    int preciseRangeIdx = -1;
    if (nRanges > 0 && nRanges <= 2 && trappedPc != 0 && trappedSp != 0) {
        preciseRangeIdx = ImmixPreciseStack_FindActiveRange(
            rangeFroms, rangeTos, nRanges, trappedPc, trappedSp);
    }
    if (preciseRangeIdx >= 0) {
        bool scannedPrecisely = false;
        if (preciseState != NULL) {
            scannedPrecisely = ImmixPreciseStack_ScanChainSTW(
                preciseState, trappedPc, trappedSp, rangeTos[preciseRangeIdx],
                csrMask, (csrMask != 0U) ? csrSlots : NULL, markSlotFn,
                fallbackFn, ctx, outResult);
        }
        if (!scannedPrecisely) {
            preciseRangeIdx = -1;
        }
    }
    if (conservativeRangeFn != NULL && rangeFroms != NULL && rangeTos != NULL) {
        for (int i = 0; i < nRanges; i++) {
            if (i == preciseRangeIdx) {
                continue;
            }
            conservativeRangeFn(rangeFroms[i], rangeTos[i], ctx);
        }
    }
    return preciseRangeIdx;
}

/* Read-only exact root scan over a parked one-shot StackFrameSlice with
 * optional PROT_NONE guard-page skipping. Always uses REFMAP_WALK_SCAN_ONLY
 * and derivedObserver = NULL. */
bool ImmixPreciseStack_ScanOneshotSliceSTW(
    const ImmixPreciseStackState *st,
    const StackFrameSlice *slice,
    uintptr_t guardPageAddr,
    size_t guardPageSize,
    ImmixPreciseMarkSlotFn markSlotFn,
    ImmixPreciseFallbackFn fallbackFn,
    void *ctx,
    ImmixPreciseWalkResult *outResult);

/* Read-only exact root scan over an inline-payload multi-shot StackFrameSlice.
 * Fails closed (returns false) for missing stackmaps, non-inline slices, or
 * invalid frames. Always uses REFMAP_WALK_SCAN_ONLY and derivedObserver = NULL. */
bool ImmixPreciseStack_ScanMultishotSliceSTW(
    const ImmixPreciseStackState *st,
    const StackFrameSlice *slice,
    ImmixPreciseMarkSlotFn markSlotFn,
    ImmixPreciseFallbackFn fallbackFn,
    void *ctx,
    ImmixPreciseWalkResult *outResult);

/* Relocate all exact direct (and derived base+offset) slots in a parked Immix
 * StackFrameSlice using REFMAP_WALK_RELOCATE with fail-closed auto-pinning.
 * Validates every frame in the chain read-only before rewriting any slot; on
 * any C-transition frame, unknown PC, narrow-only/invalid map, active
 * resume-copy guard, or non-PUBLISHED slice, auto-pins the slice
 * (SFS_FLAG_PINNED), rewrites zero slots, and returns false. */
bool ImmixPreciseStack_RelocateSliceSTW(
    const ImmixPreciseStackState *st,
    StackFrameSlice *slice,
    ImmixPreciseForwardFn forwardFn,
    void *ctx,
    ImmixPreciseWalkResult *outResult);

/* Multi-shot BlobArray resolver registration for Immix Marker.c. */
void ImmixPreciseStack_RegisterMultishotBlobResolver(
    ImmixPreciseResolveBlobFn fn);
void *ImmixPreciseStack_ResolveMultishotSliceForBlob(const void *blobPayload,
                                                     size_t byteLength);

#ifdef __cplusplus
}
#endif

#endif /* IMMIX_PRECISE_STACK_ENABLED */

#endif /* IMMIX_PRECISE_STACK_H */
