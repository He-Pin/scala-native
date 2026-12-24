/*
 * CommixPreciseStack.h - Opt-in exact stack scanning bridge for Commix.
 *
 * SPDX-License-Identifier: Apache-2.0
 *
 * Bridges Commix's non-relocating root marking callbacks to the shared
 * gc/shared/stackslice/ infrastructure using REFMAP_WALK_SCAN_ONLY and
 * derivedObserver = NULL. Non-generational Commix does not use dirty-bit
 * O(1) skipping or object relocation.
 *
 * Public headers avoid _Atomic and <stdatomic.h> for C99/C11/C++17 ABI
 * compatibility.
 */

#ifndef COMMIX_PRECISE_STACK_H
#define COMMIX_PRECISE_STACK_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(SCALANATIVE_PRECISE_STACK) && !defined(_WIN32) && \
    (UINTPTR_MAX == UINT64_MAX) && \
    (defined(__x86_64__) || defined(__aarch64__))
#define COMMIX_PRECISE_STACK_ENABLED 1
#else
#define COMMIX_PRECISE_STACK_ENABLED 0
#endif

#if COMMIX_PRECISE_STACK_ENABLED

#include "StackFrameSlice.h"
#include "StackMapAdapter.h"
#include "CfiCsrExtractor.h"
#include "StackSliceDelimccOneshot.h"
#include "StackSliceDelimccMultishot.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Exact direct-root slot visitor callback for Commix marking. */
typedef void (*CommixPreciseMarkSlotFn)(void **slot, void *ctx);

/* Conservative fallback callback invoked for C-transition frames and unknown
 * tails. Must return 0 on success; non-zero aborts the walk. */
typedef int (*CommixPreciseFallbackFn)(uintptr_t curSp,
                                       uint32_t remainingBytes,
                                       uintptr_t curIP,
                                       void *ctx);

/* Optional BlobArray resolver registered by multi-shot continuation runtime. */
typedef void *(*CommixPreciseResolveBlobFn)(const void *blobPayload,
                                            size_t byteLength);

typedef struct CommixPreciseStackState {
    StackMapIndex smIndex;
    CfiCsrIndex cfiIndex;
    uintptr_t pieSlide;
    uint8_t *ehFrameOwned;
    size_t ehFrameSize;
    bool smReady;
    bool cfiReady;
    bool initialized;
} CommixPreciseStackState;

typedef struct CommixPreciseWalkResult {
    int status;
    uint32_t framesWalked;
    uint32_t slotsVisited;
    uint32_t fallbackFrames;
    bool fellBack;
} CommixPreciseWalkResult;

/* Load `.llvm_stackmaps` and optional `.eh_frame` from the running executable
 * (ELF on Linux/BSD, Mach-O on macOS). Fail-closed when stackmaps are absent
 * or malformed. Caller must serialize Init/LoadSelf/Destroy on the same state. */
bool CommixPreciseStack_LoadSelf(CommixPreciseStackState *st);

/* Initialize from caller-supplied raw `.llvm_stackmaps` and optional
 * `.eh_frame` buffers (used by standalone tests and embedded fixtures). */
bool CommixPreciseStack_InitFromBuffers(CommixPreciseStackState *st,
                                        const uint8_t *stackmapRaw,
                                        size_t stackmapSize,
                                        const uint8_t *ehFrameRaw,
                                        size_t ehFrameSize,
                                        uint64_t ehFrameVAddr,
                                        uintptr_t pieSlide,
                                        CfiArch arch);

/* Release all resources owned by `st`. Safe on zeroed states. */
void CommixPreciseStack_Destroy(CommixPreciseStackState *st);

/* Global singleton helpers used by Commix Marker.c. */
bool CommixPreciseStack_InitGlobal(void);
const CommixPreciseStackState *CommixPreciseStack_GetGlobal(void);

/* Lookup a single runtime IP against the StackMap + optional CFI bridge. */
StackFrameLookupStatus CommixPreciseStack_Lookup(
    const CommixPreciseStackState *st,
    uintptr_t runtimeIP,
    SafepointFrameInfo *outInfo);

/* Find the index of the scan range [rangeFroms[i], rangeTos[i]) containing
 * trappedSp (requiring rangeFroms[i] < rangeTos[i]). Returns -1 if trappedPc
 * or trappedSp is 0 or no range contains trappedSp. */
static inline int CommixPreciseStack_FindActiveRange(const uintptr_t *rangeFroms,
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
bool CommixPreciseStack_ScanChainSTW(const CommixPreciseStackState *st,
                                     uintptr_t curIP,
                                     uintptr_t curSp,
                                     uintptr_t stackEnd,
                                     uint16_t topCsrValidMask,
                                     const uintptr_t *topRegSaveSlots,
                                     CommixPreciseMarkSlotFn markSlotFn,
                                     CommixPreciseFallbackFn fallbackFn,
                                     void *ctx,
                                     CommixPreciseWalkResult *outResult);

/* Callback invoked for each stack range that must be scanned conservatively. */
typedef void (*CommixConservativeRangeFn)(uintptr_t from, uintptr_t to,
                                          void *ctx);

/* Select the active range containing trappedSp, scan it precisely via
 * CommixPreciseStack_ScanChainSTW, and scan all other ranges conservatively.
 * Falls back to conservatively scanning ALL ranges if nRanges is not in [1, 2],
 * no range contains trappedSp, preciseState is NULL, or ScanChainSTW fails.
 * Returns the range index scanned precisely, or -1 on full conservative fallback. */
static inline int CommixPreciseStack_ScanRangesSTW(
    const CommixPreciseStackState *preciseState, const uintptr_t *rangeFroms,
    const uintptr_t *rangeTos, int nRanges, uintptr_t trappedPc,
    uintptr_t trappedSp, uint16_t csrMask, const uintptr_t *csrSlots,
    CommixPreciseMarkSlotFn markSlotFn, CommixPreciseFallbackFn fallbackFn,
    CommixConservativeRangeFn conservativeRangeFn, void *ctx,
    CommixPreciseWalkResult *outResult) {
    int preciseRangeIdx = -1;
    if (nRanges > 0 && nRanges <= 2 && trappedPc != 0 && trappedSp != 0) {
        preciseRangeIdx = CommixPreciseStack_FindActiveRange(
            rangeFroms, rangeTos, nRanges, trappedPc, trappedSp);
    }
    if (preciseRangeIdx >= 0) {
        bool scannedPrecisely = false;
        if (preciseState != NULL) {
            scannedPrecisely = CommixPreciseStack_ScanChainSTW(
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
bool CommixPreciseStack_ScanOneshotSliceSTW(
    const CommixPreciseStackState *st,
    const StackFrameSlice *slice,
    uintptr_t guardPageAddr,
    size_t guardPageSize,
    CommixPreciseMarkSlotFn markSlotFn,
    CommixPreciseFallbackFn fallbackFn,
    void *ctx,
    CommixPreciseWalkResult *outResult);

/* Read-only exact root scan over an inline-payload multi-shot StackFrameSlice.
 * Fails closed (returns false) for missing stackmaps, non-inline slices, or
 * invalid frames. Always uses REFMAP_WALK_SCAN_ONLY and derivedObserver = NULL. */
bool CommixPreciseStack_ScanMultishotSliceSTW(
    const CommixPreciseStackState *st,
    const StackFrameSlice *slice,
    CommixPreciseMarkSlotFn markSlotFn,
    CommixPreciseFallbackFn fallbackFn,
    void *ctx,
    CommixPreciseWalkResult *outResult);

/* Multi-shot BlobArray resolver registration for Commix Marker_markBlobArray. */
void CommixPreciseStack_RegisterMultishotBlobResolver(
    CommixPreciseResolveBlobFn fn);
void *CommixPreciseStack_ResolveMultishotSliceForBlob(const void *blobPayload,
                                                      size_t byteLength);

#ifdef __cplusplus
}
#endif

#endif /* COMMIX_PRECISE_STACK_ENABLED */

#endif /* COMMIX_PRECISE_STACK_H */
