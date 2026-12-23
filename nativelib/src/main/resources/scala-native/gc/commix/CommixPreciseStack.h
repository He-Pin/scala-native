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
    StackMapV2Index smIndex;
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

/* Read-only exact root scan over an active carrier stack range [curSp, stackEnd)
 * starting at `curIP`. Always uses REFMAP_WALK_SCAN_ONLY and
 * derivedObserver = NULL. Returns true if the walk completed with REFMAP_OK. */
bool CommixPreciseStack_ScanChainSTW(const CommixPreciseStackState *st,
                                     uintptr_t curIP,
                                     uintptr_t curSp,
                                     uintptr_t stackEnd,
                                     CommixPreciseMarkSlotFn markSlotFn,
                                     CommixPreciseFallbackFn fallbackFn,
                                     void *ctx,
                                     CommixPreciseWalkResult *outResult);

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
