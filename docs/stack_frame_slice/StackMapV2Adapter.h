/*
 * StackMapV2Adapter.h - LLVM .llvm_stackmaps v3 -> ReferenceMap v2 &
 * SafepointFrameInfo adapter.
 *
 * SPDX-License-Identifier: Apache-2.0
 * Clean-room implementation, C99/C11/C++17 compatible (no bare _Atomic or
 * <stdatomic.h>). Reuses SlicePortability.h, ReferenceMap.h, and
 * StackFrameSlice.h directly.
 */

#ifndef SCALANATIVE_STACKMAP_V2_ADAPTER_H
#define SCALANATIVE_STACKMAP_V2_ADAPTER_H

#include "StackFrameSlice.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Return codes. */
#define SMV2_OK                       (0)
#define SMV2_ERR_ARG                  (-1)
#define SMV2_ERR_VERSION              (-2)
#define SMV2_ERR_TRUNCATED            (-3)
#define SMV2_ERR_OVERFLOW             (-4)
#define SMV2_ERR_FORMAT               (-5)
#define SMV2_ERR_LIMIT                (-6)
#define SMV2_ERR_DUPLICATE_PC         (-7)
#define SMV2_ERR_OOM                  (-8)
#define SMV2_ERR_REFMAP               (-9)
#define SMV2_ERR_UNSUPPORTED_DERIVED  (-10)

/* LLVM StackMap v3 Location types (per LLVM docs/StackMaps.rst). */
#define SMV2_LOC_REGISTER     ((uint8_t)1U)
#define SMV2_LOC_DIRECT       ((uint8_t)2U)
#define SMV2_LOC_INDIRECT     ((uint8_t)3U)
#define SMV2_LOC_CONSTANT     ((uint8_t)4U)
#define SMV2_LOC_CONST_INDEX  ((uint8_t)5U)

/* Hard DoS bounds when parsing untrusted or malformed sections. */
#define SMV2_MAX_FUNCTIONS    ((uint32_t)1048576U)
#define SMV2_MAX_CONSTANTS    ((uint32_t)1048576U)
#define SMV2_MAX_RECORDS      ((uint32_t)2097152U)
#define SMV2_MAX_LOCATIONS    ((uint16_t)65535U)

/*
 * Optional hook supplying per-safepoint DWARF/CFI frame geometry and
 * callee-saved register (CSR) save offsets relative to oldSp (curSp).
 * Implementations update inoutFrame->callerSpDeltaBytes,
 * inoutFrame->returnAddrOffset, inoutFrame->csrSaveOffsets[], and
 * inoutFrame->csrPresentMask in place. rawStackSize is the unmodified 64-bit
 * LLVM function stackSize (UINT64_MAX denotes a dynamic/unknown frame size).
 * Returns true if CFI metadata was populated for this safepoint, false to
 * keep defaults (or fall back conservatively for dynamic frames).
 */
typedef bool (*StackMapV2CsrSaveHook)(
    uintptr_t funcAddr,
    uintptr_t strippedPC,
    uint64_t rawStackSize,
    SafepointFrameInfo *inoutFrame,
    void *ctx);

/*
 * Optional hook returning a verified fixed (FP - SP) byte delta for converting
 * FP-indirect stack slots into SP-relative offsets [SP + (fpToSpDelta + off)].
 * Return false for variable or unverified FP frames.
 */
typedef bool (*StackMapV2FpDeltaHook)(
    uintptr_t funcAddr,
    uintptr_t strippedPC,
    uint64_t rawStackSize,
    int64_t *outFpToSpDelta,
    void *ctx);

/*
 * Optional hook invoked when a PC lookup misses .llvm_stackmaps, allowing
 * an external .eh_frame / CFI index to identify a C transition frame whose
 * callee-saved register slots and return address bridge into managed frames.
 * Returns true if outInfo was populated with valid frame geometry
 * (callerSpDeltaBytes > 0, valid returnAddrOffset, and saved CSR offsets).
 */
typedef bool (*StackMapV2TransitionHook)(
    uintptr_t strippedPC,
    SafepointFrameInfo *outInfo,
    void *ctx);

typedef struct StackMapV2Options {
  bool rejectDuplicatePcs;           /* True -> return SMV2_ERR_DUPLICATE_PC */
  bool fallbackOnUnsupportedDerived; /* True -> mark record REFMAP_UNKNOWN_OFFSET
                                        instead of failing parse */
  bool allowNonPointerLocations;     /* True -> skip non-Indirect/non-Reg or
                                        non-pointer-sized direct locations */
  uintptr_t pieSlide;                /* Optional runtime ASLR slide subtracted
                                        in StackMapV2_Lookup */
  StackMapV2CsrSaveHook csrHook;     /* Optional DWARF/CFI CSR/frame hook */
  void *csrHookCtx;
  StackMapV2FpDeltaHook fpDeltaHook; /* Optional verified FP-to-SP delta hook */
  void *fpDeltaHookCtx;
  StackMapV2TransitionHook transitionHook; /* Optional C-transition CFI hook */
  void *transitionHookCtx;
} StackMapV2Options;

typedef struct StackMapV2Stats {
  uint32_t totalFunctions;
  uint32_t totalConstants;
  uint32_t totalRecords;
  uint32_t uniquePcs;
  uint32_t duplicatePcsSkipped;
  uint32_t zeroAddrStubsSkipped;
  uint32_t uniquePoolEntries;
  uint32_t emptyMapRecords;
  uint32_t unknownMapRecords;
  uint32_t derivedPairsEncoded;
  uint32_t derivedFallbacks;
  uint32_t regRootsEncoded;
  uint32_t csrHookHits;
  uint32_t csrHookMisses;
  uint32_t poolBytes;
} StackMapV2Stats;

typedef struct StackMapV2Index {
  uint8_t *pool;
  uint32_t poolSize;
  uintptr_t *pcs;                 /* Sorted SFS_StripCodePtr-keyed PCs */
  SafepointFrameInfo *frames;     /* Parallel to pcs[] */
  uint32_t count;
  uint32_t *hashSlots;            /* Power-of-2 open-addressing -> index */
  uint32_t hashMask;
  uintptr_t pieSlide;             /* Runtime ASLR slide subtracted in Lookup */
  StackMapV2TransitionHook transitionHook;
  void *transitionHookCtx;
  StackMapV2Stats stats;
} StackMapV2Index;

/*
 * Parse one or more concatenated LLVM .llvm_stackmaps v3 sections into a
 * deduplicated ReferenceMap v2 byte pool and sorted + hashed PC index.
 * On error, idx is zeroed and no memory is leaked.
 */
int StackMapV2_Parse(StackMapV2Index *idx,
                     const uint8_t *raw,
                     size_t rawSize,
                     const StackMapV2Options *opts);

void StackMapV2_Destroy(StackMapV2Index *idx);

/*
 * Set or update the runtime PIE/ASLR slide subtracted inside StackMapV2_Lookup.
 */
void StackMapV2_SetPieSlide(StackMapV2Index *idx, uintptr_t pieSlide);

/*
 * StackFrameSliceLookupFn-compatible callback (lookupCtx = const StackMapV2Index *).
 */
StackFrameLookupStatus StackMapV2_Lookup(uintptr_t strippedIP,
                                         SafepointFrameInfo *outInfo,
                                         void *lookupCtx);

/*
 * Lookup helper that strips code-pointer tags (PAC/TBI) and subtracts pieSlide
 * before probing the index.
 */
StackFrameLookupStatus StackMapV2_LookupWithSlide(const StackMapV2Index *idx,
                                                  uintptr_t runtimeIP,
                                                  uintptr_t pieSlide,
                                                  SafepointFrameInfo *outInfo);

/*
 * Architecture helpers mapping DWARF register numbers to canonical CSR indices
 * in [0, REFMAP_MAX_CSR_REGS). Returns UINT32_MAX for non-CSR registers.
 */
uint32_t StackMapV2_DwarfRegToCsrIdx(uint16_t dwarfReg);

/*
 * Default frame-geometry helpers for x86_64 and AArch64 when no external CFI
 * table overrides them.
 *
 * NOTE (AArch64): `StackMapV2_ArchReturnAddrOffset(frameSizeBytes)` returns
 * `frameSizeBytes - sizeof(void *)`, which is exact only when the prologue
 * stores `x30` (LR) at the top slot of the frame. For frames using
 * `stp x29, x30, [sp, #-frameSize]!` (where `x30` sits at `sp + 8`), supply
 * the exact offset via `StackMapV2Options.csrHook` / external CFI metadata.
 */
uint32_t StackMapV2_ArchCallerSpDelta(uint32_t frameSizeBytes);
int32_t StackMapV2_ArchReturnAddrOffset(uint32_t frameSizeBytes);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_STACKMAP_V2_ADAPTER_H */
