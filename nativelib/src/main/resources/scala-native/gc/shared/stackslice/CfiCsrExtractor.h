/*
 * CfiCsrExtractor.h - Clean-room .eh_frame / DWARF CFI callee-saved register
 * (CSR) save-offset extractor for StackMapCsrSaveHook.
 *
 * SPDX-License-Identifier: Apache-2.0
 * Clean-room implementation, C99/C11/C++17 compatible, zero external copyleft
 * dependencies. All unaligned reads use memcpy with strict bounds checking and
 * overflow-safe ULEB128/SLEB128 decoding.
 */

#ifndef SCALANATIVE_CFI_CSR_EXTRACTOR_H
#define SCALANATIVE_CFI_CSR_EXTRACTOR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "StackMapAdapter.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Return codes for index parsing and low-level helpers. */
#define CFI_OK              (0)
#define CFI_ERR_ARG         (-1)
#define CFI_ERR_TRUNCATED   (-2)
#define CFI_ERR_OVERFLOW    (-3)
#define CFI_ERR_FORMAT      (-4)
#define CFI_ERR_LIMIT       (-5)
#define CFI_ERR_OOM         (-6)
#define CFI_ERR_UNSUPPORTED (-7)

/* Hard DoS bounds when parsing untrusted or malformed .eh_frame sections. */
#define CFI_MAX_CIES         ((uint32_t)4096U)
#define CFI_MAX_FDES         ((uint32_t)1048576U)
#define CFI_MAX_STATE_STACK  ((uint32_t)16U)
#define CFI_MAX_INSN_STEPS   ((uint32_t)8192U)
#define CFI_MAX_AUG_LEN      ((uint32_t)64U)
#define CFI_MAX_EXPR_LEN     ((uint32_t)4096U)

/* Target architecture for DWARF register numbering and frame geometry. */
typedef enum CfiArch {
  CFI_ARCH_HOST = 0,
  CFI_ARCH_X86_64 = 1,
  CFI_ARCH_AARCH64 = 2
} CfiArch;

/* Outcome of resolving CSR save offsets at a given PC. */
typedef enum CfiFrameStatus {
  CFI_STATUS_OK_SP_BASED = 0,
  CFI_STATUS_OK_FP_BASED = 1,
  CFI_STATUS_FP_BASED_UNRESOLVED = 2,
  CFI_STATUS_DYNAMIC_CFA = 3,
  CFI_STATUS_INVALID_OFFSET = 4,
  CFI_STATUS_NOT_FOUND = 5,
  CFI_STATUS_ERROR = 6
} CfiFrameStatus;

/* Parsed CIE metadata (slices point into the caller-owned .eh_frame buffer). */
typedef struct CfiCie {
  size_t offset;
  uint8_t version;
  uint8_t fdeEncoding;
  uint8_t lsdaEncoding;
  uint8_t personalityEncoding;
  bool hasAugmentationZ;
  bool isSignalFrame;
  uint8_t addressSize;
  uint64_t codeAlign;
  int64_t dataAlign;
  uint64_t raReg;
  const uint8_t *initInsns;
  size_t initInsnsLen;
  size_t initInsnsOffset;
} CfiCie;

/* Parsed FDE record (sorted by pcBegin for O(log N) lookup). */
typedef struct CfiFde {
  uint64_t pcBegin;
  uint64_t pcEnd;
  uint32_t cieIndex;
  const uint8_t *insns;
  size_t insnsLen;
  size_t insnsOffset;
} CfiFde;

/* Aggregate statistics captured while building a CfiCsrIndex. */
typedef struct CfiParseStats {
  uint32_t totalCies;
  uint32_t totalFdes;
  uint32_t skippedFdes;
  uint32_t truncatedTailBytes;
} CfiParseStats;

/* Parsed .eh_frame index. Caller must keep the backing buffer alive until
 * CfiCsrIndex_Destroy is called. */
typedef struct CfiCsrIndex {
  CfiArch arch;
  uint64_t sectionVAddr;
  uint64_t textBase;
  uint64_t dataBase;
  bool allowFpFrameSizeFallback;
  bool attestNoDynamicStack;
  CfiCie *cies;
  uint32_t cieCount;
  CfiFde *fdes;
  uint32_t fdeCount;
  CfiParseStats stats;
} CfiCsrIndex;

/* Resolved frame layout at a specific PC (offsets relative to SP / curSp). */
typedef struct CfiResolvedFrame {
  CfiFrameStatus status;
  uint64_t fdePcBegin;
  uint64_t fdePcEnd;
  uint16_t cfaReg;
  int64_t cfaOffset;
  bool hasReturnAddrOffset;
  int32_t returnAddrOffset;
  uint32_t callerSpDeltaBytes;
  uint32_t csrPresentMask;
  uint32_t csrSaveOffsets[REFMAP_MAX_CSR_REGS];
  bool isSignalFrame;
  bool raSaved;
  int64_t raOffsetFromCfa;
  int64_t csrOffsetsFromCfa[REFMAP_MAX_CSR_REGS];
  uint32_t csrCfaPresentMask;
} CfiResolvedFrame;

/* Optional parse configuration. */
typedef struct CfiCsrOptions {
  CfiArch arch;
  uint64_t sectionVAddr;
  uint64_t textBase;
  uint64_t dataBase;
  bool allowFpFrameSizeFallback;
  /* Must be explicitly set true alongside allowFpFrameSizeFallback to attest
   * that frames in this image do not use dynamic alloca or stack realignment.
   * Otherwise CfiCsrExtractor_Hook returns false for FP-based frames. */
  bool attestNoDynamicStack;
} CfiCsrOptions;

/*
 * Parse a raw .eh_frame byte buffer into a sorted FDE lookup index.
 * On error, idx is zeroed and no memory is leaked.
 */
int CfiCsrIndex_Parse(CfiCsrIndex *idx,
                      const uint8_t *ehFrame,
                      size_t ehFrameSize,
                      const CfiCsrOptions *opts);

void CfiCsrIndex_Destroy(CfiCsrIndex *idx);

/*
 * Resolve CSR save offsets and frame geometry for pc.
 * If knownFrameSizeBytes != UINT32_MAX and idx->allowFpFrameSizeFallback is
 * true, FP-based frames (rbp on x86_64, x29 on AArch64) are converted to
 * SP-relative offsets using knownFrameSizeBytes; otherwise they return
 * CFI_STATUS_FP_BASED_UNRESOLVED.
 */
CfiFrameStatus CfiCsrIndex_Query(const CfiCsrIndex *idx,
                                 uint64_t pc,
                                 uint32_t knownFrameSizeBytes,
                                 CfiResolvedFrame *outFrame);

/*
 * Resolve CSR save offsets for an explicit FDE index (useful for relocatable
 * object files whose FDE PC ranges are not yet linked/relocated).
 */
CfiFrameStatus CfiCsrIndex_QueryFde(const CfiCsrIndex *idx,
                                    uint32_t fdeIndex,
                                    uint64_t pc,
                                    uint32_t knownFrameSizeBytes,
                                    CfiResolvedFrame *outFrame);

/*
 * StackMapCsrSaveHook-compatible callback (ctx = const CfiCsrIndex *).
 * Queries CFI state at (strippedPC - 1) when strippedPC > funcAddr (handling
 * noreturn tail calls where RA == fde->pcEnd and shrink-wrap epilogues) and
 * verifies fde->pcBegin <= funcAddr. Writes back callerSpDeltaBytes,
 * returnAddrOffset (when saved in CFI), csrSaveOffsets[], and csrPresentMask.
 * Returns true for CFI_STATUS_OK_SP_BASED, or for CFI_STATUS_OK_FP_BASED only
 * when both allowFpFrameSizeFallback and attestNoDynamicStack are enabled.
 */
bool CfiCsrExtractor_Hook(uintptr_t funcAddr,
                          uintptr_t strippedPC,
                          uint64_t rawStackSize,
                          SafepointFrameInfo *inoutFrame,
                          void *ctx);

/*
 * StackMapFpDeltaHook-compatible callback (ctx = const CfiCsrIndex *).
 * Returns true and sets *outFpToSpDelta = (spToCfa - cfaOffset) only for
 * verified fixed FP-based frames when allowFpFrameSizeFallback and
 * attestNoDynamicStack are both enabled.
 */
bool CfiCsrExtractor_FpDeltaHook(uintptr_t funcAddr,
                                 uintptr_t strippedPC,
                                 uint64_t rawStackSize,
                                 int64_t *outFpToSpDelta,
                                 void *ctx);

/*
 * StackMapTransitionHook-compatible callback (ctx = const CfiCsrIndex *).
 * Rejects strippedPC == 0 and queries .eh_frame at (strippedPC - 1) (DWARF
 * RA - 1). Accepts SP-based frames only with known fixed callerSpDeltaBytes
 * and returnAddrOffset, populating outInfo->callerSpDeltaBytes,
 * outInfo->returnAddrOffset, outInfo->csrPresentMask, and
 * outInfo->csrSaveOffsets[]. Returns false for strippedPC == 0, FP-based
 * frames, dynamic CFA, missing FDEs, or invalid expressions so
 * StackFrameSlice safely falls back.
 */
bool CfiCsrExtractor_TransitionHook(uintptr_t strippedPC,
                                    SafepointFrameInfo *outInfo,
                                    void *ctx);

/*
 * Map a DWARF register number to its canonical CSR index in
 * [0, REFMAP_MAX_CSR_REGS) for an explicit architecture.
 * Returns UINT32_MAX for non-CSR registers.
 */
uint32_t CfiCsr_DwarfRegToCsrIdx(CfiArch arch, uint64_t dwarfReg);

/* Safe status name string for diagnostics and logging. */
const char *CfiCsr_StatusName(CfiFrameStatus status);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_CFI_CSR_EXTRACTOR_H */
