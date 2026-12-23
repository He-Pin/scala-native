/*
 * ReferenceMap.h - Compact, zero-allocation GC reference-map codec (v2).
 *
 * SPDX-License-Identifier: Apache-2.0
 * Clean-room implementation using shortest canonical LEB128 varints, ZigZag
 * signed starting slots, gap-minus-1 / count-minus-1 run-length encoding,
 * callee-saved register (CSR) root masks, and transactional 4-phase in-place
 * derived-pointer relativization.
 *
 * Sentinels:
 *   REFMAP_EMPTY_OFFSET   (0xFFFFFFFFU) - Valid safepoint with zero live refs.
 *   REFMAP_UNKNOWN_OFFSET (0xFFFFFFFEU) - Unknown PC (e.g. C/FFI frame).
 * Offset 0 is a valid pool entry offset. tableSize <= REFMAP_MAX_TABLE_SIZE.
 */

#ifndef SCALANATIVE_REFERENCE_MAP_H
#define SCALANATIVE_REFERENCE_MAP_H

#include "SlicePortability.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Hard limits and lookup sentinels. */
#define REFMAP_MAX_TABLE_SIZE  ((uint32_t)0x7FFFFFFFU)
#define REFMAP_UNKNOWN_OFFSET  ((uint32_t)0xFFFFFFFEU)
#define REFMAP_EMPTY_OFFSET    ((uint32_t)0xFFFFFFFFU)
#define REFMAP_MAX_SLOTS       ((uint32_t)65536U)
#define REFMAP_MAX_DERIVED     ((uint32_t)4096U)
#define REFMAP_MAX_CSR_REGS    ((uint32_t)16U)

/* Entry header flags (bits 3..7 reserved and MUST be 0). */
#define REFMAP_FLAG_NARROW_SLOTS   ((uint8_t)0x01U)
#define REFMAP_FLAG_HAS_REG_ROOTS  ((uint8_t)0x02U)
#define REFMAP_FLAG_HAS_DERIVED    ((uint8_t)0x04U)
#define REFMAP_FLAG_MASK           ((uint8_t)(REFMAP_FLAG_NARROW_SLOTS | \
                                              REFMAP_FLAG_HAS_REG_ROOTS | \
                                              REFMAP_FLAG_HAS_DERIVED))

/* Return codes. */
#define REFMAP_OK                 (0)
#define REFMAP_ERR_ARG            (-1)
#define REFMAP_ERR_TRUNCATED      (-2)
#define REFMAP_ERR_OVERFLOW       (-3)
#define REFMAP_ERR_BOUNDS         (-4)
#define REFMAP_ERR_FORMAT         (-5)
#define REFMAP_ERR_LIMIT          (-6)
#define REFMAP_ERR_ALIGNMENT      (-7)
#define REFMAP_ERR_DISJOINT       (-8)
#define REFMAP_ERR_UNKNOWN_IP     (-9)
#define REFMAP_ERR_UNRESOLVED_REG (-10)

typedef enum {
  REFMAP_WALK_SCAN_ONLY = 0,
  REFMAP_WALK_RELOCATE  = 1
} ReferenceMapWalkMode;

typedef struct {
  int32_t startSlot;  /* Slot index for i==0; ignored for i>0 when gap used */
  uint32_t gapMinus1; /* Strictly positive gap - 1 after previous run end (i>0) */
  uint32_t count;     /* Number of consecutive slots (>= 1) */
} ReferenceMapRun;

typedef struct {
  int32_t derivedSlot;   /* Pointer-width slot index of derived pointer */
  uint32_t baseDirectIdx;/* Index into D = [directStack..., directRegs...] */
} ReferenceMapDerivedStack;

typedef struct {
  uint8_t flags;
  uint32_t directRunCount;
  const ReferenceMapRun *directRuns;
  uint32_t directRegMask;
  uint32_t derivedStackCount;
  const ReferenceMapDerivedStack *derivedStack;
  uint32_t derivedRegMask;
  const uint32_t *derivedRegBaseIdx; /* Length = popcount(derivedRegMask) */
} ReferenceMapDesc;

/* Symmetric raw derived entry for ReferenceMap_NormalizeAndEncode. */
typedef struct {
  bool derivedIsReg;       /* True if derived pointer resides in a CSR register */
  uint32_t derivedRegIdx;  /* CSR register index when derivedIsReg is true */
  int32_t slotOffsetBytes; /* Byte offset of derived slot when !derivedIsReg */
  bool baseIsReg;          /* True if base pointer resides in a CSR register */
  uint32_t baseRegIdx;     /* CSR register index when baseIsReg is true */
  int32_t baseOffsetBytes; /* Byte offset of base slot when !baseIsReg */
} ReferenceMapRawDerived;

typedef struct {
  uint8_t flags; /* REFMAP_FLAG_NARROW_SLOTS or 0 */
  uint32_t directStackCount;
  const int32_t *directStackOffsetsBytes;
  uint32_t directRegMask;
  uint32_t derivedCount;
  const ReferenceMapRawDerived *derived;
} ReferenceMapRawDesc;

/* Conservative upper-bound scratch buffer size for NormalizeAndEncode.
 * Callers must validate counts <= REFMAP_MAX_SLOTS / REFMAP_MAX_DERIVED on
 * 32-bit platforms before casting the result to uint32_t scratchCap. */
#define REFMAP_SCRATCH_BYTES(directStackCount, derivedCount) \
  ((size_t)((size_t)(directStackCount) + (size_t)(derivedCount)) * \
       (sizeof(int32_t) + sizeof(ReferenceMapRun)) + \
   (size_t)(derivedCount) * sizeof(ReferenceMapDerivedStack) + \
   (size_t)REFMAP_MAX_CSR_REGS * sizeof(uint32_t) + 64U)

/*
 * Direct-root visitor callback.
 */
typedef void (*ReferenceMapSlotVisitor)(void *slotPtr,
                                        int32_t location,
                                        bool isNarrow,
                                        bool isReg,
                                        void *ctx);

/*
 * Optional batched direct-root visitor callback.
 * Receives validated slot pointers in contiguous order without a per-slot
 * indirect trampoline.
 */
typedef void (*ReferenceMapSlotBatchVisitor)(void **const *slotPtrs,
                                             size_t count,
                                             bool isNarrow,
                                             void *ctx);

/*
 * Optional post-relocation observer for derived pointers.
 * In REFMAP_WALK_RELOCATE mode, *derivedSlotPtr has ALREADY been rewritten to
 * newBase + (oldDerived - oldBase) before this observer is invoked.
 */
typedef void (*ReferenceMapDerivedObserver)(void *derivedSlotPtr,
                                            void *baseSlotPtr,
                                            int32_t derivedLocation,
                                            bool derivedIsReg,
                                            int32_t baseLocation,
                                            bool baseIsReg,
                                            void *ctx);

int ReferenceMap_Encode(const ReferenceMapDesc *desc,
                        uint8_t *outBuf,
                        uint32_t outCap,
                        uint32_t *outBytesWritten);

int ReferenceMap_NormalizeAndEncode(const ReferenceMapRawDesc *raw,
                                    uint8_t *scratchBuf,
                                    uint32_t scratchCap,
                                    uint8_t *outBuf,
                                    uint32_t outCap,
                                    uint32_t *outBytesWritten);

int ReferenceMap_Walk(const uint8_t *table,
                      uint32_t tableSize,
                      uint32_t offset,
                      uintptr_t frameBase,
                      void *const *regSaveAddrs,
                      uint32_t regSaveCount,
                      ReferenceMapWalkMode mode,
                      ReferenceMapSlotVisitor slotVisitor,
                      ReferenceMapDerivedObserver derivedObserver,
                      void *ctx);

int ReferenceMap_WalkBounded(const uint8_t *table,
                             uint32_t tableSize,
                             uint32_t offset,
                             uintptr_t frameBase,
                             uint32_t frameSizeBytes,
                             void *const *regSaveAddrs,
                             uint32_t regSaveCount,
                             ReferenceMapWalkMode mode,
                             ReferenceMapSlotVisitor slotVisitor,
                             ReferenceMapDerivedObserver derivedObserver,
                             void *ctx);

int ReferenceMap_WalkBoundedBatch(const uint8_t *table,
                                  uint32_t tableSize,
                                  uint32_t offset,
                                  uintptr_t frameBase,
                                  uint32_t frameSizeBytes,
                                  void *const *regSaveAddrs,
                                  uint32_t regSaveCount,
                                  ReferenceMapWalkMode mode,
                                  ReferenceMapSlotBatchVisitor batchVisitor,
                                  ReferenceMapSlotVisitor slotVisitor,
                                  ReferenceMapDerivedObserver derivedObserver,
                                  void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_REFERENCE_MAP_H */
