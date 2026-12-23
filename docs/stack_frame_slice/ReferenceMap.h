/*
 * ReferenceMap.h - Compact, zero-allocation GC reference-map codec (v2).
 *
 * License: Apache-2.0
 * Clean-room implementation using shortest canonical LEB128 varints, ZigZag
 * signed starting slots, gap-minus-1 / count-minus-1 run-length encoding,
 * callee-saved register (CSR) root masks, and transactional 4-phase in-place
 * derived-pointer relativization.
 *
 * Sentinels:
 *   REFMAP_EMPTY_OFFSET   (0xFFFFFFFFU) - Valid safepoint with zero live refs.
 *   REFMAP_UNKNOWN_OFFSET (0xFFFFFFFEU) - Unknown PC (e.g. C/FFI frame).
 * Offset 0 is a valid pool entry offset. tableSize <= REFMAP_MAX_TABLE_SIZE.
 *
 * Canonical wire format (byte-aligned LEB128 stream):
 *   flags:            uint8
 *                       bit 0: REFMAP_FLAG_NARROW_SLOTS   (0x01)
 *                       bit 1: REFMAP_FLAG_HAS_REG_ROOTS  (0x02)
 *                       bit 2: REFMAP_FLAG_HAS_DERIVED    (0x04)
 *                       bits 3..7 MUST be 0.
 *                       NARROW_SLOTS cannot coexist with HAS_REG_ROOTS or
 *                       HAS_DERIVED.
 *   directRunCount:   uvarint32 (0 allowed iff HAS_REG_ROOTS is set)
 *   directRuns[]:     for i == 0:
 *                       (zigzag_i32(startSlot), uvarint32(countMinus1))
 *                     for i > 0:
 *                       (uvarint32(gapMinus1), uvarint32(countMinus1))
 *                     where slot byte offset = slotIndex * slotStride.
 *                     Enforces strictly monotonic, non-overlapping, non-empty
 *                     runs with minimal representation (no adjacent runs).
 *   directRegMask:    uvarint32 (present iff HAS_REG_ROOTS; bits >= MAX_CSR_REGS
 *                     must be 0; must be non-zero).
 *   If HAS_DERIVED is set:
 *     derivedStackCount: uvarint32
 *     derivedRegMask:    uvarint32 (bits >= MAX_CSR_REGS must be 0;
 *                        (directRegMask & derivedRegMask) == 0;
 *                        derivedStackCount + popcount(derivedRegMask) > 0)
 *     derivedStack[]:    for i == 0:
 *                          (zigzag_i32(firstSlot), uvarint32(baseDirectIdx))
 *                        for i > 0:
 *                          (uvarint32(slotGapMinus1), uvarint32(baseDirectIdx))
 *                        where baseDirectIdx < |D| (|D| = directStack + popcount(directRegMask)).
 *     derivedRegs[]:     for each set bit in derivedRegMask (ascending):
 *                          uvarint32(baseDirectIdx) where baseDirectIdx < |D|.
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
#define REFMAP_OK               (0)
#define REFMAP_ERR_ARG          (-1)
#define REFMAP_ERR_TRUNCATED    (-2)
#define REFMAP_ERR_OVERFLOW     (-3)
#define REFMAP_ERR_BOUNDS       (-4)
#define REFMAP_ERR_FORMAT       (-5)
#define REFMAP_ERR_LIMIT        (-6)
#define REFMAP_ERR_ALIGNMENT    (-7)
#define REFMAP_ERR_DISJOINT     (-8)
#define REFMAP_ERR_UNKNOWN_IP   (-9)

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

/* Normalized raw input descriptor for ReferenceMap_NormalizeAndEncode. */
typedef struct {
  int32_t slotOffsetBytes; /* Byte offset of derived pointer slot */
  int32_t baseOffsetBytes; /* Byte offset of base pointer slot */
  bool baseIsReg;          /* True if base resides in CSR register */
  uint32_t baseRegIdx;     /* CSR register index when baseIsReg */
} ReferenceMapRawDerived;

typedef struct {
  uint8_t flags; /* REFMAP_FLAG_NARROW_SLOTS or 0 */
  uint32_t directStackCount;
  const int32_t *directStackOffsetsBytes;
  uint32_t directRegMask;
  uint32_t derivedCount;
  const ReferenceMapRawDerived *derived;
  uint32_t derivedRegMask;
  const uint32_t *derivedRegBaseIdx;
} ReferenceMapRawDesc;

/*
 * Direct-root visitor callback.
 *   slotPtr:    Address of slot inside frame payload or regSaveAddrs[regIdx].
 *   location:   Byte offset from frameBase (stack) or regIdx (when isReg).
 *   isNarrow:   True if 4-byte narrow reference slot.
 *   isReg:      True if slot lives in a callee-saved register save slot.
 *   ctx:        Caller-supplied opaque context pointer.
 */
typedef void (*ReferenceMapSlotVisitor)(void *slotPtr,
                                        int32_t location,
                                        bool isNarrow,
                                        bool isReg,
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

/*
 * Encode a pre-validated canonical ReferenceMapDesc into outBuf.
 * Zero heap allocation. On ANY error, sets *outBytesWritten = 0U.
 */
int ReferenceMap_Encode(const ReferenceMapDesc *desc,
                        uint8_t *outBuf,
                        uint32_t outCap,
                        uint32_t *outBytesWritten);

/*
 * Zero-malloc normalizer + encoder: sorts/dedups direct stack slots,
 * auto-inserts any missing derived base slot into direct roots D, builds
 * canonical ReferenceMapRuns and derived entries inside caller-supplied
 * scratchBuf, and writes canonical bytes into outBuf.
 * On ANY error, sets *outBytesWritten = 0U.
 */
int ReferenceMap_NormalizeAndEncode(const ReferenceMapRawDesc *raw,
                                    uint8_t *scratchBuf,
                                    uint32_t scratchCap,
                                    uint8_t *outBuf,
                                    uint32_t outCap,
                                    uint32_t *outBytesWritten);

/*
 * Unbounded walk (allows signed/negative frame offsets for downward stacks).
 */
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

/*
 * Bounded walk verifying every visited stack slot lies completely inside
 * [frameBase, frameBase + frameSizeBytes) without uintptr_t wraparound.
 */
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

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_REFERENCE_MAP_H */
