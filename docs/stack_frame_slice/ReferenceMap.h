/*
 * ReferenceMap.h - Compact, zero-allocation GC reference-map codec.
 *
 * License: Apache-2.0
 * Clean-room implementation using ZigZag varint (gap, refsCount) run-length
 * encoding for direct stack slots, compressed/narrow reference flags, and
 * derived pointer pairs. Offset 0 is reserved as the empty-map sentinel.
 *
 * Binary format (byte-aligned stream; no unaligned multi-byte loads):
 *   flags:        uint8  (bit 0: COMPRESSED, bit 1: HAS_DERIVED; bits 2..7 MUST be 0)
 *   runCount:     uvarint32
 *   runs[]:       runCount pairs of (zigzag_i32(gap), uvarint32(refsCount))
 *                 where gap is a signed slot delta from the prior cursor position
 *                 and slot byte offset = slotIndex * (compressed ? 4 : sizeof(void*)).
 *   derivedCount: uvarint32 (present iff HAS_DERIVED is set)
 *   derived[]:    derivedCount pairs of (zigzag_i32(baseOffset), zigzag_i32(derivedDelta))
 *                 with baseOffset strictly encoded BEFORE derivedDelta, and
 *                 derivedOffset = baseOffset + derivedDelta (bytes from frameBase).
 *
 * Ordering, overflow & DoS invariants:
 *   - All direct slots are visited before any derived-pointer pair so relocating
 *     collectors see updated base slots when visiting derived pointers.
 *   - All varint decodes enforce <= 5 bytes and reject 32-bit overflow.
 *   - runCount and derivedCount are validated in O(1) against remaining buffer
 *     bytes (minimum 2 bytes per entry).
 *   - All slot cursor updates, stride multiplications, run end offsets, and
 *     derived offset sums are checked against overflow in O(1) before looping
 *     or forming any pointer.
 *   - ReferenceMap_WalkBounded enforces [0, frameSizeBytes] bounds for every
 *     visited direct and derived slot.
 *   - Encoder and decoder perform zero heap allocation.
 */

#ifndef SCALANATIVE_REFERENCE_MAP_H
#define SCALANATIVE_REFERENCE_MAP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Offset 0 always denotes an empty reference map (zero live references). */
#define REFMAP_EMPTY_OFFSET ((uint32_t)0U)

/* Entry header flags (1 byte per non-empty map entry). */
#define REFMAP_FLAG_COMPRESSED  ((uint8_t)0x01U) /* 4-byte narrow ref slots */
#define REFMAP_FLAG_HAS_DERIVED ((uint8_t)0x02U) /* Derived pointer pairs follow */
#define REFMAP_FLAG_MASK        ((uint8_t)(REFMAP_FLAG_COMPRESSED | REFMAP_FLAG_HAS_DERIVED))

/* Return codes for ReferenceMap_Encode / ReferenceMap_Walk*. */
#define REFMAP_OK            (0)
#define REFMAP_ERR_ARG       (-1)
#define REFMAP_ERR_TRUNCATED (-2)
#define REFMAP_ERR_OVERFLOW  (-3)
#define REFMAP_ERR_BOUNDS    (-4)
#define REFMAP_ERR_FORMAT    (-5)

typedef struct {
  int32_t gap;        /* Signed slot delta from previous cursor position */
  uint32_t refsCount; /* Consecutive live reference slots starting at cursor */
} ReferenceMapRun;

typedef struct {
  int32_t baseOffset;   /* Byte offset of base GC pointer relative to frameBase */
  int32_t derivedDelta; /* Byte delta: derivedOffset = baseOffset + derivedDelta */
} ReferenceMapDerived;

typedef struct {
  uint8_t flags;
  uint32_t runCount;
  const ReferenceMapRun *runs;
  uint32_t derivedCount;
  const ReferenceMapDerived *derived;
} ReferenceMapDesc;

/*
 * Slot visitor callback.
 *   slotPtr:      Address of the reference slot inside the frame payload.
 *                 Cast to (void **) when !isCompressed, or (uint32_t *) when
 *                 isCompressed. Read-only scanners ignore writes; relocating
 *                 collectors update *slotPtr in place.
 *   byteOffset:   Byte offset of this slot from frameBase.
 *   isCompressed: True if the slot holds a 4-byte narrow reference.
 *   ctx:          Caller-supplied opaque context pointer.
 */
typedef void (*ReferenceMapSlotVisitor)(void *slotPtr,
                                        int32_t byteOffset,
                                        bool isCompressed,
                                        void *ctx);

/*
 * Derived-pointer visitor callback.
 *   derivedSlotPtr: Address of the derived-pointer slot (always pointer-sized).
 *   baseSlotPtr:    Address of its corresponding base-pointer slot.
 *   derivedOffset:  Byte offset of derived slot from frameBase.
 *   baseOffset:     Byte offset of base slot from frameBase.
 *   ctx:            Caller-supplied opaque context pointer.
 */
typedef void (*ReferenceMapDerivedVisitor)(void **derivedSlotPtr,
                                           void **baseSlotPtr,
                                           int32_t derivedOffset,
                                           int32_t baseOffset,
                                           void *ctx);

/*
 * Encode a ReferenceMapDesc into outBuf (zero heap allocation).
 * On success, writes byte count into *outBytesWritten and returns REFMAP_OK.
 * If desc has 0 runs and 0 derived pointers, *outBytesWritten is set to 0
 * (callers should reference REFMAP_EMPTY_OFFSET directly).
 */
int ReferenceMap_Encode(const ReferenceMapDesc *desc,
                        uint8_t *outBuf,
                        uint32_t outCap,
                        uint32_t *outBytesWritten);

/*
 * Walk a compact reference map at `offset` within `table[0..tableSize)`.
 * Zero heap allocation. Allows signed (including negative) frame offsets.
 */
int ReferenceMap_Walk(const uint8_t *table,
                      uint32_t tableSize,
                      uint32_t offset,
                      uintptr_t frameBase,
                      ReferenceMapSlotVisitor slotVisitor,
                      ReferenceMapDerivedVisitor derivedVisitor,
                      void *ctx);

/*
 * Bounded variant verifying every visited direct and derived slot lies
 * completely inside [frameBase, frameBase + frameSizeBytes).
 */
int ReferenceMap_WalkBounded(const uint8_t *table,
                             uint32_t tableSize,
                             uint32_t offset,
                             uintptr_t frameBase,
                             uint32_t frameSizeBytes,
                             ReferenceMapSlotVisitor slotVisitor,
                             ReferenceMapDerivedVisitor derivedVisitor,
                             void *ctx);

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_REFERENCE_MAP_H */
