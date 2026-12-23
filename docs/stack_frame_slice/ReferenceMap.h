/*
 * ReferenceMap.h - Compact, zero-allocation GC reference-map codec.
 *
 * License: Apache-2.0
 * Clean-room implementation using ZigZag varint (gap, refsCount) run-length
 * encoding for direct stack slots, compressed/narrow reference flags, and
 * derived pointer pairs.
 *
 * Sentinels:
 *   REFMAP_EMPTY_OFFSET   (UINT32_MAX)     - Valid safepoint with zero live refs.
 *   REFMAP_LOOKUP_UNKNOWN (UINT32_MAX - 1) - Unknown PC (e.g. C/FFI frame).
 * Offset 0 is a normal, valid entry offset inside the encoded pool table.
 *
 * Binary format (byte-aligned stream; no unaligned multi-byte loads):
 *   flags:        uint8  (bit 0: COMPRESSED, bit 1: HAS_DERIVED; bits 2..7 MUST be 0)
 *   runCount:     uvarint32
 *   runs[]:       runCount pairs of (zigzag_i32(gap), uvarint32(refsCount))
 *                 where gap is a signed slot delta from the prior cursor position
 *                 and slot byte offset = slotIndex * (compressed ? 4 : sizeof(void*)).
 *                 After run 0, gap MUST be >= 0 so direct slots are strictly
 *                 monotonic and non-overlapping. Every refsCount MUST be in
 *                 [1, REFMAP_MAX_SLOTS], and total slots <= REFMAP_MAX_SLOTS.
 *   derivedCount: uvarint32 (present iff HAS_DERIVED is set; MUST be > 0)
 *   derived[]:    derivedCount pairs of (zigzag_i32(baseOffset), zigzag_i32(derivedDelta))
 *                 with baseOffset strictly encoded BEFORE derivedDelta, and
 *                 derivedOffset = baseOffset + derivedDelta (bytes from frameBase).
 *
 * Ordering, alignment, overflow & DoS invariants:
 *   - REFMAP_FLAG_COMPRESSED | REFMAP_FLAG_HAS_DERIVED is explicitly rejected
 *     with REFMAP_ERR_FORMAT because narrow 4-byte base slots cannot be
 *     relativized against pointer-width derived slots without heap-base context.
 *   - Direct slot offsets and frameBase MUST be aligned to slot stride
 *     (4 bytes if COMPRESSED, sizeof(void *) otherwise).
 *   - Derived baseOffset, derivedOffset, and frameBase MUST be aligned to
 *     sizeof(void *). derivedDelta MUST be non-zero.
 *   - Every derived[i].baseOffset MUST appear in direct runs[].
 *   - Derived slots MUST NOT overlap each other or any direct slot.
 *   - In relocate mode (derivedVisitor != NULL), walk performs zero-alloc
 *     3-step in-place relativization:
 *       1. Rewrite each *derivedSlot to deltaHeap = oldDerived - oldBase.
 *       2. Run slotVisitor on all direct runs[] (updates *baseSlot per-object).
 *       3. Rewrite each *derivedSlot to newBase + deltaHeap, then invoke
 *          derivedVisitor as a post-relocation observer (it must NOT add a
 *          relocation delta a second time).
 *   - In read-only scan mode (derivedVisitor == NULL), frame memory is never
 *     mutated; every baseOffset is already visited via direct runs[].
 *   - All varints are canonical (no overlong trailing 0x00 byte), <= 5 bytes,
 *     and reject 32-bit overflow.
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

/* Special lookup sentinels (offset 0 is a valid pool entry). */
#define REFMAP_EMPTY_OFFSET   ((uint32_t)0xFFFFFFFFU)
#define REFMAP_LOOKUP_UNKNOWN ((uint32_t)0xFFFFFFFEU)

/* Hard bound on per-run and cumulative direct/derived slots per entry. */
#define REFMAP_MAX_SLOTS ((uint32_t)65536U)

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
#define REFMAP_ERR_NOT_FOUND (-6)

typedef struct {
  int32_t gap;        /* Signed slot delta from previous cursor position */
  uint32_t refsCount; /* Consecutive live reference slots starting at cursor */
} ReferenceMapRun;

typedef struct {
  int32_t baseOffset;   /* Byte offset of base GC pointer relative to frameBase */
  int32_t derivedDelta; /* Non-zero byte delta: derivedOffset = baseOffset + derivedDelta */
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
 *                 Use memcpy (or uintptr_t / uint32_t) according to isCompressed.
 *                 Read-only scanners ignore writes; relocating collectors
 *                 update the slot in place.
 *   byteOffset:   Byte offset of this slot from frameBase.
 *   isCompressed: True if the slot holds a 4-byte narrow reference.
 *   ctx:          Caller-supplied opaque context pointer.
 */
typedef void (*ReferenceMapSlotVisitor)(void *slotPtr,
                                        int32_t byteOffset,
                                        bool isCompressed,
                                        void *ctx);

/*
 * Derived-pointer post-relocation observer callback.
 *   derivedSlotPtr: Address of the derived-pointer slot (pointer-width).
 *                   Already updated to (newBase + (oldDerived - oldBase))
 *                   before this callback is invoked. Do NOT add delta again.
 *   baseSlotPtr:    Address of its corresponding base-pointer slot.
 *   derivedOffset:  Byte offset of derived slot from frameBase.
 *   baseOffset:     Byte offset of base slot from frameBase.
 *   ctx:            Caller-supplied opaque context pointer.
 */
typedef void (*ReferenceMapDerivedVisitor)(void *derivedSlotPtr,
                                           void *baseSlotPtr,
                                           int32_t derivedOffset,
                                           int32_t baseOffset,
                                           void *ctx);

/*
 * Encode a ReferenceMapDesc into outBuf (zero heap allocation).
 * On success, writes byte count into *outBytesWritten and returns REFMAP_OK.
 * If desc has 0 runs and 0 derived pointers, sets *outBytesWritten = 0 and
 * returns REFMAP_OK (callers should store REFMAP_EMPTY_OFFSET).
 * On ANY error, sets *outBytesWritten = 0 (when non-NULL).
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
 * completely inside [frameBase, frameBase + frameSizeBytes) without wraparound.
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
