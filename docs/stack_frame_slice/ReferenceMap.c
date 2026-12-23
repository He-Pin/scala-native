/*
 * ReferenceMap.c - Compact, zero-allocation GC reference-map codec.
 *
 * License: Apache-2.0
 * Clean-room implementation using ZigZag varint (gap, refsCount) run-length
 * encoding for direct stack slots, compressed/narrow reference flags, and
 * derived pointer pairs.
 */

#include "ReferenceMap.h"

#include <limits.h>
#include <string.h>

/* Pure unsigned ZigZag encoding/decoding — zero signed-shift UB across all
 * int32_t values including INT32_MIN. */
static uint32_t zigzag_encode_i32(int32_t v) {
  uint32_t uv = (uint32_t)v;
  uint32_t mask = (uint32_t)(0U - (uv >> 31));
  return (uv << 1) ^ mask;
}

static int32_t zigzag_decode_i32(uint32_t z) {
  uint32_t uval = (z >> 1) ^ (uint32_t)(0U - (z & 1U));
  int32_t out;
  memcpy(&out, &uval, sizeof(out));
  return out;
}

static int write_uvarint(uint8_t *buf, uint32_t cap, uint32_t *pos, uint32_t v) {
  do {
    if (*pos >= cap) {
      return REFMAP_ERR_OVERFLOW;
    }
    uint8_t byte = (uint8_t)(v & 0x7FU);
    v >>= 7;
    if (v != 0U) {
      byte |= 0x80U;
    }
    buf[(*pos)++] = byte;
  } while (v != 0U);
  return REFMAP_OK;
}

static int read_uvarint(const uint8_t *buf, uint32_t size, uint32_t *pos,
                        uint32_t *outVal) {
  uint32_t result = 0U;
  uint32_t shift = 0U;
  for (uint32_t i = 0; i < 5U; ++i) {
    if (*pos >= size) {
      return REFMAP_ERR_TRUNCATED;
    }
    uint8_t byte = buf[(*pos)++];
    /* 5th byte holds at most the top 4 bits of a uint32_t. */
    if (i == 4U && (byte & 0xF0U) != 0U) {
      return REFMAP_ERR_OVERFLOW;
    }
    result |= (uint32_t)(byte & 0x7FU) << shift;
    if ((byte & 0x80U) == 0U) {
      *outVal = result;
      return REFMAP_OK;
    }
    shift += 7U;
  }
  return REFMAP_ERR_OVERFLOW;
}

static int add_i64_checked(int64_t a, int64_t b, int64_t *out) {
  if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
    return REFMAP_ERR_OVERFLOW;
  }
  *out = a + b;
  return REFMAP_OK;
}

static uintptr_t offset_ptr_bytes(uintptr_t base, int32_t byteOff) {
  if (byteOff >= 0) {
    return base + (uintptr_t)(uint32_t)byteOff;
  }
  uint32_t mag = (uint32_t)(0U - (uint32_t)byteOff);
  return base - (uintptr_t)mag;
}

static int check_frame_bounds(int32_t byteOff, uint32_t width,
                              uint32_t frameSizeBytes) {
  if (byteOff < 0) {
    return REFMAP_ERR_BOUNDS;
  }
  uint64_t end = (uint64_t)(uint32_t)byteOff + (uint64_t)width;
  if (end > (uint64_t)frameSizeBytes) {
    return REFMAP_ERR_BOUNDS;
  }
  return REFMAP_OK;
}

int ReferenceMap_Encode(const ReferenceMapDesc *desc,
                        uint8_t *outBuf,
                        uint32_t outCap,
                        uint32_t *outBytesWritten) {
  if (desc == NULL || outBytesWritten == NULL) {
    return REFMAP_ERR_ARG;
  }
  if ((desc->flags & (uint8_t)(~REFMAP_FLAG_COMPRESSED)) != 0U) {
    return REFMAP_ERR_FORMAT;
  }
  if (desc->runCount == 0U && desc->derivedCount == 0U) {
    *outBytesWritten = 0U;
    return REFMAP_OK;
  }
  if (outBuf == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (desc->runCount > 0U && desc->runs == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (desc->derivedCount > 0U && desc->derived == NULL) {
    return REFMAP_ERR_ARG;
  }

  uint8_t flags = (uint8_t)(desc->flags & REFMAP_FLAG_COMPRESSED);
  if (desc->derivedCount > 0U) {
    flags |= REFMAP_FLAG_HAS_DERIVED;
  }

  uint32_t pos = 0U;
  if (pos >= outCap) {
    return REFMAP_ERR_OVERFLOW;
  }
  outBuf[pos++] = flags;

  int rc = write_uvarint(outBuf, outCap, &pos, desc->runCount);
  if (rc != REFMAP_OK) return rc;

  for (uint32_t i = 0; i < desc->runCount; ++i) {
    rc = write_uvarint(outBuf, outCap, &pos,
                       zigzag_encode_i32(desc->runs[i].gap));
    if (rc != REFMAP_OK) return rc;
    rc = write_uvarint(outBuf, outCap, &pos, desc->runs[i].refsCount);
    if (rc != REFMAP_OK) return rc;
  }

  /* Derived pointers are encoded strictly after direct runs, with baseOffset
   * before derivedDelta. */
  if (desc->derivedCount > 0U) {
    rc = write_uvarint(outBuf, outCap, &pos, desc->derivedCount);
    if (rc != REFMAP_OK) return rc;
    for (uint32_t i = 0; i < desc->derivedCount; ++i) {
      rc = write_uvarint(outBuf, outCap, &pos,
                         zigzag_encode_i32(desc->derived[i].baseOffset));
      if (rc != REFMAP_OK) return rc;
      rc = write_uvarint(outBuf, outCap, &pos,
                         zigzag_encode_i32(desc->derived[i].derivedDelta));
      if (rc != REFMAP_OK) return rc;
    }
  }

  *outBytesWritten = pos;
  return REFMAP_OK;
}

static int walk_internal(const uint8_t *table,
                         uint32_t tableSize,
                         uint32_t offset,
                         uintptr_t frameBase,
                         bool hasFrameBound,
                         uint32_t frameSizeBytes,
                         ReferenceMapSlotVisitor slotVisitor,
                         ReferenceMapDerivedVisitor derivedVisitor,
                         void *ctx) {
  if (offset == REFMAP_EMPTY_OFFSET) {
    return REFMAP_OK;
  }
  if (table == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (offset >= tableSize) {
    return REFMAP_ERR_BOUNDS;
  }

  uint32_t pos = offset;
  uint8_t flags = table[pos++];
  if ((flags & (uint8_t)(~REFMAP_FLAG_MASK)) != 0U) {
    return REFMAP_ERR_FORMAT;
  }
  bool isCompressed = (flags & REFMAP_FLAG_COMPRESSED) != 0U;
  bool hasDerived = (flags & REFMAP_FLAG_HAS_DERIVED) != 0U;
  int64_t slotStride = isCompressed ? 4 : (int64_t)sizeof(void *);
  uint32_t slotWidth = (uint32_t)slotStride;
  int64_t minSlot = INT32_MIN / slotStride;
  int64_t maxSlot = INT32_MAX / slotStride;

  uint32_t runCount = 0U;
  int rc = read_uvarint(table, tableSize, &pos, &runCount);
  if (rc != REFMAP_OK) return rc;

  /* O(1) DoS guard: each run requires at least 2 bytes (gap + refsCount). */
  if (runCount > (tableSize - pos) / 2U) {
    return REFMAP_ERR_TRUNCATED;
  }

  int64_t cursorSlot = 0;
  for (uint32_t i = 0; i < runCount; ++i) {
    uint32_t zzGap = 0U;
    uint32_t refsCount = 0U;
    rc = read_uvarint(table, tableSize, &pos, &zzGap);
    if (rc != REFMAP_OK) return rc;
    rc = read_uvarint(table, tableSize, &pos, &refsCount);
    if (rc != REFMAP_OK) return rc;

    rc = add_i64_checked(cursorSlot, (int64_t)zigzag_decode_i32(zzGap),
                         &cursorSlot);
    if (rc != REFMAP_OK) return rc;

    int64_t nextCursor = 0;
    rc = add_i64_checked(cursorSlot, (int64_t)refsCount, &nextCursor);
    if (rc != REFMAP_OK) return rc;

    /* O(1) range/overflow check before iterating refsCount. */
    if (refsCount > 0U) {
      int64_t lastSlot = nextCursor - 1;
      if (cursorSlot < minSlot || lastSlot > maxSlot) {
        return REFMAP_ERR_OVERFLOW;
      }
      if (hasFrameBound) {
        int32_t startOff = (int32_t)(cursorSlot * slotStride);
        int32_t lastOff = (int32_t)(lastSlot * slotStride);
        rc = check_frame_bounds(startOff, slotWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
        rc = check_frame_bounds(lastOff, slotWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
      }
      if (slotVisitor != NULL) {
        for (uint32_t r = 0; r < refsCount; ++r) {
          int32_t byteOff = (int32_t)((cursorSlot + (int64_t)r) * slotStride);
          void *slotPtr = (void *)offset_ptr_bytes(frameBase, byteOff);
          slotVisitor(slotPtr, byteOff, isCompressed, ctx);
        }
      }
    }
    cursorSlot = nextCursor;
  }

  if (hasDerived) {
    uint32_t derivedCount = 0U;
    rc = read_uvarint(table, tableSize, &pos, &derivedCount);
    if (rc != REFMAP_OK) return rc;

    /* O(1) DoS guard: each derived pair requires at least 2 bytes. */
    if (derivedCount > (tableSize - pos) / 2U) {
      return REFMAP_ERR_TRUNCATED;
    }

    for (uint32_t i = 0; i < derivedCount; ++i) {
      uint32_t zzBase = 0U;
      uint32_t zzDelta = 0U;
      rc = read_uvarint(table, tableSize, &pos, &zzBase);
      if (rc != REFMAP_OK) return rc;
      rc = read_uvarint(table, tableSize, &pos, &zzDelta);
      if (rc != REFMAP_OK) return rc;

      int32_t baseOff = zigzag_decode_i32(zzBase);
      int32_t delta = zigzag_decode_i32(zzDelta);
      int64_t derivedOff64 = (int64_t)baseOff + (int64_t)delta;
      if (derivedOff64 < INT32_MIN || derivedOff64 > INT32_MAX) {
        return REFMAP_ERR_OVERFLOW;
      }
      int32_t derivedOff = (int32_t)derivedOff64;
      if (hasFrameBound) {
        rc = check_frame_bounds(baseOff, (uint32_t)sizeof(void *),
                                frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
        rc = check_frame_bounds(derivedOff, (uint32_t)sizeof(void *),
                                frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
      }
      if (derivedVisitor != NULL) {
        void **baseSlot = (void **)offset_ptr_bytes(frameBase, baseOff);
        void **derivedSlot = (void **)offset_ptr_bytes(frameBase, derivedOff);
        derivedVisitor(derivedSlot, baseSlot, derivedOff, baseOff, ctx);
      }
    }
  }

  return REFMAP_OK;
}

int ReferenceMap_Walk(const uint8_t *table,
                      uint32_t tableSize,
                      uint32_t offset,
                      uintptr_t frameBase,
                      ReferenceMapSlotVisitor slotVisitor,
                      ReferenceMapDerivedVisitor derivedVisitor,
                      void *ctx) {
  return walk_internal(table, tableSize, offset, frameBase, false, 0U,
                       slotVisitor, derivedVisitor, ctx);
}

int ReferenceMap_WalkBounded(const uint8_t *table,
                             uint32_t tableSize,
                             uint32_t offset,
                             uintptr_t frameBase,
                             uint32_t frameSizeBytes,
                             ReferenceMapSlotVisitor slotVisitor,
                             ReferenceMapDerivedVisitor derivedVisitor,
                             void *ctx) {
  return walk_internal(table, tableSize, offset, frameBase, true,
                       frameSizeBytes, slotVisitor, derivedVisitor, ctx);
}
