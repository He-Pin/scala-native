/*
 * ReferenceMap.c - Compact, zero-allocation GC reference-map codec.
 *
 * License: Apache-2.0
 * Clean-room implementation using canonical ZigZag varint (gap, refsCount)
 * run-length encoding for direct stack slots, compressed/narrow reference
 * flags, and 3-step in-place relativized derived pointer pairs.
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
    /* Reject overlong non-canonical varints (trailing zero continuation). */
    if (i > 0U && byte == 0U) {
      return REFMAP_ERR_FORMAT;
    }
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

static int offset_ptr_bytes_checked(uintptr_t base, int32_t byteOff,
                                    uint32_t width, uintptr_t *outPtr) {
  uintptr_t addr;
  if (byteOff >= 0) {
    uintptr_t off = (uintptr_t)(uint32_t)byteOff;
    if (off > UINTPTR_MAX - base) {
      return REFMAP_ERR_OVERFLOW;
    }
    addr = base + off;
  } else {
    uint32_t mag = (uint32_t)(0U - (uint32_t)byteOff);
    if ((uintptr_t)mag > base) {
      return REFMAP_ERR_BOUNDS;
    }
    addr = base - (uintptr_t)mag;
  }
  if ((uintptr_t)width > UINTPTR_MAX - addr) {
    return REFMAP_ERR_OVERFLOW;
  }
  *outPtr = addr;
  return REFMAP_OK;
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

static bool is_aligned_i32(int32_t byteOff, uint32_t align) {
  uint32_t mask = align - 1U;
  return (((uint32_t)byteOff) & mask) == 0U;
}

static bool ranges_overlap(int64_t aStart, int64_t aWidth,
                           int64_t bStart, int64_t bWidth) {
  return (aStart < bStart + bWidth) && (bStart < aStart + aWidth);
}

static int validate_derived_pair_encode(const ReferenceMapDesc *desc,
                                        uint32_t idx,
                                        int64_t slotStride,
                                        uint32_t ptrWidth) {
  int32_t baseOff = desc->derived[idx].baseOffset;
  int32_t delta = desc->derived[idx].derivedDelta;
  if (delta == 0) {
    return REFMAP_ERR_FORMAT;
  }
  if (!is_aligned_i32(baseOff, ptrWidth)) {
    return REFMAP_ERR_FORMAT;
  }
  int64_t derivedOff64 = (int64_t)baseOff + (int64_t)delta;
  if (derivedOff64 < INT32_MIN || derivedOff64 > INT32_MAX) {
    return REFMAP_ERR_OVERFLOW;
  }
  int32_t derivedOff = (int32_t)derivedOff64;
  if (!is_aligned_i32(derivedOff, ptrWidth)) {
    return REFMAP_ERR_FORMAT;
  }

  /* Check derived slot does not overlap any earlier derived slot. */
  for (uint32_t j = 0; j < idx; ++j) {
    int64_t prevDerived =
        (int64_t)desc->derived[j].baseOffset + (int64_t)desc->derived[j].derivedDelta;
    if (ranges_overlap(derivedOff64, (int64_t)ptrWidth,
                       prevDerived, (int64_t)ptrWidth)) {
      return REFMAP_ERR_FORMAT;
    }
  }

  /* Verify baseOff is present in direct runs[] and derivedOff does not overlap
   * any direct slot. */
  bool foundBase = false;
  int64_t cursorSlot = 0;
  for (uint32_t r = 0; r < desc->runCount; ++r) {
    cursorSlot += (int64_t)desc->runs[r].gap;
    int64_t runStartByte = cursorSlot * slotStride;
    int64_t runByteLen = (int64_t)desc->runs[r].refsCount * slotStride;
    if ((int64_t)baseOff >= runStartByte &&
        (int64_t)baseOff < runStartByte + runByteLen) {
      foundBase = true;
    }
    if (ranges_overlap(derivedOff64, (int64_t)ptrWidth,
                       runStartByte, runByteLen)) {
      return REFMAP_ERR_FORMAT;
    }
    cursorSlot += (int64_t)desc->runs[r].refsCount;
  }
  return foundBase ? REFMAP_OK : REFMAP_ERR_FORMAT;
}

int ReferenceMap_Encode(const ReferenceMapDesc *desc,
                        uint8_t *outBuf,
                        uint32_t outCap,
                        uint32_t *outBytesWritten) {
  if (outBytesWritten != NULL) {
    *outBytesWritten = 0U;
  }
  if (desc == NULL || outBytesWritten == NULL) {
    return REFMAP_ERR_ARG;
  }
  if ((desc->flags & (uint8_t)(~REFMAP_FLAG_MASK)) != 0U) {
    return REFMAP_ERR_FORMAT;
  }
  bool isCompressed = (desc->flags & REFMAP_FLAG_COMPRESSED) != 0U;
  bool wantsDerivedFlag = (desc->flags & REFMAP_FLAG_HAS_DERIVED) != 0U;
  if (wantsDerivedFlag && desc->derivedCount == 0U) {
    return REFMAP_ERR_FORMAT;
  }
  if (isCompressed && (desc->derivedCount > 0U || wantsDerivedFlag)) {
    return REFMAP_ERR_FORMAT;
  }
  if (desc->runCount == 0U && desc->derivedCount == 0U) {
    *outBytesWritten = 0U;
    return REFMAP_OK;
  }
  if (desc->runCount == 0U && desc->derivedCount > 0U) {
    return REFMAP_ERR_FORMAT;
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

  int64_t slotStride = isCompressed ? 4 : (int64_t)sizeof(void *);
  int64_t minSlot = INT32_MIN / slotStride;
  int64_t maxSlot = INT32_MAX / slotStride;
  uint32_t ptrWidth = (uint32_t)sizeof(void *);

  /* Mirror Walk validations on direct runs[]. */
  int64_t cursorSlot = 0;
  uint64_t totalSlots = 0U;
  for (uint32_t i = 0; i < desc->runCount; ++i) {
    int32_t gap = desc->runs[i].gap;
    uint32_t refsCount = desc->runs[i].refsCount;
    if (i > 0U && gap < 0) {
      return REFMAP_ERR_FORMAT;
    }
    if (refsCount == 0U || refsCount > REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_OVERFLOW;
    }
    totalSlots += (uint64_t)refsCount;
    if (totalSlots > (uint64_t)REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_OVERFLOW;
    }
    int rc = add_i64_checked(cursorSlot, (int64_t)gap, &cursorSlot);
    if (rc != REFMAP_OK) return rc;
    int64_t nextCursor = 0;
    rc = add_i64_checked(cursorSlot, (int64_t)refsCount, &nextCursor);
    if (rc != REFMAP_OK) return rc;
    int64_t lastSlot = nextCursor - 1;
    if (cursorSlot < minSlot || lastSlot > maxSlot) {
      return REFMAP_ERR_OVERFLOW;
    }
    cursorSlot = nextCursor;
  }

  /* Mirror Walk validations on derived[]. */
  if (desc->derivedCount > REFMAP_MAX_SLOTS) {
    return REFMAP_ERR_OVERFLOW;
  }
  for (uint32_t i = 0; i < desc->derivedCount; ++i) {
    int rc = validate_derived_pair_encode(desc, i, slotStride, ptrWidth);
    if (rc != REFMAP_OK) return rc;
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

static int verify_derived_against_runs(const uint8_t *table,
                                       uint32_t tableSize,
                                       uint32_t runsStartPos,
                                       uint32_t runCount,
                                       int64_t slotStride,
                                       uint32_t ptrWidth,
                                       int32_t baseOff,
                                       int64_t derivedOff64) {
  bool foundBase = false;
  uint32_t rpos = runsStartPos;
  int64_t cursorSlot = 0;
  for (uint32_t r = 0; r < runCount; ++r) {
    uint32_t zzGap = 0U;
    uint32_t refsCount = 0U;
    int rc = read_uvarint(table, tableSize, &rpos, &zzGap);
    if (rc != REFMAP_OK) return rc;
    rc = read_uvarint(table, tableSize, &rpos, &refsCount);
    if (rc != REFMAP_OK) return rc;
    cursorSlot += (int64_t)zigzag_decode_i32(zzGap);
    int64_t runStartByte = cursorSlot * slotStride;
    int64_t runByteLen = (int64_t)refsCount * slotStride;
    if ((int64_t)baseOff >= runStartByte &&
        (int64_t)baseOff < runStartByte + runByteLen) {
      foundBase = true;
    }
    if (ranges_overlap(derivedOff64, (int64_t)ptrWidth,
                       runStartByte, runByteLen)) {
      return REFMAP_ERR_FORMAT;
    }
    cursorSlot += (int64_t)refsCount;
  }
  return foundBase ? REFMAP_OK : REFMAP_ERR_FORMAT;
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
  if (offset == REFMAP_LOOKUP_UNKNOWN) {
    return REFMAP_ERR_NOT_FOUND;
  }
  if (table == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (offset >= tableSize) {
    return REFMAP_ERR_BOUNDS;
  }
  if (hasFrameBound && frameSizeBytes > UINTPTR_MAX - frameBase) {
    return REFMAP_ERR_BOUNDS;
  }

  uint32_t pos = offset;
  uint8_t flags = table[pos++];
  if ((flags & (uint8_t)(~REFMAP_FLAG_MASK)) != 0U) {
    return REFMAP_ERR_FORMAT;
  }
  bool isCompressed = (flags & REFMAP_FLAG_COMPRESSED) != 0U;
  bool hasDerived = (flags & REFMAP_FLAG_HAS_DERIVED) != 0U;
  if (isCompressed && hasDerived) {
    return REFMAP_ERR_FORMAT;
  }

  int64_t slotStride = isCompressed ? 4 : (int64_t)sizeof(void *);
  uint32_t slotWidth = (uint32_t)slotStride;
  uint32_t ptrWidth = (uint32_t)sizeof(void *);
  if ((frameBase & (uintptr_t)(slotWidth - 1U)) != 0U) {
    return REFMAP_ERR_ARG;
  }
  int64_t minSlot = INT32_MIN / slotStride;
  int64_t maxSlot = INT32_MAX / slotStride;

  uint32_t runCount = 0U;
  int rc = read_uvarint(table, tableSize, &pos, &runCount);
  if (rc != REFMAP_OK) return rc;
  if (runCount == 0U) {
    return REFMAP_ERR_FORMAT;
  }

  /* O(1) DoS guard: each run requires at least 2 bytes (gap + refsCount). */
  if (runCount > (tableSize - pos) / 2U) {
    return REFMAP_ERR_TRUNCATED;
  }

  /* Pass 0: validate all direct runs in O(runCount) BEFORE any visitor call or
   * frame mutation. */
  uint32_t runsStartPos = pos;
  int64_t cursorSlot = 0;
  uint64_t totalSlots = 0U;
  for (uint32_t i = 0; i < runCount; ++i) {
    uint32_t zzGap = 0U;
    uint32_t refsCount = 0U;
    rc = read_uvarint(table, tableSize, &pos, &zzGap);
    if (rc != REFMAP_OK) return rc;
    rc = read_uvarint(table, tableSize, &pos, &refsCount);
    if (rc != REFMAP_OK) return rc;

    int32_t gap = zigzag_decode_i32(zzGap);
    if (i > 0U && gap < 0) {
      return REFMAP_ERR_FORMAT;
    }
    if (refsCount == 0U || refsCount > REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_OVERFLOW;
    }
    totalSlots += (uint64_t)refsCount;
    if (totalSlots > (uint64_t)REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_OVERFLOW;
    }

    rc = add_i64_checked(cursorSlot, (int64_t)gap, &cursorSlot);
    if (rc != REFMAP_OK) return rc;

    int64_t nextCursor = 0;
    rc = add_i64_checked(cursorSlot, (int64_t)refsCount, &nextCursor);
    if (rc != REFMAP_OK) return rc;

    int64_t lastSlot = nextCursor - 1;
    if (cursorSlot < minSlot || lastSlot > maxSlot) {
      return REFMAP_ERR_OVERFLOW;
    }
    int32_t startOff = (int32_t)(cursorSlot * slotStride);
    int32_t lastOff = (int32_t)(lastSlot * slotStride);
    if (hasFrameBound) {
      rc = check_frame_bounds(startOff, slotWidth, frameSizeBytes);
      if (rc != REFMAP_OK) return rc;
      rc = check_frame_bounds(lastOff, slotWidth, frameSizeBytes);
      if (rc != REFMAP_OK) return rc;
    } else {
      uintptr_t tmpAddr;
      rc = offset_ptr_bytes_checked(frameBase, startOff, slotWidth, &tmpAddr);
      if (rc != REFMAP_OK) return rc;
      rc = offset_ptr_bytes_checked(frameBase, lastOff, slotWidth, &tmpAddr);
      if (rc != REFMAP_OK) return rc;
    }
    cursorSlot = nextCursor;
  }

  /* Optional derived section validation before any mutation/callback. */
  uint32_t derivedCount = 0U;
  uint32_t derivedStartPos = pos;
  if (hasDerived) {
    rc = read_uvarint(table, tableSize, &pos, &derivedCount);
    if (rc != REFMAP_OK) return rc;
    if (derivedCount == 0U) {
      return REFMAP_ERR_FORMAT;
    }
    if (derivedCount > REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_OVERFLOW;
    }
    /* O(1) DoS guard: each derived pair requires at least 2 bytes. */
    if (derivedCount > (tableSize - pos) / 2U) {
      return REFMAP_ERR_TRUNCATED;
    }
    derivedStartPos = pos;

    for (uint32_t i = 0; i < derivedCount; ++i) {
      uint32_t zzBase = 0U;
      uint32_t zzDelta = 0U;
      rc = read_uvarint(table, tableSize, &pos, &zzBase);
      if (rc != REFMAP_OK) return rc;
      rc = read_uvarint(table, tableSize, &pos, &zzDelta);
      if (rc != REFMAP_OK) return rc;

      int32_t baseOff = zigzag_decode_i32(zzBase);
      int32_t delta = zigzag_decode_i32(zzDelta);
      if (delta == 0 || !is_aligned_i32(baseOff, ptrWidth)) {
        return REFMAP_ERR_FORMAT;
      }
      int64_t derivedOff64 = (int64_t)baseOff + (int64_t)delta;
      if (derivedOff64 < INT32_MIN || derivedOff64 > INT32_MAX) {
        return REFMAP_ERR_OVERFLOW;
      }
      int32_t derivedOff = (int32_t)derivedOff64;
      if (!is_aligned_i32(derivedOff, ptrWidth)) {
        return REFMAP_ERR_FORMAT;
      }
      if (hasFrameBound) {
        rc = check_frame_bounds(baseOff, ptrWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
        rc = check_frame_bounds(derivedOff, ptrWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
      } else {
        uintptr_t tmpAddr;
        rc = offset_ptr_bytes_checked(frameBase, baseOff, ptrWidth, &tmpAddr);
        if (rc != REFMAP_OK) return rc;
        rc = offset_ptr_bytes_checked(frameBase, derivedOff, ptrWidth, &tmpAddr);
        if (rc != REFMAP_OK) return rc;
      }

      /* Reject overlap against any earlier derived slot. */
      uint32_t prevPos = derivedStartPos;
      for (uint32_t j = 0; j < i; ++j) {
        uint32_t pBase = 0U, pDelta = 0U;
        rc = read_uvarint(table, tableSize, &prevPos, &pBase);
        if (rc != REFMAP_OK) return rc;
        rc = read_uvarint(table, tableSize, &prevPos, &pDelta);
        if (rc != REFMAP_OK) return rc;
        int64_t prevDerived = (int64_t)zigzag_decode_i32(pBase) +
                              (int64_t)zigzag_decode_i32(pDelta);
        if (ranges_overlap(derivedOff64, (int64_t)ptrWidth,
                           prevDerived, (int64_t)ptrWidth)) {
          return REFMAP_ERR_FORMAT;
        }
      }

      rc = verify_derived_against_runs(table, tableSize, runsStartPos, runCount,
                                       slotStride, ptrWidth, baseOff,
                                       derivedOff64);
      if (rc != REFMAP_OK) return rc;
    }
  }

  /* 3-step zero-alloc in-place relativization (relocate mode only). */
  if (hasDerived && derivedVisitor != NULL) {
    uint32_t dpos = derivedStartPos;
    for (uint32_t i = 0; i < derivedCount; ++i) {
      uint32_t zzBase = 0U, zzDelta = 0U;
      (void)read_uvarint(table, tableSize, &dpos, &zzBase);
      (void)read_uvarint(table, tableSize, &dpos, &zzDelta);
      int32_t baseOff = zigzag_decode_i32(zzBase);
      int32_t derivedOff = baseOff + zigzag_decode_i32(zzDelta);
      uintptr_t baseAddr = 0U, derivedAddr = 0U;
      (void)offset_ptr_bytes_checked(frameBase, baseOff, ptrWidth, &baseAddr);
      (void)offset_ptr_bytes_checked(frameBase, derivedOff, ptrWidth, &derivedAddr);
      uintptr_t baseVal = 0U, derivedVal = 0U;
      memcpy(&baseVal, (const void *)baseAddr, sizeof(baseVal));
      memcpy(&derivedVal, (const void *)derivedAddr, sizeof(derivedVal));
      uintptr_t deltaHeap = derivedVal - baseVal;
      memcpy((void *)derivedAddr, &deltaHeap, sizeof(deltaHeap));
    }
  }

  /* Step 2: visit all direct slots (in read-only scan mode, frame memory is
   * untouched; every derived baseOffset is guaranteed to be visited here). */
  if (slotVisitor != NULL) {
    uint32_t rpos = runsStartPos;
    cursorSlot = 0;
    for (uint32_t i = 0; i < runCount; ++i) {
      uint32_t zzGap = 0U, refsCount = 0U;
      (void)read_uvarint(table, tableSize, &rpos, &zzGap);
      (void)read_uvarint(table, tableSize, &rpos, &refsCount);
      cursorSlot += (int64_t)zigzag_decode_i32(zzGap);
      for (uint32_t r = 0; r < refsCount; ++r) {
        int32_t byteOff = (int32_t)((cursorSlot + (int64_t)r) * slotStride);
        uintptr_t slotAddr = 0U;
        (void)offset_ptr_bytes_checked(frameBase, byteOff, slotWidth, &slotAddr);
        slotVisitor((void *)slotAddr, byteOff, isCompressed, ctx);
      }
      cursorSlot += (int64_t)refsCount;
    }
  }

  /* Step 3: reconstruct derived pointers from updated base slots and notify
   * derivedVisitor (relocate mode only). */
  if (hasDerived && derivedVisitor != NULL) {
    uint32_t dpos = derivedStartPos;
    for (uint32_t i = 0; i < derivedCount; ++i) {
      uint32_t zzBase = 0U, zzDelta = 0U;
      (void)read_uvarint(table, tableSize, &dpos, &zzBase);
      (void)read_uvarint(table, tableSize, &dpos, &zzDelta);
      int32_t baseOff = zigzag_decode_i32(zzBase);
      int32_t derivedOff = baseOff + zigzag_decode_i32(zzDelta);
      uintptr_t baseAddr = 0U, derivedAddr = 0U;
      (void)offset_ptr_bytes_checked(frameBase, baseOff, ptrWidth, &baseAddr);
      (void)offset_ptr_bytes_checked(frameBase, derivedOff, ptrWidth, &derivedAddr);
      uintptr_t newBase = 0U, deltaHeap = 0U;
      memcpy(&newBase, (const void *)baseAddr, sizeof(newBase));
      memcpy(&deltaHeap, (const void *)derivedAddr, sizeof(deltaHeap));
      uintptr_t newDerived = newBase + deltaHeap;
      memcpy((void *)derivedAddr, &newDerived, sizeof(newDerived));
      derivedVisitor((void *)derivedAddr, (void *)baseAddr,
                     derivedOff, baseOff, ctx);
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
