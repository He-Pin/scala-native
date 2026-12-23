/*
 * ReferenceMap.c - Compact, zero-allocation GC reference-map codec (v2).
 *
 * SPDX-License-Identifier: Apache-2.0
 */


#if defined(SCALANATIVE_HELIX_STACKFRAME) || defined(SCALANATIVE_PRECISE_STACK)

#include "ReferenceMap.h"

#include <limits.h>

#define REFMAP_DIRECT_CACHE_CAP (64U)
#define REFMAP_FAST_RUN_CAP (16U)
#define REFMAP_BATCH_CAP (32U)

/* Pure unsigned ZigZag encoding/decoding — zero signed-shift UB. */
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

static uint32_t popcount_u32(uint32_t x) {
  uint32_t c = 0U;
  while (x != 0U) {
    x &= (x - 1U);
    c++;
  }
  return c;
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

static int read_uvarint_canonical(const uint8_t *buf, uint32_t size,
                                  uint32_t *pos, uint32_t *outVal) {
  uint32_t result = 0U;
  uint32_t shift = 0U;
  for (uint32_t i = 0U; i < 5U; ++i) {
    if (*pos >= size) {
      return REFMAP_ERR_TRUNCATED;
    }
    uint8_t byte = buf[(*pos)++];
    /* Reject non-canonical overlong varints (trailing zero byte). */
    if (i > 0U && byte == 0U) {
      return REFMAP_ERR_FORMAT;
    }
    /* 5th byte holds at most the top 4 bits of uint32_t. */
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

static inline int read_uvarint_canonical_fast(const uint8_t *buf,
                                              uint32_t size,
                                              uint32_t *pos,
                                              uint32_t *outVal) {
  uint32_t p = *pos;
  if (p < size) {
    uint8_t b0 = buf[p];
    if ((b0 & 0x80U) == 0U) {
      *outVal = (uint32_t)b0;
      *pos = p + 1U;
      return REFMAP_OK;
    }
  }
  return read_uvarint_canonical(buf, size, pos, outVal);
}

/* Pure C11 SWAR check: true iff all 8 bytes at p are canonical 1-byte varints (0..127). */
static inline bool refmap_swar_8_single_byte(const uint8_t *p) {
  uint64_t word = 0ULL;
  memcpy(&word, p, sizeof(word));
  return (word & 0x8080808080808080ULL) == 0ULL;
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

static inline int check_frame_bounds(int32_t byteOff, uint32_t width,
                                     uint32_t frameSizeBytes) {
  if (byteOff < 0 || width > frameSizeBytes ||
      (uint32_t)byteOff > frameSizeBytes - width) {
    return REFMAP_ERR_BOUNDS;
  }
  return REFMAP_OK;
}

static int validate_reg_mask(uint32_t mask) {
  if (REFMAP_MAX_CSR_REGS < 32U) {
    uint32_t validBits = (uint32_t)((1U << REFMAP_MAX_CSR_REGS) - 1U);
    if ((mask & ~validBits) != 0U) {
      return REFMAP_ERR_LIMIT;
    }
  }
  return REFMAP_OK;
}

static int validate_reg_addrs(uint32_t mask, void *const *regSaveAddrs,
                              uint32_t regSaveCount) {
  uint32_t ptrAlign = (uint32_t)sizeof(void *);
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    if ((mask & (1U << r)) == 0U) {
      continue;
    }
    if (regSaveAddrs == NULL || r >= regSaveCount || regSaveAddrs[r] == NULL) {
      return REFMAP_ERR_UNRESOLVED_REG;
    }
    if ((((uintptr_t)regSaveAddrs[r]) & (uintptr_t)(ptrAlign - 1U)) != 0U) {
      return REFMAP_ERR_ALIGNMENT;
    }
  }
  return REFMAP_OK;
}

/* Linear O(1)-space D ∩ V == ∅ check between sorted direct runs and sorted
 * derived stack slots. */
static int check_disjoint_encode(const ReferenceMapDesc *desc) {
  if (desc->directRunCount == 0U || desc->derivedStackCount == 0U) {
    return REFMAP_OK;
  }
  uint32_t r = 0U;
  int64_t rStart = (int64_t)desc->directRuns[0].startSlot;
  int64_t rEnd = rStart + (int64_t)desc->directRuns[0].count;
  for (uint32_t d = 0U; d < desc->derivedStackCount; ++d) {
    int64_t dSlot = (int64_t)desc->derivedStack[d].derivedSlot;
    while (r < desc->directRunCount && rEnd <= dSlot) {
      r++;
      if (r < desc->directRunCount) {
        rStart = rEnd + (int64_t)desc->directRuns[r].gapMinus1 + 1;
        rEnd = rStart + (int64_t)desc->directRuns[r].count;
      }
    }
    if (r < desc->directRunCount && dSlot >= rStart && dSlot < rEnd) {
      return REFMAP_ERR_DISJOINT;
    }
  }
  return REFMAP_OK;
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
  bool isNarrow = (desc->flags & REFMAP_FLAG_NARROW_SLOTS) != 0U;
  bool flagReg = (desc->flags & REFMAP_FLAG_HAS_REG_ROOTS) != 0U;
  bool flagDerived = (desc->flags & REFMAP_FLAG_HAS_DERIVED) != 0U;

  if (isNarrow && (flagReg || flagDerived || desc->directRegMask != 0U ||
                   desc->derivedStackCount != 0U || desc->derivedRegMask != 0U)) {
    return REFMAP_ERR_FORMAT;
  }
  int rc = validate_reg_mask(desc->directRegMask);
  if (rc != REFMAP_OK) return rc;
  rc = validate_reg_mask(desc->derivedRegMask);
  if (rc != REFMAP_OK) return rc;

  bool hasRegs = desc->directRegMask != 0U;
  uint32_t directRegCount = popcount_u32(desc->directRegMask);
  uint32_t derivedRegCount = popcount_u32(desc->derivedRegMask);
  bool hasDerived = (desc->derivedStackCount > 0U || derivedRegCount > 0U);

  if (flagReg && !hasRegs) {
    return REFMAP_ERR_FORMAT;
  }
  if (flagDerived && !hasDerived) {
    return REFMAP_ERR_FORMAT;
  }
  if (desc->directRunCount == 0U && !hasRegs && !hasDerived) {
    *outBytesWritten = 0U;
    return REFMAP_OK;
  }
  if (desc->directRunCount == 0U && !hasRegs) {
    return REFMAP_ERR_FORMAT;
  }
  if (outBuf == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (desc->directRunCount > 0U && desc->directRuns == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (desc->derivedStackCount > 0U && desc->derivedStack == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (derivedRegCount > 0U && desc->derivedRegBaseIdx == NULL) {
    return REFMAP_ERR_ARG;
  }
  if ((desc->directRegMask & desc->derivedRegMask) != 0U) {
    return REFMAP_ERR_DISJOINT;
  }

  int64_t slotStride = isNarrow ? 4 : (int64_t)sizeof(void *);
  int64_t minSlot = INT32_MIN / slotStride;
  int64_t maxSlot = INT32_MAX / slotStride;

  int64_t cursor = 0;
  uint64_t totalDirectStack = 0U;
  for (uint32_t i = 0U; i < desc->directRunCount; ++i) {
    uint32_t cnt = desc->directRuns[i].count;
    if (cnt == 0U || cnt > REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_LIMIT;
    }
    totalDirectStack += (uint64_t)cnt;
    if (totalDirectStack > (uint64_t)REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_LIMIT;
    }
    if (i == 0U) {
      cursor = (int64_t)desc->directRuns[0].startSlot;
    } else {
      rc = add_i64_checked(cursor, (int64_t)desc->directRuns[i].gapMinus1 + 1,
                           &cursor);
      if (rc != REFMAP_OK) return rc;
    }
    int64_t nextCursor = 0;
    rc = add_i64_checked(cursor, (int64_t)cnt, &nextCursor);
    if (rc != REFMAP_OK) return rc;
    if (cursor < minSlot || (nextCursor - 1) > maxSlot) {
      return REFMAP_ERR_OVERFLOW;
    }
    cursor = nextCursor;
  }

  uint64_t totalDirect = totalDirectStack + (uint64_t)directRegCount;
  if (hasDerived) {
    uint64_t totalDerived =
        (uint64_t)desc->derivedStackCount + (uint64_t)derivedRegCount;
    if (totalDerived == 0U || totalDerived > (uint64_t)REFMAP_MAX_DERIVED) {
      return REFMAP_ERR_LIMIT;
    }
    int64_t prevDerivedSlot = 0;
    for (uint32_t i = 0U; i < desc->derivedStackCount; ++i) {
      int64_t dSlot = (int64_t)desc->derivedStack[i].derivedSlot;
      if (dSlot < minSlot || dSlot > maxSlot) {
        return REFMAP_ERR_OVERFLOW;
      }
      if (i > 0U && dSlot <= prevDerivedSlot) {
        return REFMAP_ERR_FORMAT;
      }
      if ((uint64_t)desc->derivedStack[i].baseDirectIdx >= totalDirect) {
        return REFMAP_ERR_BOUNDS;
      }
      prevDerivedSlot = dSlot;
    }
    for (uint32_t i = 0U; i < derivedRegCount; ++i) {
      if ((uint64_t)desc->derivedRegBaseIdx[i] >= totalDirect) {
        return REFMAP_ERR_BOUNDS;
      }
    }
    rc = check_disjoint_encode(desc);
    if (rc != REFMAP_OK) return rc;
  }

  uint8_t flags = (uint8_t)(isNarrow ? REFMAP_FLAG_NARROW_SLOTS : 0U);
  if (hasRegs) flags |= REFMAP_FLAG_HAS_REG_ROOTS;
  if (hasDerived) flags |= REFMAP_FLAG_HAS_DERIVED;

  uint32_t pos = 0U;
  if (pos >= outCap) {
    return REFMAP_ERR_OVERFLOW;
  }
  outBuf[pos++] = flags;

  rc = write_uvarint(outBuf, outCap, &pos, desc->directRunCount);
  if (rc != REFMAP_OK) return rc;
  for (uint32_t i = 0U; i < desc->directRunCount; ++i) {
    if (i == 0U) {
      rc = write_uvarint(outBuf, outCap, &pos,
                         zigzag_encode_i32(desc->directRuns[0].startSlot));
    } else {
      rc = write_uvarint(outBuf, outCap, &pos, desc->directRuns[i].gapMinus1);
    }
    if (rc != REFMAP_OK) return rc;
    rc = write_uvarint(outBuf, outCap, &pos, desc->directRuns[i].count - 1U);
    if (rc != REFMAP_OK) return rc;
  }

  if (hasRegs) {
    rc = write_uvarint(outBuf, outCap, &pos, desc->directRegMask);
    if (rc != REFMAP_OK) return rc;
  }

  if (hasDerived) {
    rc = write_uvarint(outBuf, outCap, &pos, desc->derivedStackCount);
    if (rc != REFMAP_OK) return rc;
    rc = write_uvarint(outBuf, outCap, &pos, desc->derivedRegMask);
    if (rc != REFMAP_OK) return rc;
    for (uint32_t i = 0U; i < desc->derivedStackCount; ++i) {
      if (i == 0U) {
        rc = write_uvarint(outBuf, outCap, &pos,
                           zigzag_encode_i32(desc->derivedStack[0].derivedSlot));
      } else {
        int64_t delta = (int64_t)desc->derivedStack[i].derivedSlot -
                        (int64_t)desc->derivedStack[i - 1U].derivedSlot;
        rc = write_uvarint(outBuf, outCap, &pos, (uint32_t)(delta - 1));
      }
      if (rc != REFMAP_OK) return rc;
      rc = write_uvarint(outBuf, outCap, &pos,
                         desc->derivedStack[i].baseDirectIdx);
      if (rc != REFMAP_OK) return rc;
    }
    for (uint32_t i = 0U; i < derivedRegCount; ++i) {
      rc = write_uvarint(outBuf, outCap, &pos, desc->derivedRegBaseIdx[i]);
      if (rc != REFMAP_OK) return rc;
    }
  }

  *outBytesWritten = pos;
  return REFMAP_OK;
}

static bool align_up_checked(uintptr_t v, size_t align, uintptr_t *out) {
  uintptr_t mask = (uintptr_t)(align - 1U);
  if (v > UINTPTR_MAX - mask) {
    return false;
  }
  *out = (v + mask) & ~mask;
  return true;
}

/* Zero-allocation Shellsort (Ciura-extended gap sequence). */
static void sort_i32_shell(int32_t *arr, uint32_t n) {
  static const uint32_t gaps[] = {1750U, 701U, 301U, 132U, 57U, 23U, 10U, 4U, 1U};
  for (uint32_t g = 0U; g < (uint32_t)(sizeof(gaps) / sizeof(gaps[0])); ++g) {
    uint32_t gap = gaps[g];
    if (gap >= n) continue;
    for (uint32_t i = gap; i < n; ++i) {
      int32_t tmp = arr[i];
      uint32_t j = i;
      while (j >= gap && arr[j - gap] > tmp) {
        arr[j] = arr[j - gap];
        j -= gap;
      }
      arr[j] = tmp;
    }
  }
}

static void sort_derived_stack_shell(ReferenceMapDerivedStack *arr, uint32_t n) {
  static const uint32_t gaps[] = {701U, 301U, 132U, 57U, 23U, 10U, 4U, 1U};
  for (uint32_t g = 0U; g < (uint32_t)(sizeof(gaps) / sizeof(gaps[0])); ++g) {
    uint32_t gap = gaps[g];
    if (gap >= n) continue;
    for (uint32_t i = gap; i < n; ++i) {
      ReferenceMapDerivedStack tmp = arr[i];
      uint32_t j = i;
      while (j >= gap && arr[j - gap].derivedSlot > tmp.derivedSlot) {
        arr[j] = arr[j - gap];
        j -= gap;
      }
      arr[j] = tmp;
    }
  }
}

static int find_slot_index(const int32_t *sortedSlots, uint32_t n,
                           int32_t target, uint32_t *outIdx) {
  uint32_t lo = 0U;
  uint32_t hi = n;
  while (lo < hi) {
    uint32_t mid = lo + (hi - lo) / 2U;
    if (sortedSlots[mid] == target) {
      *outIdx = mid;
      return REFMAP_OK;
    }
    if (sortedSlots[mid] < target) {
      lo = mid + 1U;
    } else {
      hi = mid;
    }
  }
  return REFMAP_ERR_BOUNDS;
}

static int reg_bit_index(uint32_t mask, uint32_t regIdx, uint32_t *outIdx) {
  if (regIdx >= REFMAP_MAX_CSR_REGS || (mask & (1U << regIdx)) == 0U) {
    return REFMAP_ERR_BOUNDS;
  }
  uint32_t idx = 0U;
  for (uint32_t r = 0U; r < regIdx; ++r) {
    if ((mask & (1U << r)) != 0U) {
      idx++;
    }
  }
  *outIdx = idx;
  return REFMAP_OK;
}

int ReferenceMap_NormalizeAndEncode(const ReferenceMapRawDesc *raw,
                                    uint8_t *scratchBuf,
                                    uint32_t scratchCap,
                                    uint8_t *outBuf,
                                    uint32_t outCap,
                                    uint32_t *outBytesWritten) {
  if (outBytesWritten != NULL) {
    *outBytesWritten = 0U;
  }
  if (raw == NULL || outBytesWritten == NULL) {
    return REFMAP_ERR_ARG;
  }
  if ((raw->flags & (uint8_t)(~REFMAP_FLAG_NARROW_SLOTS)) != 0U) {
    return REFMAP_ERR_FORMAT;
  }
  bool isNarrow = (raw->flags & REFMAP_FLAG_NARROW_SLOTS) != 0U;
  int32_t slotStride = isNarrow ? 4 : (int32_t)sizeof(void *);
  if (isNarrow && (raw->directRegMask != 0U || raw->derivedCount != 0U)) {
    return REFMAP_ERR_FORMAT;
  }
  if (raw->derivedCount > REFMAP_MAX_DERIVED) {
    return REFMAP_ERR_LIMIT;
  }
  if (raw->directStackCount > 0U && raw->directStackOffsetsBytes == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (raw->derivedCount > 0U && raw->derived == NULL) {
    return REFMAP_ERR_ARG;
  }

  uint32_t directRegMask = raw->directRegMask;
  int rc = validate_reg_mask(directRegMask);
  if (rc != REFMAP_OK) return rc;

  /* Fast zero-scratch path for reg-only or empty records. */
  if (raw->directStackCount == 0U && raw->derivedCount == 0U) {
    ReferenceMapDesc desc;
    desc.flags = (uint8_t)((isNarrow ? REFMAP_FLAG_NARROW_SLOTS : 0U) |
                           ((directRegMask != 0U) ? REFMAP_FLAG_HAS_REG_ROOTS : 0U));
    desc.directRunCount = 0U;
    desc.directRuns = NULL;
    desc.directRegMask = directRegMask;
    desc.derivedStackCount = 0U;
    desc.derivedStack = NULL;
    desc.derivedRegMask = 0U;
    desc.derivedRegBaseIdx = NULL;
    return ReferenceMap_Encode(&desc, outBuf, outCap, outBytesWritten);
  }

  uint64_t maxDirect64 =
      (uint64_t)raw->directStackCount + (uint64_t)raw->derivedCount;
  if (maxDirect64 > (uint64_t)UINT32_MAX) {
    return REFMAP_ERR_LIMIT;
  }
  uint32_t maxDirect = (uint32_t)maxDirect64;

  /* Validate derived register indices and auto-insert missing base regs /
   * self-root regs into directRegMask. */
  uint32_t derivedRegMask = 0U;
  for (uint32_t i = 0U; i < raw->derivedCount; ++i) {
    const ReferenceMapRawDerived *e = &raw->derived[i];
    if (e->baseIsReg && e->baseRegIdx >= REFMAP_MAX_CSR_REGS) {
      return REFMAP_ERR_LIMIT;
    }
    if (e->derivedIsReg && e->derivedRegIdx >= REFMAP_MAX_CSR_REGS) {
      return REFMAP_ERR_LIMIT;
    }
    if (e->derivedIsReg && e->baseIsReg && e->derivedRegIdx == e->baseRegIdx) {
      /* Self-root register pair folds into directRegMask. */
      directRegMask |= (1U << e->baseRegIdx);
      continue;
    }
    if (e->baseIsReg) {
      directRegMask |= (1U << e->baseRegIdx);
    }
    if (e->derivedIsReg) {
      derivedRegMask |= (1U << e->derivedRegIdx);
    }
  }
  if ((directRegMask & derivedRegMask) != 0U) {
    return REFMAP_ERR_DISJOINT;
  }

  if (scratchBuf == NULL ||
      scratchCap > UINTPTR_MAX - (uintptr_t)scratchBuf) {
    return REFMAP_ERR_ARG;
  }
  uintptr_t cur = (uintptr_t)scratchBuf;
  uintptr_t end = cur + (uintptr_t)scratchCap;

  if (!align_up_checked(cur, sizeof(int32_t), &cur) ||
      cur > end || (end - cur) < (size_t)maxDirect * sizeof(int32_t)) {
    return REFMAP_ERR_OVERFLOW;
  }
  int32_t *slots = (int32_t *)cur;
  cur += (size_t)maxDirect * sizeof(int32_t);

  if (!align_up_checked(cur, sizeof(int32_t), &cur) ||
      cur > end || (end - cur) < (size_t)maxDirect * sizeof(ReferenceMapRun)) {
    return REFMAP_ERR_OVERFLOW;
  }
  ReferenceMapRun *runs = (ReferenceMapRun *)cur;
  cur += (size_t)maxDirect * sizeof(ReferenceMapRun);

  if (!align_up_checked(cur, sizeof(int32_t), &cur) ||
      cur > end ||
      (end - cur) < (size_t)raw->derivedCount * sizeof(ReferenceMapDerivedStack)) {
    return REFMAP_ERR_OVERFLOW;
  }
  ReferenceMapDerivedStack *dStack = (ReferenceMapDerivedStack *)cur;
  cur += (size_t)raw->derivedCount * sizeof(ReferenceMapDerivedStack);

  uint32_t derivedRegCount = popcount_u32(derivedRegMask);
  if (!align_up_checked(cur, sizeof(uint32_t), &cur) ||
      cur > end || (end - cur) < (size_t)derivedRegCount * sizeof(uint32_t)) {
    return REFMAP_ERR_OVERFLOW;
  }
  uint32_t *dRegBaseIdx = (uint32_t *)cur;

  uint32_t nSlots = 0U;
  for (uint32_t i = 0U; i < raw->directStackCount; ++i) {
    int32_t off = raw->directStackOffsetsBytes[i];
    if ((off % slotStride) != 0) {
      return REFMAP_ERR_ALIGNMENT;
    }
    slots[nSlots++] = off / slotStride;
  }
  for (uint32_t i = 0U; i < raw->derivedCount; ++i) {
    const ReferenceMapRawDerived *e = &raw->derived[i];
    if (!e->baseIsReg) {
      if ((e->baseOffsetBytes % slotStride) != 0) {
        return REFMAP_ERR_ALIGNMENT;
      }
      slots[nSlots++] = e->baseOffsetBytes / slotStride;
    }
    /* Self-root stack pair (derived == base) is already pushed above. */
  }
  if (nSlots > maxDirect) {
    return REFMAP_ERR_LIMIT;
  }

  sort_i32_shell(slots, nSlots);
  uint32_t uniqueSlots = 0U;
  for (uint32_t i = 0U; i < nSlots; ++i) {
    if (uniqueSlots == 0U || slots[i] != slots[uniqueSlots - 1U]) {
      slots[uniqueSlots++] = slots[i];
    }
  }
  /* Check REFMAP_MAX_SLOTS AFTER deduplication. */
  if (uniqueSlots > REFMAP_MAX_SLOTS) {
    return REFMAP_ERR_LIMIT;
  }

  /* Build canonical runs from unique sorted slots. */
  uint32_t runCount = 0U;
  int64_t prevRunEnd = 0;
  uint32_t idx = 0U;
  while (idx < uniqueSlots) {
    int32_t start = slots[idx];
    uint32_t j = idx + 1U;
    while (j < uniqueSlots &&
           (int64_t)slots[j] == (int64_t)slots[j - 1U] + 1) {
      j++;
    }
    uint32_t cnt = j - idx;
    if (runCount == 0U) {
      runs[runCount].startSlot = start;
      runs[runCount].gapMinus1 = 0U;
    } else {
      int64_t gap = (int64_t)start - prevRunEnd;
      runs[runCount].startSlot = 0;
      runs[runCount].gapMinus1 = (uint32_t)(gap - 1);
    }
    runs[runCount].count = cnt;
    prevRunEnd = (int64_t)start + (int64_t)cnt;
    runCount++;
    idx = j;
  }

  /* Resolve derived stack & register entries, skipping self-roots & deduping
   * identical (derived, base) pairs. */
  uint32_t dStackCount = 0U;
  bool dRegFilled[REFMAP_MAX_CSR_REGS];
  uint32_t dRegSaved[REFMAP_MAX_CSR_REGS];
  memset(dRegFilled, 0, sizeof(dRegFilled));
  memset(dRegSaved, 0, sizeof(dRegSaved));

  for (uint32_t i = 0U; i < raw->derivedCount; ++i) {
    const ReferenceMapRawDerived *e = &raw->derived[i];
    if ((!e->derivedIsReg && !e->baseIsReg &&
         e->slotOffsetBytes == e->baseOffsetBytes) ||
        (e->derivedIsReg && e->baseIsReg &&
         e->derivedRegIdx == e->baseRegIdx)) {
      continue; /* Already folded into D as a self-root. */
    }

    uint32_t baseIdx = 0U;
    if (e->baseIsReg) {
      uint32_t regLocal = 0U;
      rc = reg_bit_index(directRegMask, e->baseRegIdx, &regLocal);
      if (rc != REFMAP_OK) return rc;
      baseIdx = uniqueSlots + regLocal;
    } else {
      int32_t bSlot = e->baseOffsetBytes / slotStride;
      rc = find_slot_index(slots, uniqueSlots, bSlot, &baseIdx);
      if (rc != REFMAP_OK) return rc;
    }

    if (e->derivedIsReg) {
      if (dRegFilled[e->derivedRegIdx]) {
        if (dRegSaved[e->derivedRegIdx] != baseIdx) {
          return REFMAP_ERR_DISJOINT;
        }
        continue; /* Duplicate identical pair. */
      }
      dRegFilled[e->derivedRegIdx] = true;
      dRegSaved[e->derivedRegIdx] = baseIdx;
    } else {
      if ((e->slotOffsetBytes % slotStride) != 0) {
        return REFMAP_ERR_ALIGNMENT;
      }
      dStack[dStackCount].derivedSlot = e->slotOffsetBytes / slotStride;
      dStack[dStackCount].baseDirectIdx = baseIdx;
      dStackCount++;
    }
  }

  /* Sort and deduplicate identical (derivedSlot, baseDirectIdx) pairs. */
  sort_derived_stack_shell(dStack, dStackCount);
  uint32_t uniqueDerivedStack = 0U;
  for (uint32_t i = 0U; i < dStackCount; ++i) {
    if (uniqueDerivedStack > 0U &&
        dStack[i].derivedSlot == dStack[uniqueDerivedStack - 1U].derivedSlot) {
      if (dStack[i].baseDirectIdx ==
          dStack[uniqueDerivedStack - 1U].baseDirectIdx) {
        continue; /* Identical duplicate pair. */
      }
      return REFMAP_ERR_DISJOINT;
    }
    dStack[uniqueDerivedStack++] = dStack[i];
  }

  uint32_t drOut = 0U;
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    if ((derivedRegMask & (1U << r)) != 0U) {
      dRegBaseIdx[drOut++] = dRegSaved[r];
    }
  }

  uint8_t flags = isNarrow ? REFMAP_FLAG_NARROW_SLOTS : 0U;
  if (directRegMask != 0U) flags |= REFMAP_FLAG_HAS_REG_ROOTS;
  if (uniqueDerivedStack > 0U || derivedRegCount > 0U) {
    flags |= REFMAP_FLAG_HAS_DERIVED;
  }

  ReferenceMapDesc desc;
  desc.flags = flags;
  desc.directRunCount = runCount;
  desc.directRuns = (runCount > 0U) ? runs : NULL;
  desc.directRegMask = directRegMask;
  desc.derivedStackCount = uniqueDerivedStack;
  desc.derivedStack = (uniqueDerivedStack > 0U) ? dStack : NULL;
  desc.derivedRegMask = derivedRegMask;
  desc.derivedRegBaseIdx = (derivedRegCount > 0U) ? dRegBaseIdx : NULL;

  return ReferenceMap_Encode(&desc, outBuf, outCap, outBytesWritten);
}

static int resolve_direct_addr_streaming(const uint8_t *table,
                                         uint32_t tableSize,
                                         uint32_t runsStartPos,
                                         uint32_t runCount,
                                         uint32_t directStackCount,
                                         uint32_t directRegMask,
                                         int64_t slotStride,
                                         uint32_t slotWidth,
                                         uintptr_t frameBase,
                                         void *const *regSaveAddrs,
                                         uint32_t targetIdx,
                                         uintptr_t *outAddr,
                                         int32_t *outLoc,
                                         bool *outIsReg) {
  if (targetIdx < directStackCount) {
    uint32_t rpos = runsStartPos;
    int64_t cursor = 0;
    uint32_t seen = 0U;
    for (uint32_t i = 0U; i < runCount; ++i) {
      uint32_t rawGap = 0U, cntMinus1 = 0U;
      (void)read_uvarint_canonical(table, tableSize, &rpos, &rawGap);
      (void)read_uvarint_canonical(table, tableSize, &rpos, &cntMinus1);
      cursor = (i == 0U) ? (int64_t)zigzag_decode_i32(rawGap)
                         : (cursor + (int64_t)rawGap + 1);
      uint32_t cnt = cntMinus1 + 1U;
      if (targetIdx < seen + cnt) {
        uint32_t inRun = targetIdx - seen;
        int32_t byteOff = (int32_t)((cursor + (int64_t)inRun) * slotStride);
        *outLoc = byteOff;
        *outIsReg = false;
        return offset_ptr_bytes_checked(frameBase, byteOff, slotWidth, outAddr);
      }
      seen += cnt;
      cursor += (int64_t)cnt;
    }
    return REFMAP_ERR_BOUNDS;
  }

  uint32_t regTarget = targetIdx - directStackCount;
  uint32_t seenReg = 0U;
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    if ((directRegMask & (1U << r)) == 0U) continue;
    if (seenReg == regTarget) {
      *outAddr = (uintptr_t)regSaveAddrs[r];
      *outLoc = (int32_t)r;
      *outIsReg = true;
      return REFMAP_OK;
    }
    seenReg++;
  }
  return REFMAP_ERR_BOUNDS;
}

static inline uintptr_t offset_ptr_unchecked(uintptr_t base,
                                             int32_t byteOff) {
  if (byteOff >= 0) {
    return base + (uintptr_t)(uint32_t)byteOff;
  }
  return base - (uintptr_t)(0U - (uint32_t)byteOff);
}

static int walk_internal_no_derived(const uint8_t *table,
                                    uint32_t tableSize,
                                    uint32_t runsStartPos,
                                    uint32_t runCount,
                                    bool isNarrow,
                                    bool hasRegs,
                                    int64_t slotStride,
                                    uint32_t slotWidth,
                                    uintptr_t frameBase,
                                    bool hasFrameBound,
                                    uint32_t frameSizeBytes,
                                    void *const *regSaveAddrs,
                                    uint32_t regSaveCount,
                                    ReferenceMapSlotBatchVisitor batchVisitor,
                                    ReferenceMapSlotVisitor slotVisitor,
                                    void *ctx) {
  int64_t minSlot = INT32_MIN / slotStride;
  int64_t maxSlot = INT32_MAX / slotStride;
  uint32_t pos = runsStartPos;
  int64_t cursor = 0;
  uint64_t directStackCount64 = 0U;

  bool useFastRuns = (runCount <= REFMAP_FAST_RUN_CAP);
  int32_t fastStartOff[REFMAP_FAST_RUN_CAP];
  uint32_t fastCount[REFMAP_FAST_RUN_CAP];

  uint32_t i = 0U;
  /* SWAR fast path: validate 4 runs (8 single-byte canonical varints) at once. */
  while (i + 4U <= runCount && (tableSize - pos) >= 8U &&
         refmap_swar_8_single_byte(table + pos)) {
    const uint8_t *p8 = table + pos;
    pos += 8U;
    for (uint32_t u = 0U; u < 4U; ++u) {
      uint32_t rawGap = (uint32_t)p8[u * 2U];
      uint32_t cntMinus1 = (uint32_t)p8[u * 2U + 1U];
      uint32_t cnt = cntMinus1 + 1U;
      directStackCount64 += (uint64_t)cnt;
      if (directStackCount64 > (uint64_t)REFMAP_MAX_SLOTS) {
        return REFMAP_ERR_LIMIT;
      }
      uint32_t runIdx = i + u;
      if (runIdx == 0U) {
        cursor = (int64_t)zigzag_decode_i32(rawGap);
      } else {
        int rc = add_i64_checked(cursor, (int64_t)rawGap + 1, &cursor);
        if (rc != REFMAP_OK) return rc;
      }
      int64_t nextCursor = 0;
      int rc = add_i64_checked(cursor, (int64_t)cnt, &nextCursor);
      if (rc != REFMAP_OK) return rc;
      int64_t lastSlot = nextCursor - 1;
      if (cursor < minSlot || lastSlot > maxSlot) {
        return REFMAP_ERR_OVERFLOW;
      }
      int32_t startOff = (int32_t)(cursor * slotStride);
      int32_t lastOff = (int32_t)(lastSlot * slotStride);
      if (hasFrameBound) {
        rc = check_frame_bounds(startOff, slotWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
        rc = check_frame_bounds(lastOff, slotWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
      } else {
        uintptr_t tmpAddr = 0U;
        rc = offset_ptr_bytes_checked(frameBase, startOff, slotWidth, &tmpAddr);
        if (rc != REFMAP_OK) return rc;
        rc = offset_ptr_bytes_checked(frameBase, lastOff, slotWidth, &tmpAddr);
        if (rc != REFMAP_OK) return rc;
      }
      if (useFastRuns) {
        fastStartOff[runIdx] = startOff;
        fastCount[runIdx] = cnt;
      }
      cursor = nextCursor;
    }
    i += 4U;
  }

  for (; i < runCount; ++i) {
    uint32_t rawGap = 0U;
    uint32_t cntMinus1 = 0U;
    int rc = REFMAP_OK;
    if ((tableSize - pos) >= 2U &&
        ((table[pos] | table[pos + 1U]) & 0x80U) == 0U) {
      rawGap = (uint32_t)table[pos];
      cntMinus1 = (uint32_t)table[pos + 1U];
      pos += 2U;
    } else {
      rc = read_uvarint_canonical_fast(table, tableSize, &pos, &rawGap);
      if (rc != REFMAP_OK) return rc;
      rc = read_uvarint_canonical_fast(table, tableSize, &pos, &cntMinus1);
      if (rc != REFMAP_OK) return rc;
      if (cntMinus1 >= REFMAP_MAX_SLOTS) {
        return REFMAP_ERR_LIMIT;
      }
    }
    uint32_t cnt = cntMinus1 + 1U;
    directStackCount64 += (uint64_t)cnt;
    if (directStackCount64 > (uint64_t)REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_LIMIT;
    }
    if (i == 0U) {
      cursor = (int64_t)zigzag_decode_i32(rawGap);
    } else {
      rc = add_i64_checked(cursor, (int64_t)rawGap + 1, &cursor);
      if (rc != REFMAP_OK) return rc;
    }
    int64_t nextCursor = 0;
    rc = add_i64_checked(cursor, (int64_t)cnt, &nextCursor);
    if (rc != REFMAP_OK) return rc;
    int64_t lastSlot = nextCursor - 1;
    if (cursor < minSlot || lastSlot > maxSlot) {
      return REFMAP_ERR_OVERFLOW;
    }
    int32_t startOff = (int32_t)(cursor * slotStride);
    int32_t lastOff = (int32_t)(lastSlot * slotStride);
    if (hasFrameBound) {
      rc = check_frame_bounds(startOff, slotWidth, frameSizeBytes);
      if (rc != REFMAP_OK) return rc;
      rc = check_frame_bounds(lastOff, slotWidth, frameSizeBytes);
      if (rc != REFMAP_OK) return rc;
    } else {
      uintptr_t tmpAddr = 0U;
      rc = offset_ptr_bytes_checked(frameBase, startOff, slotWidth, &tmpAddr);
      if (rc != REFMAP_OK) return rc;
      rc = offset_ptr_bytes_checked(frameBase, lastOff, slotWidth, &tmpAddr);
      if (rc != REFMAP_OK) return rc;
    }
    if (useFastRuns) {
      fastStartOff[i] = startOff;
      fastCount[i] = cnt;
    }
    cursor = nextCursor;
  }

  uint32_t directRegMask = 0U;
  if (hasRegs) {
    int rc = read_uvarint_canonical_fast(table, tableSize, &pos, &directRegMask);
    if (rc != REFMAP_OK) return rc;
    rc = validate_reg_mask(directRegMask);
    if (rc != REFMAP_OK) return rc;
    if (directRegMask == 0U) {
      return REFMAP_ERR_FORMAT;
    }
    rc = validate_reg_addrs(directRegMask, regSaveAddrs, regSaveCount);
    if (rc != REFMAP_OK) return rc;
  }

  if (batchVisitor != NULL) {
    void **batch[REFMAP_BATCH_CAP];
    size_t batchLen = 0U;
    if (useFastRuns) {
      for (uint32_t r = 0U; r < runCount; ++r) {
        uint32_t cnt = fastCount[r];
        uintptr_t addr = offset_ptr_unchecked(frameBase, fastStartOff[r]);
        if (cnt == 1U) {
          batch[batchLen++] = (void **)addr;
          if (batchLen == REFMAP_BATCH_CAP) {
            batchVisitor(batch, batchLen, isNarrow, ctx);
            batchLen = 0U;
          }
        } else {
          for (uint32_t k = 0U; k < cnt; ++k) {
            batch[batchLen++] = (void **)addr;
            if (batchLen == REFMAP_BATCH_CAP) {
              batchVisitor(batch, batchLen, isNarrow, ctx);
              batchLen = 0U;
            }
            if (k + 1U < cnt) {
              addr += (uintptr_t)slotWidth;
            }
          }
        }
      }
    } else {
      uint32_t rpos = runsStartPos;
      cursor = 0;
      for (uint32_t r = 0U; r < runCount; ++r) {
        uint32_t rawGap = 0U, cntMinus1 = 0U;
        (void)read_uvarint_canonical_fast(table, tableSize, &rpos, &rawGap);
        (void)read_uvarint_canonical_fast(table, tableSize, &rpos, &cntMinus1);
        cursor = (r == 0U) ? (int64_t)zigzag_decode_i32(rawGap)
                           : (cursor + (int64_t)rawGap + 1);
        uint32_t cnt = cntMinus1 + 1U;
        int32_t byteOff = (int32_t)(cursor * slotStride);
        uintptr_t addr = offset_ptr_unchecked(frameBase, byteOff);
        for (uint32_t k = 0U; k < cnt; ++k) {
          batch[batchLen++] = (void **)addr;
          if (batchLen == REFMAP_BATCH_CAP) {
            batchVisitor(batch, batchLen, isNarrow, ctx);
            batchLen = 0U;
          }
          if (k + 1U < cnt) {
            addr += (uintptr_t)slotWidth;
          }
        }
        cursor += (int64_t)cnt;
      }
    }
    if (hasRegs) {
      /* Format invariant: hasRegs implies !isNarrow. */
      for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
        if ((directRegMask & (1U << r)) == 0U) continue;
        batch[batchLen++] = (void **)regSaveAddrs[r];
        if (batchLen == REFMAP_BATCH_CAP) {
          batchVisitor(batch, batchLen, false, ctx);
          batchLen = 0U;
        }
      }
    }
    if (batchLen > 0U) {
      batchVisitor(batch, batchLen, isNarrow, ctx);
    }
  } else if (slotVisitor != NULL) {
    if (useFastRuns) {
      for (uint32_t r = 0U; r < runCount; ++r) {
        int32_t byteOff = fastStartOff[r];
        uint32_t cnt = fastCount[r];
        uintptr_t addr = offset_ptr_unchecked(frameBase, byteOff);
        if (cnt == 1U) {
          slotVisitor((void *)addr, byteOff, isNarrow, false, ctx);
        } else {
          for (uint32_t k = 0U; k < cnt; ++k) {
            slotVisitor((void *)addr, byteOff, isNarrow, false, ctx);
            if (k + 1U < cnt) {
              byteOff += (int32_t)slotWidth;
              addr += (uintptr_t)slotWidth;
            }
          }
        }
      }
    } else {
      uint32_t rpos = runsStartPos;
      cursor = 0;
      for (uint32_t r = 0U; r < runCount; ++r) {
        uint32_t rawGap = 0U, cntMinus1 = 0U;
        (void)read_uvarint_canonical_fast(table, tableSize, &rpos, &rawGap);
        (void)read_uvarint_canonical_fast(table, tableSize, &rpos, &cntMinus1);
        cursor = (r == 0U) ? (int64_t)zigzag_decode_i32(rawGap)
                           : (cursor + (int64_t)rawGap + 1);
        uint32_t cnt = cntMinus1 + 1U;
        int32_t byteOff = (int32_t)(cursor * slotStride);
        uintptr_t addr = offset_ptr_unchecked(frameBase, byteOff);
        for (uint32_t k = 0U; k < cnt; ++k) {
          slotVisitor((void *)addr, byteOff, isNarrow, false, ctx);
          if (k + 1U < cnt) {
            byteOff += (int32_t)slotWidth;
            addr += (uintptr_t)slotWidth;
          }
        }
        cursor += (int64_t)cnt;
      }
    }
    if (hasRegs) {
      for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
        if ((directRegMask & (1U << r)) == 0U) continue;
        slotVisitor(regSaveAddrs[r], (int32_t)r, false, true, ctx);
      }
    }
  }

  return REFMAP_OK;
}

static int walk_internal(const uint8_t *table,
                         uint32_t tableSize,
                         uint32_t offset,
                         uintptr_t frameBase,
                         bool hasFrameBound,
                         uint32_t frameSizeBytes,
                         void *const *regSaveAddrs,
                         uint32_t regSaveCount,
                         ReferenceMapWalkMode mode,
                         ReferenceMapSlotBatchVisitor batchVisitor,
                         ReferenceMapSlotVisitor slotVisitor,
                         ReferenceMapDerivedObserver derivedObserver,
                         void *ctx) {
  if (mode != REFMAP_WALK_SCAN_ONLY && mode != REFMAP_WALK_RELOCATE) {
    return REFMAP_ERR_ARG;
  }
  if (offset == REFMAP_EMPTY_OFFSET) {
    return REFMAP_OK;
  }
  if (offset == REFMAP_UNKNOWN_OFFSET) {
    return REFMAP_ERR_UNKNOWN_IP;
  }
  if (table == NULL) {
    return REFMAP_ERR_ARG;
  }
  if (tableSize > REFMAP_MAX_TABLE_SIZE) {
    return REFMAP_ERR_LIMIT;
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
  bool isNarrow = (flags & REFMAP_FLAG_NARROW_SLOTS) != 0U;
  bool hasRegs = (flags & REFMAP_FLAG_HAS_REG_ROOTS) != 0U;
  bool hasDerived = (flags & REFMAP_FLAG_HAS_DERIVED) != 0U;
  if (isNarrow && (hasRegs || hasDerived)) {
    return REFMAP_ERR_FORMAT;
  }

  int64_t slotStride = isNarrow ? 4 : (int64_t)sizeof(void *);
  uint32_t slotWidth = (uint32_t)slotStride;
  if ((frameBase & (uintptr_t)(slotWidth - 1U)) != 0U) {
    return REFMAP_ERR_ALIGNMENT;
  }
  int64_t minSlot = INT32_MIN / slotStride;
  int64_t maxSlot = INT32_MAX / slotStride;

  /* === Phase 0: zero-side-effect full validation === */
  uint32_t runCount = 0U;
  int rc = read_uvarint_canonical_fast(table, tableSize, &pos, &runCount);
  if (rc != REFMAP_OK) return rc;
  if (runCount == 0U && !hasRegs) {
    return REFMAP_ERR_FORMAT;
  }
  if (runCount > (tableSize - pos) / 2U) {
    return REFMAP_ERR_TRUNCATED;
  }

  if (!hasDerived) {
    return walk_internal_no_derived(
        table, tableSize, pos, runCount, isNarrow, hasRegs, slotStride,
        slotWidth, frameBase, hasFrameBound, frameSizeBytes, regSaveAddrs,
        regSaveCount, batchVisitor, slotVisitor, ctx);
  }

  uint32_t runsStartPos = pos;
  int64_t cursor = 0;
  uint64_t directStackCount64 = 0U;

  uintptr_t cachedAddrs[REFMAP_DIRECT_CACHE_CAP];
  int32_t cachedLocs[REFMAP_DIRECT_CACHE_CAP];
  bool cachedIsReg[REFMAP_DIRECT_CACHE_CAP];
  uint32_t cacheCount = 0U;

  for (uint32_t i = 0U; i < runCount; ++i) {
    uint32_t rawGap = 0U;
    uint32_t cntMinus1 = 0U;
    rc = read_uvarint_canonical(table, tableSize, &pos, &rawGap);
    if (rc != REFMAP_OK) return rc;
    rc = read_uvarint_canonical(table, tableSize, &pos, &cntMinus1);
    if (rc != REFMAP_OK) return rc;
    if (cntMinus1 >= REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_LIMIT;
    }
    uint32_t cnt = cntMinus1 + 1U;
    directStackCount64 += (uint64_t)cnt;
    if (directStackCount64 > (uint64_t)REFMAP_MAX_SLOTS) {
      return REFMAP_ERR_LIMIT;
    }
    if (i == 0U) {
      cursor = (int64_t)zigzag_decode_i32(rawGap);
    } else {
      rc = add_i64_checked(cursor, (int64_t)rawGap + 1, &cursor);
      if (rc != REFMAP_OK) return rc;
    }
    int64_t nextCursor = 0;
    rc = add_i64_checked(cursor, (int64_t)cnt, &nextCursor);
    if (rc != REFMAP_OK) return rc;
    int64_t lastSlot = nextCursor - 1;
    if (cursor < minSlot || lastSlot > maxSlot) {
      return REFMAP_ERR_OVERFLOW;
    }
    int32_t startOff = (int32_t)(cursor * slotStride);
    int32_t lastOff = (int32_t)(lastSlot * slotStride);
    if (hasFrameBound) {
      rc = check_frame_bounds(startOff, slotWidth, frameSizeBytes);
      if (rc != REFMAP_OK) return rc;
      rc = check_frame_bounds(lastOff, slotWidth, frameSizeBytes);
      if (rc != REFMAP_OK) return rc;
    } else {
      uintptr_t tmpAddr = 0U;
      rc = offset_ptr_bytes_checked(frameBase, startOff, slotWidth, &tmpAddr);
      if (rc != REFMAP_OK) return rc;
      rc = offset_ptr_bytes_checked(frameBase, lastOff, slotWidth, &tmpAddr);
      if (rc != REFMAP_OK) return rc;
    }

    if (hasDerived && cacheCount < REFMAP_DIRECT_CACHE_CAP) {
      for (uint32_t k = 0U; k < cnt && cacheCount < REFMAP_DIRECT_CACHE_CAP; ++k) {
        int32_t off = (int32_t)((cursor + (int64_t)k) * slotStride);
        uintptr_t addr = 0U;
        (void)offset_ptr_bytes_checked(frameBase, off, slotWidth, &addr);
        cachedAddrs[cacheCount] = addr;
        cachedLocs[cacheCount] = off;
        cachedIsReg[cacheCount] = false;
        cacheCount++;
      }
    }
    cursor = nextCursor;
  }
  uint32_t directStackCount = (uint32_t)directStackCount64;

  uint32_t directRegMask = 0U;
  if (hasRegs) {
    rc = read_uvarint_canonical(table, tableSize, &pos, &directRegMask);
    if (rc != REFMAP_OK) return rc;
    rc = validate_reg_mask(directRegMask);
    if (rc != REFMAP_OK) return rc;
    if (directRegMask == 0U) {
      return REFMAP_ERR_FORMAT;
    }
    rc = validate_reg_addrs(directRegMask, regSaveAddrs, regSaveCount);
    if (rc != REFMAP_OK) return rc;
    if (hasDerived && cacheCount < REFMAP_DIRECT_CACHE_CAP) {
      for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS && cacheCount < REFMAP_DIRECT_CACHE_CAP; ++r) {
        if ((directRegMask & (1U << r)) == 0U) continue;
        cachedAddrs[cacheCount] = (uintptr_t)regSaveAddrs[r];
        cachedLocs[cacheCount] = (int32_t)r;
        cachedIsReg[cacheCount] = true;
        cacheCount++;
      }
    }
  }
  uint32_t directRegCount = popcount_u32(directRegMask);
  uint32_t totalDirect = directStackCount + directRegCount;

  uint32_t derivedStackCount = 0U;
  uint32_t derivedRegMask = 0U;
  uint32_t derivedRegCount = 0U;
  uint32_t derivedStackPos = pos;
  uint32_t derivedRegsPos = pos;

  if (hasDerived) {
    rc = read_uvarint_canonical(table, tableSize, &pos, &derivedStackCount);
    if (rc != REFMAP_OK) return rc;
    if (derivedStackCount > REFMAP_MAX_DERIVED) {
      return REFMAP_ERR_LIMIT;
    }
    rc = read_uvarint_canonical(table, tableSize, &pos, &derivedRegMask);
    if (rc != REFMAP_OK) return rc;
    rc = validate_reg_mask(derivedRegMask);
    if (rc != REFMAP_OK) return rc;
    if ((directRegMask & derivedRegMask) != 0U) {
      return REFMAP_ERR_DISJOINT;
    }
    derivedRegCount = popcount_u32(derivedRegMask);
    uint64_t totalDerived =
        (uint64_t)derivedStackCount + (uint64_t)derivedRegCount;
    if (totalDerived == 0U || totalDerived > (uint64_t)REFMAP_MAX_DERIVED) {
      return REFMAP_ERR_LIMIT;
    }
    if (derivedRegCount > 0U) {
      rc = validate_reg_addrs(derivedRegMask, regSaveAddrs, regSaveCount);
      if (rc != REFMAP_OK) return rc;
    }
    if (derivedStackCount > (tableSize - pos) / 2U) {
      return REFMAP_ERR_TRUNCATED;
    }

    derivedStackPos = pos;
    int64_t dCursor = 0;

    uint32_t runIdx = 0U;
    uint32_t rScanPos = runsStartPos;
    int64_t rStart = 0;
    int64_t rEnd = 0;
    if (runCount > 0U) {
      uint32_t rg = 0U, rc1 = 0U;
      (void)read_uvarint_canonical(table, tableSize, &rScanPos, &rg);
      (void)read_uvarint_canonical(table, tableSize, &rScanPos, &rc1);
      rStart = (int64_t)zigzag_decode_i32(rg);
      rEnd = rStart + (int64_t)(rc1 + 1U);
    }

    for (uint32_t i = 0U; i < derivedStackCount; ++i) {
      uint32_t rawSlot = 0U, baseIdx = 0U;
      rc = read_uvarint_canonical(table, tableSize, &pos, &rawSlot);
      if (rc != REFMAP_OK) return rc;
      rc = read_uvarint_canonical(table, tableSize, &pos, &baseIdx);
      if (rc != REFMAP_OK) return rc;
      if (i == 0U) {
        dCursor = (int64_t)zigzag_decode_i32(rawSlot);
      } else {
        rc = add_i64_checked(dCursor, (int64_t)rawSlot + 1, &dCursor);
        if (rc != REFMAP_OK) return rc;
      }
      if (dCursor < minSlot || dCursor > maxSlot) {
        return REFMAP_ERR_OVERFLOW;
      }
      if (baseIdx >= totalDirect) {
        return REFMAP_ERR_BOUNDS;
      }
      int32_t dOff = (int32_t)(dCursor * slotStride);
      if (hasFrameBound) {
        rc = check_frame_bounds(dOff, slotWidth, frameSizeBytes);
        if (rc != REFMAP_OK) return rc;
      } else {
        uintptr_t tmpAddr = 0U;
        rc = offset_ptr_bytes_checked(frameBase, dOff, slotWidth, &tmpAddr);
        if (rc != REFMAP_OK) return rc;
      }

      while (runIdx < runCount && rEnd <= dCursor) {
        runIdx++;
        if (runIdx < runCount) {
          uint32_t rg = 0U, rc1 = 0U;
          (void)read_uvarint_canonical(table, tableSize, &rScanPos, &rg);
          (void)read_uvarint_canonical(table, tableSize, &rScanPos, &rc1);
          rStart = rEnd + (int64_t)rg + 1;
          rEnd = rStart + (int64_t)(rc1 + 1U);
        }
      }
      if (runIdx < runCount && dCursor >= rStart && dCursor < rEnd) {
        return REFMAP_ERR_DISJOINT;
      }
    }

    derivedRegsPos = pos;
    for (uint32_t i = 0U; i < derivedRegCount; ++i) {
      uint32_t baseIdx = 0U;
      rc = read_uvarint_canonical(table, tableSize, &pos, &baseIdx);
      if (rc != REFMAP_OK) return rc;
      if (baseIdx >= totalDirect) {
        return REFMAP_ERR_BOUNDS;
      }
    }
  }

  /* === Phase 1: RELOCATE relativization (*derived = oldDerived - oldBase) === */
  bool doRelocDerived = (mode == REFMAP_WALK_RELOCATE) && hasDerived;
  if (doRelocDerived) {
    uint32_t dpos = derivedStackPos;
    int64_t dCursor = 0;
    for (uint32_t i = 0U; i < derivedStackCount; ++i) {
      uint32_t rawSlot = 0U, baseIdx = 0U;
      (void)read_uvarint_canonical(table, tableSize, &dpos, &rawSlot);
      (void)read_uvarint_canonical(table, tableSize, &dpos, &baseIdx);
      dCursor = (i == 0U) ? (int64_t)zigzag_decode_i32(rawSlot)
                          : (dCursor + (int64_t)rawSlot + 1);
      int32_t dOff = (int32_t)(dCursor * slotStride);
      uintptr_t dAddr = 0U, bAddr = 0U;
      int32_t bLoc = 0;
      bool bIsReg = false;
      (void)offset_ptr_bytes_checked(frameBase, dOff, slotWidth, &dAddr);
      if (baseIdx < cacheCount) {
        bAddr = cachedAddrs[baseIdx];
      } else {
        (void)resolve_direct_addr_streaming(
            table, tableSize, runsStartPos, runCount, directStackCount,
            directRegMask, slotStride, slotWidth, frameBase, regSaveAddrs,
            baseIdx, &bAddr, &bLoc, &bIsReg);
      }
      uintptr_t oldBase = SFS_LoadPtrSlot((const void *)bAddr);
      uintptr_t oldDerived = SFS_LoadPtrSlot((const void *)dAddr);
      SFS_StorePtrSlot((void *)dAddr, oldDerived - oldBase);
    }

    uint32_t drpos = derivedRegsPos;
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((derivedRegMask & (1U << r)) == 0U) continue;
      uint32_t baseIdx = 0U;
      (void)read_uvarint_canonical(table, tableSize, &drpos, &baseIdx);
      uintptr_t dAddr = (uintptr_t)regSaveAddrs[r];
      uintptr_t bAddr = 0U;
      int32_t bLoc = 0;
      bool bIsReg = false;
      if (baseIdx < cacheCount) {
        bAddr = cachedAddrs[baseIdx];
      } else {
        (void)resolve_direct_addr_streaming(
            table, tableSize, runsStartPos, runCount, directStackCount,
            directRegMask, slotStride, slotWidth, frameBase, regSaveAddrs,
            baseIdx, &bAddr, &bLoc, &bIsReg);
      }
      uintptr_t oldBase = SFS_LoadPtrSlot((const void *)bAddr);
      uintptr_t oldDerived = SFS_LoadPtrSlot((const void *)dAddr);
      SFS_StorePtrSlot((void *)dAddr, oldDerived - oldBase);
    }
  }

  /* === Phase 2: visit all direct roots D (stack + CSR regs) === */
  if (batchVisitor != NULL) {
    void **batch[REFMAP_BATCH_CAP];
    size_t batchLen = 0U;
    uint32_t rpos = runsStartPos;
    cursor = 0;
    for (uint32_t i = 0U; i < runCount; ++i) {
      uint32_t rawGap = 0U, cntMinus1 = 0U;
      (void)read_uvarint_canonical_fast(table, tableSize, &rpos, &rawGap);
      (void)read_uvarint_canonical_fast(table, tableSize, &rpos, &cntMinus1);
      cursor = (i == 0U) ? (int64_t)zigzag_decode_i32(rawGap)
                         : (cursor + (int64_t)rawGap + 1);
      uint32_t cnt = cntMinus1 + 1U;
      int32_t byteOff = (int32_t)(cursor * slotStride);
      uintptr_t addr = offset_ptr_unchecked(frameBase, byteOff);
      for (uint32_t k = 0U; k < cnt; ++k) {
        batch[batchLen++] = (void **)addr;
        if (batchLen == REFMAP_BATCH_CAP) {
          batchVisitor(batch, batchLen, isNarrow, ctx);
          batchLen = 0U;
        }
        if (k + 1U < cnt) {
          addr += (uintptr_t)slotWidth;
        }
      }
      cursor += (int64_t)cnt;
    }
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((directRegMask & (1U << r)) == 0U) continue;
      batch[batchLen++] = (void **)regSaveAddrs[r];
      if (batchLen == REFMAP_BATCH_CAP) {
        batchVisitor(batch, batchLen, false, ctx);
        batchLen = 0U;
      }
    }
    if (batchLen > 0U) {
      batchVisitor(batch, batchLen, isNarrow, ctx);
    }
  } else if (slotVisitor != NULL) {
    uint32_t rpos = runsStartPos;
    cursor = 0;
    for (uint32_t i = 0U; i < runCount; ++i) {
      uint32_t rawGap = 0U, cntMinus1 = 0U;
      (void)read_uvarint_canonical(table, tableSize, &rpos, &rawGap);
      (void)read_uvarint_canonical(table, tableSize, &rpos, &cntMinus1);
      cursor = (i == 0U) ? (int64_t)zigzag_decode_i32(rawGap)
                         : (cursor + (int64_t)rawGap + 1);
      uint32_t cnt = cntMinus1 + 1U;
      for (uint32_t k = 0U; k < cnt; ++k) {
        int32_t byteOff = (int32_t)((cursor + (int64_t)k) * slotStride);
        uintptr_t addr = 0U;
        (void)offset_ptr_bytes_checked(frameBase, byteOff, slotWidth, &addr);
        slotVisitor((void *)addr, byteOff, isNarrow, false, ctx);
      }
      cursor += (int64_t)cnt;
    }
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((directRegMask & (1U << r)) == 0U) continue;
      slotVisitor(regSaveAddrs[r], (int32_t)r, false, true, ctx);
    }
  }

  /* === Phase 3: restore derived pointers & invoke optional observer === */
  if (hasDerived && (doRelocDerived || derivedObserver != NULL)) {
    uint32_t dpos = derivedStackPos;
    int64_t dCursor = 0;
    for (uint32_t i = 0U; i < derivedStackCount; ++i) {
      uint32_t rawSlot = 0U, baseIdx = 0U;
      (void)read_uvarint_canonical(table, tableSize, &dpos, &rawSlot);
      (void)read_uvarint_canonical(table, tableSize, &dpos, &baseIdx);
      dCursor = (i == 0U) ? (int64_t)zigzag_decode_i32(rawSlot)
                          : (dCursor + (int64_t)rawSlot + 1);
      int32_t dOff = (int32_t)(dCursor * slotStride);
      uintptr_t dAddr = 0U, bAddr = 0U;
      int32_t bLoc = 0;
      bool bIsReg = false;
      (void)offset_ptr_bytes_checked(frameBase, dOff, slotWidth, &dAddr);
      if (baseIdx < cacheCount) {
        bAddr = cachedAddrs[baseIdx];
        bLoc = cachedLocs[baseIdx];
        bIsReg = cachedIsReg[baseIdx];
      } else {
        (void)resolve_direct_addr_streaming(
            table, tableSize, runsStartPos, runCount, directStackCount,
            directRegMask, slotStride, slotWidth, frameBase, regSaveAddrs,
            baseIdx, &bAddr, &bLoc, &bIsReg);
      }
      if (doRelocDerived) {
        uintptr_t newBase = SFS_LoadPtrSlot((const void *)bAddr);
        uintptr_t deltaHeap = SFS_LoadPtrSlot((const void *)dAddr);
        SFS_StorePtrSlot((void *)dAddr, newBase + deltaHeap);
      }
      if (derivedObserver != NULL) {
        derivedObserver((void *)dAddr, (void *)bAddr, dOff, false, bLoc, bIsReg,
                        ctx);
      }
    }

    uint32_t drpos = derivedRegsPos;
    for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
      if ((derivedRegMask & (1U << r)) == 0U) continue;
      uint32_t baseIdx = 0U;
      (void)read_uvarint_canonical(table, tableSize, &drpos, &baseIdx);
      uintptr_t dAddr = (uintptr_t)regSaveAddrs[r];
      uintptr_t bAddr = 0U;
      int32_t bLoc = 0;
      bool bIsReg = false;
      if (baseIdx < cacheCount) {
        bAddr = cachedAddrs[baseIdx];
        bLoc = cachedLocs[baseIdx];
        bIsReg = cachedIsReg[baseIdx];
      } else {
        (void)resolve_direct_addr_streaming(
            table, tableSize, runsStartPos, runCount, directStackCount,
            directRegMask, slotStride, slotWidth, frameBase, regSaveAddrs,
            baseIdx, &bAddr, &bLoc, &bIsReg);
      }
      if (doRelocDerived) {
        uintptr_t newBase = SFS_LoadPtrSlot((const void *)bAddr);
        uintptr_t deltaHeap = SFS_LoadPtrSlot((const void *)dAddr);
        SFS_StorePtrSlot((void *)dAddr, newBase + deltaHeap);
      }
      if (derivedObserver != NULL) {
        derivedObserver((void *)dAddr, (void *)bAddr, (int32_t)r, true, bLoc,
                        bIsReg, ctx);
      }
    }
  }

  return REFMAP_OK;
}

int ReferenceMap_Walk(const uint8_t *table,
                      uint32_t tableSize,
                      uint32_t offset,
                      uintptr_t frameBase,
                      void *const *regSaveAddrs,
                      uint32_t regSaveCount,
                      ReferenceMapWalkMode mode,
                      ReferenceMapSlotVisitor slotVisitor,
                      ReferenceMapDerivedObserver derivedObserver,
                      void *ctx) {
  return walk_internal(table, tableSize, offset, frameBase, false, 0U,
                       regSaveAddrs, regSaveCount, mode, NULL, slotVisitor,
                       derivedObserver, ctx);
}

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
                             void *ctx) {
  return walk_internal(table, tableSize, offset, frameBase, true,
                       frameSizeBytes, regSaveAddrs, regSaveCount, mode, NULL,
                       slotVisitor, derivedObserver, ctx);
}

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
                                  void *ctx) {
  return walk_internal(table, tableSize, offset, frameBase, true,
                       frameSizeBytes, regSaveAddrs, regSaveCount, mode,
                       batchVisitor, slotVisitor, derivedObserver, ctx);
}

#else
typedef int stackslice_unused_tu_t;
#endif
