/*
 * StackMapAdapter.c - Clean-room LLVM .llvm_stackmaps v3 -> ReferenceMap v2
 * & SafepointFrameInfo adapter.
 *
 * SPDX-License-Identifier: Apache-2.0
 */


#if defined(SCALANATIVE_HELIX_STACKFRAME_V2) || defined(SCALANATIVE_PRECISE_STACK)

#include "StackMapAdapter.h"

#include <stdlib.h>

#define SMV2_HASH_EMPTY ((uint32_t)0xFFFFFFFFU)

/* Target architecture SP/FP DWARF register numbers for INDIRECT stack slots. */
#if defined(__x86_64__) || defined(_M_X64)
#define SMV2_ARCH_SP_DWARF_REG ((uint16_t)7U)  /* RSP */
#define SMV2_ARCH_FP_DWARF_REG ((uint16_t)6U)  /* RBP */
#elif defined(__aarch64__) || defined(_M_ARM64)
#define SMV2_ARCH_SP_DWARF_REG ((uint16_t)31U) /* SP */
#define SMV2_ARCH_FP_DWARF_REG ((uint16_t)29U) /* X29 */
#else
#define SMV2_ARCH_SP_DWARF_REG ((uint16_t)0xFFFFU)
#define SMV2_ARCH_FP_DWARF_REG ((uint16_t)0xFFFFU)
#endif

/* ---------- Architecture helpers ---------- */

uint32_t StackMap_DwarfRegToCsrIdx(uint16_t dwarfReg) {
#if defined(__x86_64__) || defined(_M_X64)
  /* SysV AMD64 callee-saved GPRs in DWARF numbering. */
  switch (dwarfReg) {
    case 3U:  return 0U; /* rbx */
    case 6U:  return 1U; /* rbp */
    case 12U: return 2U; /* r12 */
    case 13U: return 3U; /* r13 */
    case 14U: return 4U; /* r14 */
    case 15U: return 5U; /* r15 */
    default:  return UINT32_MAX;
  }
#elif defined(__aarch64__) || defined(_M_ARM64)
  /* AAPCS64 callee-saved GPRs x19..x28 and frame pointer x29. */
  if (dwarfReg >= 19U && dwarfReg <= 29U) {
    return (uint32_t)(dwarfReg - 19U);
  }
  return UINT32_MAX;
#else
  (void)dwarfReg;
  return UINT32_MAX;
#endif
}

uint32_t StackMap_ArchCallerSpDelta(uint32_t frameSizeBytes) {
#if defined(__x86_64__) || defined(_M_X64)
  /* x86_64 pushes the 8-byte return address below caller SP. */
  if (frameSizeBytes > UINT32_MAX - (uint32_t)sizeof(void *)) {
    return frameSizeBytes;
  }
  return frameSizeBytes + (uint32_t)sizeof(void *);
#else
  return frameSizeBytes;
#endif
}

int32_t StackMap_ArchReturnAddrOffset(uint32_t frameSizeBytes) {
#if defined(__x86_64__) || defined(_M_X64)
  if (frameSizeBytes > (uint32_t)INT32_MAX) {
    return 0;
  }
  return (int32_t)frameSizeBytes;
#elif defined(__aarch64__) || defined(_M_ARM64)
  /* Heuristic: exact when x30 is saved at frameSizeBytes - 8; override via
   * csrHook / CFI metadata for `stp x29, x30, [sp, #-frameSize]!` frames. */
  if (frameSizeBytes < (uint32_t)sizeof(void *) ||
      frameSizeBytes - (uint32_t)sizeof(void *) > (uint32_t)INT32_MAX) {
    return 0;
  }
  return (int32_t)(frameSizeBytes - (uint32_t)sizeof(void *));
#else
  (void)frameSizeBytes;
  return 0;
#endif
}

/* ---------- Little-endian bounds-checked readers ---------- */

static bool read_u8(const uint8_t *base, size_t size, size_t *off,
                    uint8_t *out) {
  if (*off >= size) {
    return false;
  }
  *out = base[*off];
  *off += 1U;
  return true;
}

static bool read_u16(const uint8_t *base, size_t size, size_t *off,
                     uint16_t *out) {
  if (size - *off < 2U) {
    return false;
  }
  memcpy(out, base + *off, 2U);
  *off += 2U;
  return true;
}

static bool read_u32(const uint8_t *base, size_t size, size_t *off,
                     uint32_t *out) {
  if (size - *off < 4U) {
    return false;
  }
  memcpy(out, base + *off, 4U);
  *off += 4U;
  return true;
}

static bool read_u64(const uint8_t *base, size_t size, size_t *off,
                     uint64_t *out) {
  if (size - *off < 8U) {
    return false;
  }
  memcpy(out, base + *off, 8U);
  *off += 8U;
  return true;
}

static bool align8_checked(size_t size, size_t *off) {
  size_t rem = (*off) & (size_t)7U;
  if (rem == 0U) {
    return true;
  }
  size_t pad = 8U - rem;
  if (size - *off < pad) {
    return false;
  }
  *off += pad;
  return true;
}

/* ---------- Hashing ---------- */

static uint32_t hash_pc(uintptr_t addr) {
  uint64_t h = (uint64_t)addr;
  h ^= h >> 17U;
  h *= UINT64_C(0xbf58476d1ce4e5b9);
  h ^= h >> 31U;
  return (uint32_t)(h ^ (h >> 16U));
}

static uint64_t hash_bytes_fnv1a(const uint8_t *data, uint32_t len) {
  uint64_t h = UINT64_C(14695981039346656037);
  uint32_t i;
  for (i = 0U; i < len; i++) {
    h ^= (uint64_t)data[i];
    h *= UINT64_C(1099511628211);
  }
  return h;
}

/* ---------- Deduplicated ReferenceMap v2 pool builder ---------- */

typedef struct PoolEntryMeta {
  uint64_t hash;
  uint32_t offset;
  uint32_t len;
} PoolEntryMeta;

typedef struct PoolBuilder {
  uint8_t *bytes;
  uint32_t size;
  uint32_t cap;
  PoolEntryMeta *entries;
  uint32_t entryCount;
  uint32_t entryCap;
  uint32_t *hashSlots;
  uint32_t hashCap;
} PoolBuilder;

static void pool_builder_free_temp(PoolBuilder *pb) {
  free(pb->entries);
  free(pb->hashSlots);
  pb->entries = NULL;
  pb->hashSlots = NULL;
  pb->entryCount = 0U;
  pb->entryCap = 0U;
  pb->hashCap = 0U;
}

static void pool_builder_destroy(PoolBuilder *pb) {
  free(pb->bytes);
  pb->bytes = NULL;
  pb->size = 0U;
  pb->cap = 0U;
  pool_builder_free_temp(pb);
}

static int pool_builder_rehash(PoolBuilder *pb, uint32_t newCap) {
  uint32_t *slots = (uint32_t *)malloc((size_t)newCap * sizeof(uint32_t));
  uint32_t mask = newCap - 1U;
  uint32_t i;
  if (slots == NULL) {
    return SMV2_ERR_OOM;
  }
  memset(slots, 0xFF, (size_t)newCap * sizeof(uint32_t));
  for (i = 0U; i < pb->entryCount; i++) {
    uint32_t slot = (uint32_t)pb->entries[i].hash & mask;
    while (slots[slot] != SMV2_HASH_EMPTY) {
      slot = (slot + 1U) & mask;
    }
    slots[slot] = i;
  }
  free(pb->hashSlots);
  pb->hashSlots = slots;
  pb->hashCap = newCap;
  return SMV2_OK;
}

static int pool_builder_intern(PoolBuilder *pb,
                               const uint8_t *encoded,
                               uint32_t len,
                               uint32_t *outOffset) {
  uint64_t h = hash_bytes_fnv1a(encoded, len);
  if (pb->hashCap > 0U) {
    uint32_t mask = pb->hashCap - 1U;
    uint32_t slot = (uint32_t)h & mask;
    while (pb->hashSlots[slot] != SMV2_HASH_EMPTY) {
      uint32_t ei = pb->hashSlots[slot];
      const PoolEntryMeta *m = &pb->entries[ei];
      if (m->hash == h && m->len == len &&
          memcmp(pb->bytes + m->offset, encoded, (size_t)len) == 0) {
        *outOffset = m->offset;
        return SMV2_OK;
      }
      slot = (slot + 1U) & mask;
    }
  }

  /* Append new unique entry. */
  if (len > REFMAP_MAX_TABLE_SIZE - pb->size) {
    return SMV2_ERR_LIMIT;
  }
  if (pb->size + len > pb->cap) {
    uint32_t newCap = (pb->cap == 0U) ? 256U : pb->cap;
    while (newCap < pb->size + len) {
      if (newCap > REFMAP_MAX_TABLE_SIZE / 2U) {
        newCap = REFMAP_MAX_TABLE_SIZE;
        break;
      }
      newCap *= 2U;
    }
    uint8_t *grown = (uint8_t *)realloc(pb->bytes, (size_t)newCap);
    if (grown == NULL) {
      return SMV2_ERR_OOM;
    }
    pb->bytes = grown;
    pb->cap = newCap;
  }
  if (pb->entryCount == pb->entryCap) {
    uint32_t newCap = (pb->entryCap == 0U) ? 64U : pb->entryCap * 2U;
    PoolEntryMeta *grown = (PoolEntryMeta *)realloc(
        pb->entries, (size_t)newCap * sizeof(PoolEntryMeta));
    if (grown == NULL) {
      return SMV2_ERR_OOM;
    }
    pb->entries = grown;
    pb->entryCap = newCap;
  }
  if (pb->hashCap == 0U || (pb->entryCount + 1U) * 2U > pb->hashCap) {
    uint32_t newHashCap = (pb->hashCap == 0U) ? 128U : pb->hashCap * 2U;
    int rc = pool_builder_rehash(pb, newHashCap);
    if (rc != SMV2_OK) {
      return rc;
    }
  }

  uint32_t offset = pb->size;
  memcpy(pb->bytes + offset, encoded, (size_t)len);
  pb->size += len;

  uint32_t ei = pb->entryCount++;
  pb->entries[ei].hash = h;
  pb->entries[ei].offset = offset;
  pb->entries[ei].len = len;

  {
    uint32_t mask = pb->hashCap - 1U;
    uint32_t slot = (uint32_t)h & mask;
    while (pb->hashSlots[slot] != SMV2_HASH_EMPTY) {
      slot = (slot + 1U) & mask;
    }
    pb->hashSlots[slot] = ei;
  }
  *outOffset = offset;
  return SMV2_OK;
}

/* ---------- Sorting & PC hash index ---------- */

typedef struct RecordTemp {
  uintptr_t pc;
  SafepointFrameInfo frame;
} RecordTemp;

static int cmp_record_temp_by_pc(const void *a, const void *b) {
  const RecordTemp *ra = (const RecordTemp *)a;
  const RecordTemp *rb = (const RecordTemp *)b;
  if (ra->pc < rb->pc) {
    return -1;
  }
  if (ra->pc > rb->pc) {
    return 1;
  }
  return 0;
}

static uint32_t *build_pc_hash_table(const uintptr_t *pcs,
                                     uint32_t count,
                                     uint32_t *outMask) {
  *outMask = 0U;
  if (count == 0U || count >= (uint32_t)(UINT32_MAX / 2U)) {
    return NULL;
  }
  size_t minCap = (size_t)count * 2U;
  size_t cap = 64U;
  while (cap < minCap) {
    if (cap > (size_t)UINT32_MAX / 2U) {
      return NULL;
    }
    cap <<= 1U;
  }
  uint32_t *slots = (uint32_t *)malloc(cap * sizeof(uint32_t));
  if (slots == NULL) {
    return NULL;
  }
  memset(slots, 0xFF, cap * sizeof(uint32_t));
  uint32_t mask = (uint32_t)(cap - 1U);
  uint32_t i;
  for (i = 0U; i < count; i++) {
    uint32_t slot = hash_pc(pcs[i]) & mask;
    while (slots[slot] != SMV2_HASH_EMPTY) {
      slot = (slot + 1U) & mask;
    }
    slots[slot] = i;
  }
  *outMask = mask;
  return slots;
}

/* ---------- Per-record LLVM Location decoder ---------- */

typedef struct RawFuncInfo {
  uint64_t address;
  uint64_t stackSize;
  uint64_t recordCount;
} RawFuncInfo;

typedef struct EncodedWorkBufs {
  int32_t *directStack;
  uint32_t directStackCap;
  ReferenceMapRawDerived *derived;
  uint32_t derivedCap;
  uint8_t *scratch;
  uint32_t scratchCap;
  uint8_t *encoded;
  uint32_t encodedCap;
} EncodedWorkBufs;

static void work_bufs_destroy(EncodedWorkBufs *wb) {
  free(wb->directStack);
  free(wb->derived);
  free(wb->scratch);
  free(wb->encoded);
  memset(wb, 0, sizeof(*wb));
}

static int work_bufs_ensure_direct(EncodedWorkBufs *wb, uint32_t need) {
  if (need <= wb->directStackCap) {
    return SMV2_OK;
  }
  uint32_t cap = (wb->directStackCap == 0U) ? 64U : wb->directStackCap;
  while (cap < need) {
    if (cap > REFMAP_MAX_SLOTS / 2U) {
      cap = need;
      break;
    }
    cap *= 2U;
  }
  int32_t *p = (int32_t *)realloc(wb->directStack,
                                  (size_t)cap * sizeof(int32_t));
  if (p == NULL) {
    return SMV2_ERR_OOM;
  }
  wb->directStack = p;
  wb->directStackCap = cap;
  return SMV2_OK;
}

static int work_bufs_ensure_derived(EncodedWorkBufs *wb, uint32_t need) {
  if (need <= wb->derivedCap) {
    return SMV2_OK;
  }
  uint32_t cap = (wb->derivedCap == 0U) ? 32U : wb->derivedCap;
  while (cap < need) {
    if (cap > REFMAP_MAX_DERIVED / 2U) {
      cap = need;
      break;
    }
    cap *= 2U;
  }
  ReferenceMapRawDerived *p = (ReferenceMapRawDerived *)realloc(
      wb->derived, (size_t)cap * sizeof(ReferenceMapRawDerived));
  if (p == NULL) {
    return SMV2_ERR_OOM;
  }
  wb->derived = p;
  wb->derivedCap = cap;
  return SMV2_OK;
}

static int work_bufs_ensure_codec(EncodedWorkBufs *wb,
                                  uint32_t directCount,
                                  uint32_t derivedCount) {
  size_t needScratch = REFMAP_SCRATCH_BYTES(directCount, derivedCount);
  if (needScratch > (size_t)UINT32_MAX) {
    return SMV2_ERR_LIMIT;
  }
  if ((uint32_t)needScratch > wb->scratchCap) {
    uint32_t cap = (needScratch < 1024U) ? 1024U : (uint32_t)needScratch;
    uint8_t *p = (uint8_t *)realloc(wb->scratch, (size_t)cap);
    if (p == NULL) {
      return SMV2_ERR_OOM;
    }
    wb->scratch = p;
    wb->scratchCap = cap;
  }
  size_t needEncoded = (size_t)(directCount + derivedCount) * 16U + 128U;
  if (needEncoded > (size_t)UINT32_MAX) {
    return SMV2_ERR_LIMIT;
  }
  if ((uint32_t)needEncoded > wb->encodedCap) {
    uint32_t cap = (needEncoded < 1024U) ? 1024U : (uint32_t)needEncoded;
    uint8_t *p = (uint8_t *)realloc(wb->encoded, (size_t)cap);
    if (p == NULL) {
      return SMV2_ERR_OOM;
    }
    wb->encoded = p;
    wb->encodedCap = cap;
  }
  return SMV2_OK;
}

typedef struct LlvmLoc {
  uint8_t type;
  uint16_t size;
  uint16_t dwarfReg;
  int32_t offset;
} LlvmLoc;

static void decode_llvm_loc(const uint8_t *p, LlvmLoc *out) {
  out->type = p[0];
  memcpy(&out->size, p + 2U, 2U);
  memcpy(&out->dwarfReg, p + 4U, 2U);
  memcpy(&out->offset, p + 8U, 4U);
}

/* Accept SP-relative pointer-sized aligned INDIRECT slots, or fixed-frame
 * FP-indirect slots converted to SP-relative offsets when a verified FP-SP
 * delta is supplied by CFI metadata. */
static bool try_resolve_ptr_slot(const LlvmLoc *loc,
                                 bool hasFpToSpDelta,
                                 int64_t fpToSpDelta,
                                 int32_t *outSpOffset) {
  if (loc->type != SMV2_LOC_INDIRECT ||
      loc->size != (uint16_t)sizeof(void *)) {
    return false;
  }
  int64_t spOff = 0;
  if (loc->dwarfReg == SMV2_ARCH_SP_DWARF_REG) {
    spOff = (int64_t)loc->offset;
  } else if (loc->dwarfReg == SMV2_ARCH_FP_DWARF_REG && hasFpToSpDelta) {
    if ((loc->offset > 0 && fpToSpDelta > INT64_MAX - (int64_t)loc->offset) ||
        (loc->offset < 0 && fpToSpDelta < INT64_MIN - (int64_t)loc->offset)) {
      return false;
    }
    spOff = fpToSpDelta + (int64_t)loc->offset;
    if (spOff < 0 || spOff > (int64_t)INT32_MAX) {
      return false;
    }
  } else {
    return false;
  }
  if (spOff < (int64_t)INT32_MIN || spOff > (int64_t)INT32_MAX) {
    return false;
  }
  if (((uint64_t)spOff & (uint64_t)(sizeof(void *) - 1U)) != 0U) {
    return false;
  }
  *outSpOffset = (int32_t)spOff;
  return true;
}

static bool is_tracked_csr_ptr_reg(const LlvmLoc *loc, uint32_t *outCsrIdx) {
  if (loc->type != SMV2_LOC_REGISTER) {
    return false;
  }
  if (loc->size != (uint16_t)sizeof(void *)) {
    return false;
  }
  uint32_t idx = StackMap_DwarfRegToCsrIdx(loc->dwarfReg);
  if (idx == UINT32_MAX || idx >= REFMAP_MAX_CSR_REGS) {
    return false;
  }
  *outCsrIdx = idx;
  return true;
}

static bool is_const_loc(const LlvmLoc *loc) {
  return loc->type == SMV2_LOC_CONSTANT || loc->type == SMV2_LOC_CONST_INDEX;
}

static bool locs_equal(const LlvmLoc *a, const LlvmLoc *b) {
  if (a->type != b->type || a->dwarfReg != b->dwarfReg) {
    return false;
  }
  if (a->type == SMV2_LOC_REGISTER) {
    return true;
  }
  return a->offset == b->offset;
}

/* ---------- Public API ---------- */

int StackMap_Parse(StackMapV2Index *idx,
                     const uint8_t *raw,
                     size_t rawSize,
                     const StackMapV2Options *opts) {
  if (idx == NULL) {
    return SMV2_ERR_ARG;
  }
  memset(idx, 0, sizeof(*idx));
  if (raw == NULL || rawSize < 16U) {
    return SMV2_ERR_TRUNCATED;
  }

  StackMapV2Options defaultOpts;
  memset(&defaultOpts, 0, sizeof(defaultOpts));
  defaultOpts.allowNonPointerLocations = true;
  if (opts == NULL) {
    opts = &defaultOpts;
  }
  idx->pieSlide = opts->pieSlide;
  idx->transitionHook = opts->transitionHook;
  idx->transitionHookCtx = opts->transitionHookCtx;

  PoolBuilder pool;
  memset(&pool, 0, sizeof(pool));
  EncodedWorkBufs wb;
  memset(&wb, 0, sizeof(wb));

  RecordTemp *recs = NULL;
  uint32_t recCount = 0U;
  uint32_t recCap = 0U;

  size_t off = 0U;
  int rc = SMV2_OK;
  uint32_t uniqueCount = 0U;

  /* A linked ELF .llvm_stackmaps section may concatenate multiple v3 chunks. */
  while (off < rawSize) {
    if (rawSize - off < 16U) {
      rc = SMV2_ERR_TRUNCATED;
      goto fail;
    }

    uint8_t version = 0U;
    uint8_t reserved0 = 0U;
    uint16_t reserved1 = 0U;
    uint32_t numFunctions = 0U;
    uint32_t numConstants = 0U;
    uint32_t numRecords = 0U;

    if (!read_u8(raw, rawSize, &off, &version) ||
        !read_u8(raw, rawSize, &off, &reserved0) ||
        !read_u16(raw, rawSize, &off, &reserved1) ||
        !read_u32(raw, rawSize, &off, &numFunctions) ||
        !read_u32(raw, rawSize, &off, &numConstants) ||
        !read_u32(raw, rawSize, &off, &numRecords)) {
      rc = SMV2_ERR_TRUNCATED;
      goto fail;
    }
    (void)reserved0;
    (void)reserved1;

    if (version != 3U) {
      rc = SMV2_ERR_VERSION;
      goto fail;
    }
    if (numFunctions > SMV2_MAX_FUNCTIONS ||
        numConstants > SMV2_MAX_CONSTANTS ||
        numRecords > SMV2_MAX_RECORDS) {
      rc = SMV2_ERR_LIMIT;
      goto fail;
    }
    if (idx->stats.totalFunctions > UINT32_MAX - numFunctions ||
        idx->stats.totalConstants > UINT32_MAX - numConstants ||
        idx->stats.totalRecords > UINT32_MAX - numRecords) {
      rc = SMV2_ERR_OVERFLOW;
      goto fail;
    }

    /* Validate function table byte length before allocating. */
    if ((size_t)numFunctions > (rawSize - off) / 24U) {
      rc = SMV2_ERR_TRUNCATED;
      goto fail;
    }
    RawFuncInfo *funcs = NULL;
    uint64_t funcRecSum = 0U;
    if (numFunctions > 0U) {
      funcs = (RawFuncInfo *)malloc((size_t)numFunctions * sizeof(RawFuncInfo));
      if (funcs == NULL) {
        rc = SMV2_ERR_OOM;
        goto fail;
      }
      uint32_t fi;
      for (fi = 0U; fi < numFunctions; fi++) {
        if (!read_u64(raw, rawSize, &off, &funcs[fi].address) ||
            !read_u64(raw, rawSize, &off, &funcs[fi].stackSize) ||
            !read_u64(raw, rawSize, &off, &funcs[fi].recordCount)) {
          free(funcs);
          rc = SMV2_ERR_TRUNCATED;
          goto fail;
        }
        if (funcs[fi].recordCount > UINT64_MAX - funcRecSum) {
          free(funcs);
          rc = SMV2_ERR_OVERFLOW;
          goto fail;
        }
        funcRecSum += funcs[fi].recordCount;
      }
    }
    if (funcRecSum != (uint64_t)numRecords) {
      free(funcs);
      rc = SMV2_ERR_FORMAT;
      goto fail;
    }

    /* Skip large constants table (8 bytes each). */
    if ((size_t)numConstants > (rawSize - off) / 8U) {
      free(funcs);
      rc = SMV2_ERR_TRUNCATED;
      goto fail;
    }
    off += (size_t)numConstants * 8U;

    /* Reserve record array capacity. */
    if (recCount + numRecords > recCap) {
      uint32_t newCap = (recCap == 0U) ? 64U : recCap;
      while (newCap < recCount + numRecords) {
        if (newCap > SMV2_MAX_RECORDS / 2U) {
          newCap = recCount + numRecords;
          break;
        }
        newCap *= 2U;
      }
      if (newCap > SMV2_MAX_RECORDS) {
        free(funcs);
        rc = SMV2_ERR_LIMIT;
        goto fail;
      }
      RecordTemp *grown = (RecordTemp *)realloc(
          recs, (size_t)newCap * sizeof(RecordTemp));
      if (grown == NULL) {
        free(funcs);
        rc = SMV2_ERR_OOM;
        goto fail;
      }
      recs = grown;
      recCap = newCap;
    }

    uint32_t funcIdx = 0U;
    uint64_t funcRecRem = (numFunctions > 0U) ? funcs[0].recordCount : 0U;
    uint32_t r;

    for (r = 0U; r < numRecords; r++) {
      while (funcIdx < numFunctions && funcRecRem == 0U) {
        funcIdx++;
        if (funcIdx < numFunctions) {
          funcRecRem = funcs[funcIdx].recordCount;
        }
      }
      uint64_t fnAddr = (funcIdx < numFunctions) ? funcs[funcIdx].address : 0U;
      uint64_t fnStackSize =
          (funcIdx < numFunctions) ? funcs[funcIdx].stackSize : 0U;
      if (funcRecRem > 0U) {
        funcRecRem--;
      }

      uint64_t patchPointId = 0U;
      uint32_t instrOffset = 0U;
      uint16_t recReserved = 0U;
      uint16_t numLocs = 0U;
      if (!read_u64(raw, rawSize, &off, &patchPointId) ||
          !read_u32(raw, rawSize, &off, &instrOffset) ||
          !read_u16(raw, rawSize, &off, &recReserved) ||
          !read_u16(raw, rawSize, &off, &numLocs)) {
        free(funcs);
        rc = SMV2_ERR_TRUNCATED;
        goto fail;
      }
      (void)patchPointId;
      (void)recReserved;

      if ((size_t)numLocs > (rawSize - off) / 12U) {
        free(funcs);
        rc = SMV2_ERR_TRUNCATED;
        goto fail;
      }
      const uint8_t *locBase = raw + off;
      off += (size_t)numLocs * 12U;

      /* Skip record trailer: align8, pad, numLiveOuts, LiveOut[numLiveOuts], align8. */
      if (!align8_checked(rawSize, &off)) {
        free(funcs);
        rc = SMV2_ERR_TRUNCATED;
        goto fail;
      }
      {
        uint16_t pad = 0U;
        uint16_t numLiveOuts = 0U;
        if (!read_u16(raw, rawSize, &off, &pad) ||
            !read_u16(raw, rawSize, &off, &numLiveOuts)) {
          free(funcs);
          rc = SMV2_ERR_TRUNCATED;
          goto fail;
        }
        (void)pad;
        size_t liveOutBytes = (size_t)numLiveOuts * 4U;
        if (liveOutBytes > rawSize - off) {
          free(funcs);
          rc = SMV2_ERR_TRUNCATED;
          goto fail;
        }
        off += liveOutBytes;
        if (!align8_checked(rawSize, &off)) {
          free(funcs);
          rc = SMV2_ERR_TRUNCATED;
          goto fail;
        }
      }

      /* Skip linker-GC'd stub records (fnAddr == 0) cleanly. */
      if (fnAddr == 0U) {
        idx->stats.zeroAddrStubsSkipped++;
        continue;
      }

      /* Guard fnAddr + instrOffset against 64-bit wraparound. */
      if ((uint64_t)instrOffset > UINT64_MAX - fnAddr) {
        free(funcs);
        rc = SMV2_ERR_OVERFLOW;
        goto fail;
      }

      uintptr_t rawPC = (uintptr_t)(fnAddr + (uint64_t)instrOffset);
      uintptr_t strippedPC = SFS_StripCodePtr(rawPC);
      bool isDynamicFrame = (fnStackSize == UINT64_MAX);
      uint32_t frameSize = (fnStackSize <= (uint64_t)UINT32_MAX)
                               ? (uint32_t)fnStackSize
                               : 0U;

      SafepointFrameInfo frameInfo;
      memset(&frameInfo, 0, sizeof(frameInfo));
      frameInfo.frameSizeBytes = frameSize;
      if (!isDynamicFrame && fnStackSize <= (uint64_t)UINT32_MAX) {
        frameInfo.callerSpDeltaBytes = StackMap_ArchCallerSpDelta(frameSize);
        frameInfo.returnAddrOffset = StackMap_ArchReturnAddrOffset(frameSize);
      }

      bool csrHit = false;
      if (opts->csrHook != NULL) {
        if (opts->csrHook((uintptr_t)fnAddr, strippedPC, fnStackSize,
                          &frameInfo, opts->csrHookCtx)) {
          csrHit = true;
          idx->stats.csrHookHits++;
        } else {
          frameInfo.csrPresentMask = 0U;
          idx->stats.csrHookMisses++;
        }
      }

      bool hasFpToSpDelta = false;
      int64_t fpToSpDelta = 0;
      if (opts->fpDeltaHook != NULL) {
        hasFpToSpDelta = opts->fpDeltaHook((uintptr_t)fnAddr, strippedPC,
                                           fnStackSize, &fpToSpDelta,
                                           opts->fpDeltaHookCtx);
      }

      /* Parse statepoint header: 3 CONSTANT locs -> callConv, patchBytes, numDeopt.
       * Never silently fall back to gcStartIdx = 0 on malformed headers. */
      bool forceUnknown = false;
      bool headerValid = false;
      uint32_t gcStartIdx = 0U;
      if (numLocs >= 3U) {
        LlvmLoc l0, l1, l2;
        decode_llvm_loc(locBase, &l0);
        decode_llvm_loc(locBase + 12U, &l1);
        decode_llvm_loc(locBase + 24U, &l2);
        if (l0.type == SMV2_LOC_CONSTANT && l1.type == SMV2_LOC_CONSTANT &&
            l2.type == SMV2_LOC_CONSTANT && l2.offset >= 0 &&
            (uint32_t)l2.offset <= (uint32_t)numLocs - 3U) {
          gcStartIdx = 3U + (uint32_t)l2.offset;
          headerValid = true;
        }
      }

      if (!headerValid) {
        if (opts->fallbackOnUnsupportedDerived) {
          forceUnknown = true;
          idx->stats.derivedFallbacks++;
        } else {
          free(funcs);
          rc = SMV2_ERR_FORMAT;
          goto fail;
        }
      }

      /* Dynamic frame sentinel (UINT64_MAX) with no SP-based CFI metadata
       * must degrade conservatively to REFMAP_UNKNOWN_OFFSET. */
      if (!forceUnknown && (isDynamicFrame || fnStackSize > (uint64_t)UINT32_MAX) && !csrHit) {
        forceUnknown = true;
        frameInfo.callerSpDeltaBytes = 0U;
        frameInfo.returnAddrOffset = 0;
        frameInfo.csrPresentMask = 0U;
      }

      uint32_t gcLocCount = headerValid ? ((uint32_t)numLocs - gcStartIdx) : 0U;
      uint32_t directStackCount = 0U;
      uint32_t directRegMask = 0U;
      uint32_t derivedCount = 0U;
      uint32_t derivedRegMaskUsed = 0U;

      /* Odd trailing location cannot form a complete (base, derived) pair. */
      if (!forceUnknown && (gcLocCount & 1U) != 0U) {
        if (opts->fallbackOnUnsupportedDerived) {
          forceUnknown = true;
          idx->stats.derivedFallbacks++;
        } else {
          free(funcs);
          rc = SMV2_ERR_FORMAT;
          goto fail;
        }
      }

      if (!forceUnknown && gcLocCount > 0U) {
        uint32_t li;
        for (li = gcStartIdx; li < (uint32_t)numLocs; li += 2U) {
          LlvmLoc baseLoc;
          LlvmLoc derLoc;
          decode_llvm_loc(locBase + (size_t)li * 12U, &baseLoc);
          decode_llvm_loc(locBase + (size_t)(li + 1U) * 12U, &derLoc);

          /* Only skip CONSTANT / CONST_INDEX pairs when explicitly allowed. */
          if (is_const_loc(&baseLoc) && is_const_loc(&derLoc)) {
            if (opts->allowNonPointerLocations) {
              continue;
            }
            free(funcs);
            rc = SMV2_ERR_FORMAT;
            goto fail;
          }

          /* Validate base location. */
          uint32_t baseCsrIdx = UINT32_MAX;
          int32_t baseSpOff = 0;
          bool baseIsStack = try_resolve_ptr_slot(&baseLoc, hasFpToSpDelta,
                                                  fpToSpDelta, &baseSpOff);
          bool baseIsReg = !baseIsStack &&
                           is_tracked_csr_ptr_reg(&baseLoc, &baseCsrIdx);
          if (!baseIsStack && !baseIsReg) {
            if (opts->fallbackOnUnsupportedDerived) {
              forceUnknown = true;
              idx->stats.derivedFallbacks++;
              break;
            }
            free(funcs);
            rc = (baseLoc.type == SMV2_LOC_INDIRECT ||
                  baseLoc.type == SMV2_LOC_REGISTER)
                     ? SMV2_ERR_UNSUPPORTED_DERIVED
                     : SMV2_ERR_FORMAT;
            goto fail;
          }

          if (baseIsStack) {
            if (directStackCount >= REFMAP_MAX_SLOTS) {
              free(funcs);
              rc = SMV2_ERR_LIMIT;
              goto fail;
            }
            rc = work_bufs_ensure_direct(&wb, directStackCount + 1U);
            if (rc != SMV2_OK) {
              free(funcs);
              goto fail;
            }
            wb.directStack[directStackCount++] = baseSpOff;
          } else {
            directRegMask |= (1U << baseCsrIdx);
          }

          /* Identical (base, derived) pair represents a self-rooted direct ref. */
          if (locs_equal(&baseLoc, &derLoc)) {
            continue;
          }

          /* Validate derived location. */
          uint32_t derCsrIdx = UINT32_MAX;
          int32_t derSpOff = 0;
          bool derIsStack = try_resolve_ptr_slot(&derLoc, hasFpToSpDelta,
                                                 fpToSpDelta, &derSpOff);
          bool derIsReg = !derIsStack &&
                          is_tracked_csr_ptr_reg(&derLoc, &derCsrIdx);
          if (!derIsStack && !derIsReg) {
            if (opts->fallbackOnUnsupportedDerived) {
              forceUnknown = true;
              idx->stats.derivedFallbacks++;
              break;
            }
            free(funcs);
            rc = (derLoc.type == SMV2_LOC_INDIRECT ||
                  derLoc.type == SMV2_LOC_REGISTER)
                     ? SMV2_ERR_UNSUPPORTED_DERIVED
                     : SMV2_ERR_FORMAT;
            goto fail;
          }

          /* Enforce REFMAP_MAX_DERIVED on actual filtered derived pairs. */
          if (derivedCount >= REFMAP_MAX_DERIVED) {
            free(funcs);
            rc = SMV2_ERR_LIMIT;
            goto fail;
          }
          rc = work_bufs_ensure_derived(&wb, derivedCount + 1U);
          if (rc != SMV2_OK) {
            free(funcs);
            goto fail;
          }

          ReferenceMapRawDerived *d = &wb.derived[derivedCount++];
          d->derivedIsReg = derIsReg;
          d->derivedRegIdx = derIsReg ? derCsrIdx : 0U;
          d->slotOffsetBytes = derIsStack ? derSpOff : 0;
          d->baseIsReg = baseIsReg;
          d->baseRegIdx = baseIsReg ? baseCsrIdx : 0U;
          d->baseOffsetBytes = baseIsStack ? baseSpOff : 0;
          if (derIsReg) {
            if ((derivedRegMaskUsed & (1U << derCsrIdx)) != 0U) {
              if (opts->fallbackOnUnsupportedDerived) {
                forceUnknown = true;
                idx->stats.derivedFallbacks++;
                break;
              }
              free(funcs);
              rc = SMV2_ERR_UNSUPPORTED_DERIVED;
              goto fail;
            }
            derivedRegMaskUsed |= (1U << derCsrIdx);
          }
        }
      }

      /* Order-independent disjointness check between direct and derived regs. */
      if (!forceUnknown && (directRegMask & derivedRegMaskUsed) != 0U) {
        if (opts->fallbackOnUnsupportedDerived) {
          forceUnknown = true;
          idx->stats.derivedFallbacks++;
        } else {
          free(funcs);
          rc = SMV2_ERR_UNSUPPORTED_DERIVED;
          goto fail;
        }
      }

      /* Disjointness check between direct and derived stack slots. */
      if (!forceUnknown && derivedCount > 0U) {
        uint32_t di;
        for (di = 0U; di < derivedCount && !forceUnknown; di++) {
          if (!wb.derived[di].derivedIsReg) {
            int32_t dOff = wb.derived[di].slotOffsetBytes;
            uint32_t si;
            for (si = 0U; si < directStackCount; si++) {
              if (wb.directStack[si] == dOff) {
                if (opts->fallbackOnUnsupportedDerived) {
                  forceUnknown = true;
                  idx->stats.derivedFallbacks++;
                  break;
                }
                free(funcs);
                rc = SMV2_ERR_UNSUPPORTED_DERIVED;
                goto fail;
              }
            }
          }
        }
      }

      uint32_t mapOffset = REFMAP_EMPTY_OFFSET;
      if (forceUnknown) {
        mapOffset = REFMAP_UNKNOWN_OFFSET;
        idx->stats.unknownMapRecords++;
      } else if (directStackCount == 0U && directRegMask == 0U &&
                 derivedCount == 0U) {
        mapOffset = REFMAP_EMPTY_OFFSET;
        idx->stats.emptyMapRecords++;
      } else {
        rc = work_bufs_ensure_codec(&wb, directStackCount, derivedCount);
        if (rc != SMV2_OK) {
          free(funcs);
          goto fail;
        }
        ReferenceMapRawDesc rawDesc;
        rawDesc.flags = 0U;
        rawDesc.directStackCount = directStackCount;
        rawDesc.directStackOffsetsBytes =
            (directStackCount > 0U) ? wb.directStack : NULL;
        rawDesc.directRegMask = directRegMask;
        rawDesc.derivedCount = derivedCount;
        rawDesc.derived = (derivedCount > 0U) ? wb.derived : NULL;

        uint32_t encLen = 0U;
        int encRc = ReferenceMap_NormalizeAndEncode(
            &rawDesc, wb.scratch, wb.scratchCap, wb.encoded, wb.encodedCap,
            &encLen);
        if (encRc != REFMAP_OK) {
          if (opts->fallbackOnUnsupportedDerived &&
              (encRc == REFMAP_ERR_DISJOINT ||
               encRc == REFMAP_ERR_ALIGNMENT ||
               encRc == REFMAP_ERR_UNRESOLVED_REG)) {
            mapOffset = REFMAP_UNKNOWN_OFFSET;
            idx->stats.unknownMapRecords++;
            idx->stats.derivedFallbacks++;
          } else {
            free(funcs);
            rc = (encRc == REFMAP_ERR_DISJOINT) ? SMV2_ERR_UNSUPPORTED_DERIVED
                                                : SMV2_ERR_REFMAP;
            goto fail;
          }
        } else {
          rc = pool_builder_intern(&pool, wb.encoded, encLen, &mapOffset);
          if (rc != SMV2_OK) {
            free(funcs);
            goto fail;
          }
          idx->stats.derivedPairsEncoded += derivedCount;
          if (directRegMask != 0U) {
            uint32_t m = directRegMask;
            while (m != 0U) {
              idx->stats.regRootsEncoded += (m & 1U);
              m >>= 1U;
            }
          }
        }
      }

      RecordTemp *rt = &recs[recCount++];
      rt->pc = strippedPC;
      rt->frame = frameInfo;
      rt->frame.mapOffset = mapOffset;
    }

    free(funcs);
    idx->stats.totalFunctions += numFunctions;
    idx->stats.totalConstants += numConstants;
    idx->stats.totalRecords += numRecords;

    if (!align8_checked(rawSize, &off)) {
      rc = SMV2_ERR_TRUNCATED;
      goto fail;
    }
  }

  idx->stats.uniquePoolEntries = pool.entryCount;
  work_bufs_destroy(&wb);
  pool_builder_free_temp(&pool);

  /* Sort records by stripped PC. */
  if (recCount > 1U) {
    qsort(recs, (size_t)recCount, sizeof(RecordTemp), cmp_record_temp_by_pc);
  }

  /* Deduplicate or reject duplicate stripped PCs. Conflicting metadata
   * degrades deterministically to REFMAP_UNKNOWN_OFFSET instead of relying on
   * unstable qsort ordering. */
  {
    uint32_t i;
    for (i = 0U; i < recCount; i++) {
      if (uniqueCount > 0U && recs[i].pc == recs[uniqueCount - 1U].pc) {
        if (opts->rejectDuplicatePcs) {
          rc = SMV2_ERR_DUPLICATE_PC;
          goto fail;
        }
        if (memcmp(&recs[i].frame, &recs[uniqueCount - 1U].frame,
                   sizeof(SafepointFrameInfo)) != 0) {
          if (recs[uniqueCount - 1U].frame.mapOffset != REFMAP_UNKNOWN_OFFSET) {
            idx->stats.unknownMapRecords++;
          }
          memset(&recs[uniqueCount - 1U].frame, 0, sizeof(SafepointFrameInfo));
          recs[uniqueCount - 1U].frame.mapOffset = REFMAP_UNKNOWN_OFFSET;
        }
        idx->stats.duplicatePcsSkipped++;
        continue;
      }
      if (uniqueCount != i) {
        recs[uniqueCount] = recs[i];
      }
      uniqueCount++;
    }
  }

  if (uniqueCount > 0U) {
    idx->pcs = (uintptr_t *)malloc((size_t)uniqueCount * sizeof(uintptr_t));
    idx->frames = (SafepointFrameInfo *)malloc(
        (size_t)uniqueCount * sizeof(SafepointFrameInfo));
    if (idx->pcs == NULL || idx->frames == NULL) {
      rc = SMV2_ERR_OOM;
      goto fail;
    }
    uint32_t i;
    for (i = 0U; i < uniqueCount; i++) {
      idx->pcs[i] = recs[i].pc;
      idx->frames[i] = recs[i].frame;
    }
    idx->hashSlots = build_pc_hash_table(idx->pcs, uniqueCount, &idx->hashMask);
  }

  free(recs);
  recs = NULL;

  idx->pool = pool.bytes;
  idx->poolSize = pool.size;
  idx->count = uniqueCount;
  idx->stats.uniquePcs = uniqueCount;
  idx->stats.poolBytes = pool.size;
  return SMV2_OK;

fail:
  free(recs);
  work_bufs_destroy(&wb);
  pool_builder_destroy(&pool);
  StackMap_Destroy(idx);
  return rc;
}

void StackMap_Destroy(StackMapV2Index *idx) {
  if (idx == NULL) {
    return;
  }
  free(idx->pool);
  free(idx->pcs);
  free(idx->frames);
  free(idx->hashSlots);
  memset(idx, 0, sizeof(*idx));
}

void StackMap_SetPieSlide(StackMapV2Index *idx, uintptr_t pieSlide) {
  if (idx != NULL) {
    idx->pieSlide = pieSlide;
  }
}

static StackFrameLookupStatus lookup_stripped_key(const StackMapV2Index *idx,
                                                  uintptr_t key,
                                                  SafepointFrameInfo *outInfo) {
  if (idx == NULL || outInfo == NULL || idx->count == 0U) {
    return SFS_LOOKUP_UNKNOWN;
  }

  if (idx->hashSlots != NULL) {
    uint32_t slot = hash_pc(key) & idx->hashMask;
    while (idx->hashSlots[slot] != SMV2_HASH_EMPTY) {
      uint32_t i = idx->hashSlots[slot];
      if (idx->pcs[i] == key) {
        *outInfo = idx->frames[i];
        return SFS_LOOKUP_EXACT;
      }
      slot = (slot + 1U) & idx->hashMask;
    }
    return SFS_LOOKUP_UNKNOWN;
  }

  /* Binary search fallback if hash table was not allocated. */
  uint32_t lo = 0U;
  uint32_t hi = idx->count;
  while (lo < hi) {
    uint32_t mid = lo + (hi - lo) / 2U;
    uintptr_t cur = idx->pcs[mid];
    if (cur == key) {
      *outInfo = idx->frames[mid];
      return SFS_LOOKUP_EXACT;
    }
    if (cur < key) {
      lo = mid + 1U;
    } else {
      hi = mid;
    }
  }
  return SFS_LOOKUP_UNKNOWN;
}

static bool is_valid_transition_info(const SafepointFrameInfo *info) {
  if (info == NULL || info->callerSpDeltaBytes == 0U ||
      (info->callerSpDeltaBytes & (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
    return false;
  }
  if (info->returnAddrOffset < 0 ||
      (uint32_t)info->returnAddrOffset > info->callerSpDeltaBytes ||
      (info->callerSpDeltaBytes - (uint32_t)info->returnAddrOffset) <
          sizeof(uintptr_t)) {
    return false;
  }
  if (((uint32_t)info->returnAddrOffset &
       (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
    return false;
  }
  if ((info->csrPresentMask & ~((1U << REFMAP_MAX_CSR_REGS) - 1U)) != 0U) {
    return false;
  }
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    if ((info->csrPresentMask & (1U << r)) != 0U) {
      if ((info->csrSaveOffsets[r] &
           (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U) {
        return false;
      }
      if (info->csrSaveOffsets[r] > info->callerSpDeltaBytes ||
          (info->callerSpDeltaBytes - info->csrSaveOffsets[r]) <
              sizeof(uintptr_t) ||
          info->csrSaveOffsets[r] == (uint32_t)info->returnAddrOffset) {
        return false;
      }
      for (uint32_t r2 = 0U; r2 < r; ++r2) {
        if ((info->csrPresentMask & (1U << r2)) != 0U &&
            info->csrSaveOffsets[r2] == info->csrSaveOffsets[r]) {
          return false;
        }
      }
    }
  }
  return true;
}

static StackFrameLookupStatus lookup_with_transition_fallback(
    const StackMapV2Index *idx,
    uintptr_t key,
    SafepointFrameInfo *outInfo) {
  StackFrameLookupStatus status = lookup_stripped_key(idx, key, outInfo);
  if (status == SFS_LOOKUP_EXACT) {
    return SFS_LOOKUP_EXACT;
  }
  if (idx->transitionHook != NULL) {
    memset(outInfo, 0, sizeof(*outInfo));
    if (idx->transitionHook(key, outInfo, idx->transitionHookCtx) &&
        is_valid_transition_info(outInfo)) {
      return SFS_LOOKUP_C_TRANSITION;
    }
    memset(outInfo, 0, sizeof(*outInfo));
  }
  return SFS_LOOKUP_UNKNOWN;
}

/* TODO(StackMapAdapter): Improve lookup hot-path cache locality.
 * Consider adding a small per-thread direct-mapped PC cache in front of the
 * open-addressed hash table probe (and binary-search fallback) to reduce
 * cache-line misses on repeated safepoint lookups.
 */
StackFrameLookupStatus StackMap_Lookup(uintptr_t strippedIP,
                                         SafepointFrameInfo *outInfo,
                                         void *lookupCtx) {
  const StackMapV2Index *idx = (const StackMapV2Index *)lookupCtx;
  if (idx == NULL || outInfo == NULL ||
      (idx->count == 0U && idx->transitionHook == NULL)) {
    return SFS_LOOKUP_UNKNOWN;
  }
  uintptr_t key = SFS_StripCodePtr(strippedIP);
  if (idx->pieSlide != 0U) {
    if (key < idx->pieSlide) {
      return SFS_LOOKUP_UNKNOWN;
    }
    key -= idx->pieSlide;
  }
  return lookup_with_transition_fallback(idx, key, outInfo);
}

StackFrameLookupStatus StackMap_LookupWithSlide(const StackMapV2Index *idx,
                                                  uintptr_t runtimeIP,
                                                  uintptr_t pieSlide,
                                                  SafepointFrameInfo *outInfo) {
  if (idx == NULL || outInfo == NULL) {
    return SFS_LOOKUP_UNKNOWN;
  }
  uintptr_t stripped = SFS_StripCodePtr(runtimeIP);
  if (stripped < pieSlide) {
    return SFS_LOOKUP_UNKNOWN;
  }
  return lookup_with_transition_fallback(idx, stripped - pieSlide, outInfo);
}

#else
typedef int stackslice_unused_tu_t;
#endif
