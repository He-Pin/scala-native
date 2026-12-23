/*
 * test_stack_map_v2_adapter.c - Unit & real-data tests for StackMapV2Adapter.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#include "StackMapV2Adapter.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------- Minimal LLVM StackMap v3 binary builder ---------- */

typedef struct Buf {
  uint8_t *data;
  size_t size;
  size_t cap;
} Buf;

static void buf_push_bytes(Buf *b, const void *src, size_t n) {
  if (b->size + n > b->cap) {
    size_t nc = (b->cap == 0U) ? 256U : b->cap;
    while (nc < b->size + n) {
      nc *= 2U;
    }
    uint8_t *p = (uint8_t *)realloc(b->data, nc);
    assert(p != NULL);
    b->data = p;
    b->cap = nc;
  }
  memcpy(b->data + b->size, src, n);
  b->size += n;
}

static void buf_u8(Buf *b, uint8_t v) { buf_push_bytes(b, &v, 1U); }
static void buf_u16(Buf *b, uint16_t v) { buf_push_bytes(b, &v, 2U); }
static void buf_u32(Buf *b, uint32_t v) { buf_push_bytes(b, &v, 4U); }
static void buf_u64(Buf *b, uint64_t v) { buf_push_bytes(b, &v, 8U); }
static void buf_i32(Buf *b, int32_t v) { buf_push_bytes(b, &v, 4U); }
static void buf_align8(Buf *b) {
  while ((b->size & 7U) != 0U) {
    buf_u8(b, 0U);
  }
}

static void emit_header(Buf *b, uint8_t version, uint32_t nFunc,
                        uint32_t nConst, uint32_t nRec) {
  buf_u8(b, version);
  buf_u8(b, 0U);
  buf_u16(b, 0U);
  buf_u32(b, nFunc);
  buf_u32(b, nConst);
  buf_u32(b, nRec);
}

static void emit_func(Buf *b, uint64_t addr, uint64_t stackSize,
                      uint64_t recCount) {
  buf_u64(b, addr);
  buf_u64(b, stackSize);
  buf_u64(b, recCount);
}

static void emit_loc(Buf *b, uint8_t type, uint16_t size, uint16_t dwarfReg,
                     int32_t off) {
  buf_u8(b, type);
  buf_u8(b, 0U);
  buf_u16(b, size);
  buf_u16(b, dwarfReg);
  buf_u16(b, 0U);
  buf_i32(b, off);
}

static void emit_sp_header(Buf *b, uint64_t ppId, uint32_t instrOff,
                           uint16_t numLocs) {
  buf_u64(b, ppId);
  buf_u32(b, instrOff);
  buf_u16(b, 0U);
  buf_u16(b, numLocs);
}

static void emit_sp_trailer(Buf *b) {
  buf_align8(b);
  buf_u16(b, 0U); /* pad */
  buf_u16(b, 0U); /* numLiveOuts */
  buf_align8(b);
}

/* ---------- Test visitors & hooks ---------- */

typedef struct VisitLog {
  uint32_t directStackHits;
  uint32_t directRegHits;
  uint32_t derivedHits;
  uint32_t fallbackHits;
  uintptr_t lastSeenVals[16];
  uint32_t valCount;
} VisitLog;

static void record_slot(void *slotPtr, int32_t location, bool isNarrow,
                        bool isReg, void *ctx) {
  VisitLog *log = (VisitLog *)ctx;
  (void)location;
  (void)isNarrow;
  if (isReg) {
    log->directRegHits++;
  } else {
    log->directStackHits++;
  }
  if (log->valCount < 16U) {
    log->lastSeenVals[log->valCount++] = SFS_LoadPtrSlot(slotPtr);
  }
}

static void record_derived(void *derivedSlotPtr, void *baseSlotPtr,
                           int32_t derivedLocation, bool derivedIsReg,
                           int32_t baseLocation, bool baseIsReg, void *ctx) {
  VisitLog *log = (VisitLog *)ctx;
  (void)derivedSlotPtr;
  (void)baseSlotPtr;
  (void)derivedLocation;
  (void)derivedIsReg;
  (void)baseLocation;
  (void)baseIsReg;
  log->derivedHits++;
}

static int record_fallback(uintptr_t curSp, uint32_t remainingBytes,
                           uintptr_t curIP, void *ctx) {
  VisitLog *log = (VisitLog *)ctx;
  (void)curSp;
  (void)remainingBytes;
  (void)curIP;
  log->fallbackHits++;
  return 0;
}

static bool sample_csr_hook(uintptr_t funcAddr, uintptr_t strippedPC,
                            uint64_t rawStackSize,
                            SafepointFrameInfo *inoutFrame, void *ctx) {
  (void)funcAddr;
  (void)strippedPC;
  (void)rawStackSize;
  (void)ctx;
  inoutFrame->csrSaveOffsets[0] = 32U; /* e.g. rbx saved at sp+32 */
  inoutFrame->csrPresentMask = 1U;
  return true;
}

static bool aarch64_writeback_csr_hook(uintptr_t funcAddr,
                                       uintptr_t strippedPC,
                                       uint64_t rawStackSize,
                                       SafepointFrameInfo *inoutFrame,
                                       void *ctx) {
  (void)funcAddr;
  (void)strippedPC;
  (void)ctx;
  if (rawStackSize == UINT64_MAX) {
    /* Simulate SP-based CFI resolving dynamic frame to 96B with LR at SP+8. */
    inoutFrame->callerSpDeltaBytes = 96U;
    inoutFrame->returnAddrOffset = 8;
    inoutFrame->csrSaveOffsets[0] = 88U; /* x19 at SP+88 */
    inoutFrame->csrPresentMask = 1U;
    return true;
  }
  inoutFrame->callerSpDeltaBytes = 96U;
  inoutFrame->returnAddrOffset = 8; /* overrides x86 heuristic 88 */
  inoutFrame->csrSaveOffsets[0] = 88U;
  inoutFrame->csrPresentMask = 1U;
  return true;
}

static bool fixed_fp_delta_hook(uintptr_t funcAddr,
                                uintptr_t strippedPC,
                                uint64_t rawStackSize,
                                int64_t *outFpToSpDelta,
                                void *ctx) {
  (void)funcAddr;
  (void)strippedPC;
  (void)rawStackSize;
  (void)ctx;
  *outFpToSpDelta = 48; /* FP = SP + 48 */
  return true;
}

/* ---------- Unit tests ---------- */

static void test_reject_bad_inputs(void) {
  StackMapV2Index idx;
  assert(StackMapV2_Parse(NULL, NULL, 0U, NULL) == SMV2_ERR_ARG);
  assert(StackMapV2_Parse(&idx, NULL, 0U, NULL) == SMV2_ERR_TRUNCATED);

  /* Version != 3 rejected. */
  Buf b = {NULL, 0U, 0U};
  emit_header(&b, 2U, 0U, 0U, 0U);
  assert(StackMapV2_Parse(&idx, b.data, b.size, NULL) == SMV2_ERR_VERSION);
  free(b.data);

  /* DoS bound: huge numFunctions rejected without OOM. */
  Buf dos = {NULL, 0U, 0U};
  emit_header(&dos, 3U, SMV2_MAX_FUNCTIONS + 1U, 0U, 0U);
  assert(StackMapV2_Parse(&idx, dos.data, dos.size, NULL) == SMV2_ERR_LIMIT);
  free(dos.data);

  /* Truncated function table. */
  Buf tr = {NULL, 0U, 0U};
  emit_header(&tr, 3U, 1U, 0U, 0U);
  buf_u64(&tr, 0x1000U); /* only 8 bytes instead of 24 */
  assert(StackMapV2_Parse(&idx, tr.data, tr.size, NULL) == SMV2_ERR_TRUNCATED);
  free(tr.data);

  /* Truncated record location array. */
  Buf tr2 = {NULL, 0U, 0U};
  emit_header(&tr2, 3U, 1U, 0U, 1U);
  emit_func(&tr2, 0x1000U, 64U, 1U);
  emit_sp_header(&tr2, 1U, 0x10U, 4U);
  emit_loc(&tr2, SMV2_LOC_CONSTANT, 8U, 0U, 0); /* only 1 of 4 locs */
  assert(StackMapV2_Parse(&idx, tr2.data, tr2.size, NULL) == SMV2_ERR_TRUNCATED);
  free(tr2.data);

  printf("[PASS] test_reject_bad_inputs\n");
}

static void test_empty_direct_csr_derived_and_dedup(void) {
  Buf b = {NULL, 0U, 0U};
  /* 2 functions, 0 constants, 4 records (2 share identical refmap -> dedup). */
  emit_header(&b, 3U, 2U, 0U, 4U);
  emit_func(&b, 0x10000U, 64U, 3U);
  emit_func(&b, 0x20000U, 64U, 1U);

  /* Record 0: empty safepoint (0 GC pairs after 3 header constants). */
  emit_sp_header(&b, 100U, 0x10U, 3U);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0); /* numDeopt = 0 */
  emit_sp_trailer(&b);

  /* Record 1: 1 direct stack slot (+8) + 1 direct CSR reg (rbx/x19) + 1 derived stack slot (+16 <- +8). */
#if defined(__x86_64__) || defined(_M_X64)
  uint16_t spReg = 7U;
  uint16_t csrReg = 3U; /* rbx */
#elif defined(__aarch64__) || defined(_M_ARM64)
  uint16_t spReg = 31U;
  uint16_t csrReg = 19U; /* x19 */
#else
  uint16_t spReg = 0U;
  uint16_t csrReg = 0U;
#endif
  emit_sp_header(&b, 101U, 0x20U, 7U);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  /* pair 0: base=+8, derived=+16 */
  emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 8);
  emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 16);
  /* pair 1: self-rooted CSR reg */
  emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrReg, 0);
  emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrReg, 0);
  emit_sp_trailer(&b);

  /* Record 2: identical refmap to Record 1 -> must deduplicate in pool! */
  emit_sp_header(&b, 102U, 0x30U, 7U);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 8);
  emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 16);
  emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrReg, 0);
  emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrReg, 0);
  emit_sp_trailer(&b);

  /* Record 3: function 2, same direct stack slot (+8) and CSR reg. */
  emit_sp_header(&b, 103U, 0x08U, 7U);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 8);
  emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 16);
  emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrReg, 0);
  emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrReg, 0);
  emit_sp_trailer(&b);

  StackMapV2Options opts;
  memset(&opts, 0, sizeof(opts));
  opts.rejectDuplicatePcs = true;
  opts.csrHook = sample_csr_hook;

  StackMapV2Index idx;
  int rc = StackMapV2_Parse(&idx, b.data, b.size, &opts);
  if (rc != SMV2_OK) { fprintf(stderr, "rc=%d\n", rc); }
  assert(rc == SMV2_OK);
  assert(idx.stats.totalFunctions == 2U);
  assert(idx.stats.totalRecords == 4U);
  assert(idx.stats.uniquePcs == 4U);
  assert(idx.stats.emptyMapRecords == 1U);
  assert(idx.stats.uniquePoolEntries == 1U); /* All 3 non-empty deduped to 1! */
  assert(idx.stats.csrHookHits == 4U);
  assert(idx.stats.derivedPairsEncoded == 3U);

  /* Verify lookup & StackFrameSlice_ScanChainSTW integration. */
  SafepointFrameInfo fi;
  assert(StackMapV2_Lookup(0x10010U, &fi, &idx) == SFS_LOOKUP_EXACT);
  assert(fi.mapOffset == REFMAP_EMPTY_OFFSET);
  assert(StackMapV2_LookupWithSlide(&idx, 0x50000U + 0x10020U, 0x50000U, &fi) ==
         SFS_LOOKUP_EXACT);
  assert(fi.mapOffset == 0U); /* Offset 0 is valid! */
  assert(fi.csrPresentMask == 1U && fi.csrSaveOffsets[0] == 32U);

  /* Build a 1-frame fake stack payload matching Record 1 at PC 0x10020. */
  uint8_t payload[128];
  memset(payload, 0, sizeof(payload));
  uintptr_t baseObj = (uintptr_t)0xCAFE0000U;
  uintptr_t derObj = (uintptr_t)0xCAFE0018U;
  uintptr_t csrObj = (uintptr_t)0xBEEF0000U;
  SFS_StorePtrSlot(payload + 8, baseObj);
  SFS_StorePtrSlot(payload + 16, derObj);

  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                       0U, NULL);
  slice.topCsrValidMask = 1U;
  slice.topRegSaveSlots[0] = csrObj;
  StackFrameSlice_Publish(&slice, (uintptr_t)0x10020U, false, NULL, NULL);

  VisitLog log;
  memset(&log, 0, sizeof(log));
  uint32_t walked = 0U;
  rc = StackFrameSlice_ScanChainSTW(&slice, idx.pool, idx.poolSize,
                                    StackMapV2_Lookup, &idx,
                                    record_fallback, &log,
                                    record_slot, record_derived, &log,
                                    &walked);
  assert(rc == REFMAP_OK);
  assert(walked == 1U);
  assert(log.directStackHits == 1U);
  assert(log.directRegHits == 1U);
  assert(log.derivedHits == 1U);
  assert(log.fallbackHits == 0U);

  StackMapV2_Destroy(&idx);
  free(b.data);
  printf("[PASS] test_empty_direct_csr_derived_and_dedup\n");
}

static void test_duplicate_pcs_and_unsupported_derived(void) {
  /* Duplicate PCs */
  Buf dup = {NULL, 0U, 0U};
  emit_header(&dup, 3U, 1U, 0U, 2U);
  emit_func(&dup, 0x1000U, 32U, 2U);
  emit_sp_header(&dup, 1U, 0x10U, 3U);
  emit_loc(&dup, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&dup, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&dup, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_sp_trailer(&dup);
  emit_sp_header(&dup, 2U, 0x10U, 3U);
  emit_loc(&dup, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&dup, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&dup, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_sp_trailer(&dup);

  StackMapV2Index idx;
  StackMapV2Options opts;
  memset(&opts, 0, sizeof(opts));
  opts.rejectDuplicatePcs = true;
  assert(StackMapV2_Parse(&idx, dup.data, dup.size, &opts) ==
         SMV2_ERR_DUPLICATE_PC);

  opts.rejectDuplicatePcs = false;
  assert(StackMapV2_Parse(&idx, dup.data, dup.size, &opts) == SMV2_OK);
  assert(idx.stats.uniquePcs == 1U);
  assert(idx.stats.duplicatePcsSkipped == 1U);
  StackMapV2_Destroy(&idx);
  free(dup.data);

  /* Unsupported derived pair (base is CONSTANT, derived is INDIRECT). */
  Buf bad = {NULL, 0U, 0U};
  emit_header(&bad, 3U, 1U, 0U, 1U);
  emit_func(&bad, 0x3000U, 32U, 1U);
  emit_sp_header(&bad, 9U, 0x04U, 5U);
  emit_loc(&bad, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&bad, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&bad, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&bad, SMV2_LOC_DIRECT, 8U, 7U, 16);
  emit_loc(&bad, SMV2_LOC_INDIRECT, 8U, 7U, 24);
  emit_sp_trailer(&bad);

  memset(&opts, 0, sizeof(opts));
  opts.allowNonPointerLocations = true;
  opts.fallbackOnUnsupportedDerived = false;
  assert(StackMapV2_Parse(&idx, bad.data, bad.size, &opts) ==
         SMV2_ERR_FORMAT);

  opts.fallbackOnUnsupportedDerived = true;
  assert(StackMapV2_Parse(&idx, bad.data, bad.size, &opts) == SMV2_OK);
  assert(idx.stats.unknownMapRecords == 1U);
  assert(idx.stats.derivedFallbacks == 1U);
  StackMapV2_Destroy(&idx);
  free(bad.data);

  printf("[PASS] test_duplicate_pcs_and_unsupported_derived\n");
}

static void test_real_section_file(const char *path) {
  FILE *fp = fopen(path, "rb");
  if (fp == NULL) {
    printf("[SKIP] test_real_section_file (%s not found)\n", path);
    return;
  }
  fseek(fp, 0, SEEK_END);
  long sz = ftell(fp);
  fseek(fp, 0, SEEK_SET);
  assert(sz > 0);
  uint8_t *buf = (uint8_t *)malloc((size_t)sz);
  assert(buf != NULL);
  size_t got = fread(buf, 1U, (size_t)sz, fp);
  fclose(fp);
  assert(got == (size_t)sz);

  StackMapV2Options opts;
  memset(&opts, 0, sizeof(opts));
  opts.allowNonPointerLocations = true;
  opts.fallbackOnUnsupportedDerived = true;
  opts.rejectDuplicatePcs = false;

  StackMapV2Index idx;
  int rc = StackMapV2_Parse(&idx, buf, (size_t)sz, &opts);
  assert(rc == SMV2_OK);
  printf("[PASS] real .llvm_stackmaps (%s, %zu bytes): "
         "funcs=%u recs=%u uniquePcs=%u dupSkipped=%u "
         "poolEntries=%u poolBytes=%u empty=%u unknown=%u "
         "derived=%u derivedFallbacks=%u regRoots=%u\n",
         path, (size_t)sz,
         idx.stats.totalFunctions,
         idx.stats.totalRecords,
         idx.stats.uniquePcs,
         idx.stats.duplicatePcsSkipped,
         idx.stats.uniquePoolEntries,
         idx.stats.poolBytes,
         idx.stats.emptyMapRecords,
         idx.stats.unknownMapRecords,
         idx.stats.derivedPairsEncoded,
         idx.stats.derivedFallbacks,
         idx.stats.regRootsEncoded);

  /* Probe a few real records through StackFrameSlice_ScanChainSTW. */
  uint32_t tested = 0U;
  uint32_t i;
  for (i = 0U; i < idx.count && tested < 16U; i++) {
    SafepointFrameInfo fi;
    assert(StackMapV2_Lookup(idx.pcs[i], &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.mapOffset == idx.frames[i].mapOffset);
    tested++;
  }
  assert(tested > 0U || idx.count == 0U);

  StackMapV2_Destroy(&idx);
  free(buf);
}


static void test_adversarial_regressions(void) {
#if defined(__x86_64__) || defined(_M_X64)
  uint16_t spReg = 7U;
  uint16_t fpReg = 6U;
  uint16_t csrA = 3U;  /* rbx */
  uint16_t csrB = 12U; /* r12 */
#elif defined(__aarch64__) || defined(_M_ARM64)
  uint16_t spReg = 31U;
  uint16_t fpReg = 29U;
  uint16_t csrA = 19U; /* x19 */
  uint16_t csrB = 20U; /* x20 */
#else
  uint16_t spReg = 0U;
  uint16_t fpReg = 1U;
  uint16_t csrA = 2U;
  uint16_t csrB = 3U;
#endif
  StackMapV2Index idx;
  StackMapV2Options opts;

  /* 1. [P0-1] Non-SP dwarfReg in INDIRECT (e.g. RBP / x29). */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x1000U, 32U, 1U);
    emit_sp_header(&b, 1U, 0x04U, 5U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, fpReg, -8);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, fpReg, -8);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fallbackOnUnsupportedDerived = false;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) ==
           SMV2_ERR_UNSUPPORTED_DERIVED);

    opts.fallbackOnUnsupportedDerived = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(idx.stats.unknownMapRecords == 1U);
    assert(idx.stats.derivedFallbacks == 1U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* 2. [P0-2] Unaligned INDIRECT root must never be silently dropped. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x2000U, 32U, 1U);
    emit_sp_header(&b, 2U, 0x04U, 5U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 12); /* unaligned */
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 12);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fallbackOnUnsupportedDerived = false;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) ==
           SMV2_ERR_UNSUPPORTED_DERIVED);

    opts.fallbackOnUnsupportedDerived = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(idx.stats.unknownMapRecords == 1U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* 3. [P0-2] Odd numLocs - gcStartIdx rejected / fallback. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x3000U, 32U, 1U);
    emit_sp_header(&b, 3U, 0x04U, 4U); /* 4 - 3 = 1 (odd!) */
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 8);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fallbackOnUnsupportedDerived = false;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_ERR_FORMAT);

    opts.fallbackOnUnsupportedDerived = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(idx.stats.unknownMapRecords == 1U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* 4. [P1-1 / P1-2] l2.offset = INT32_MAX must fail or mark unknown (never empty). */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x4000U, 32U, 1U);
    emit_sp_header(&b, 4U, 0x04U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, INT32_MAX);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fallbackOnUnsupportedDerived = false;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_ERR_FORMAT);

    opts.fallbackOnUnsupportedDerived = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(idx.stats.unknownMapRecords == 1U);
    assert(idx.stats.emptyMapRecords == 0U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* 5. [P1-2] >= 4096 self-rooted direct pairs must NOT hit SMV2_ERR_LIMIT. */
  {
    const uint16_t pairs = 4100U;
    const uint16_t numLocs = (uint16_t)(3U + pairs * 2U);
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x5000U, 65536U, 1U);
    emit_sp_header(&b, 5U, 0x04U, numLocs);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    for (uint16_t i = 0U; i < pairs; i++) {
      int32_t off = (int32_t)i * 8;
      emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, off);
      emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, off);
    }
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(idx.stats.derivedPairsEncoded == 0U);
    assert(idx.stats.uniquePoolEntries == 1U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* 6. [P1-3] Order-independent directRegMask vs derivedRegMask conflict. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x6000U, 32U, 1U);
    emit_sp_header(&b, 6U, 0x04U, 7U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    /* pair 0: base=csrA, derived=csrB */
    emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrA, 0);
    emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrB, 0);
    /* pair 1: csrB appears later as a direct root! */
    emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrB, 0);
    emit_loc(&b, SMV2_LOC_REGISTER, 8U, csrB, 0);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fallbackOnUnsupportedDerived = false;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) ==
           SMV2_ERR_UNSUPPORTED_DERIVED);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* 7. [P2-1] fnAddr + instrOffset wraparound rejected with SMV2_ERR_OVERFLOW. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, UINT64_MAX - 4U, 32U, 1U);
    emit_sp_header(&b, 7U, 16U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);

    assert(StackMapV2_Parse(&idx, b.data, b.size, NULL) == SMV2_ERR_OVERFLOW);
    free(b.data);
  }

  /* 8. [P2-2] sum(funcs[i].recordCount) != numRecords rejected with SMV2_ERR_FORMAT. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x8000U, 32U, 2U); /* claims 2, header says 1 */
    emit_sp_header(&b, 8U, 0x04U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);

    assert(StackMapV2_Parse(&idx, b.data, b.size, NULL) == SMV2_ERR_FORMAT);
    free(b.data);
  }

  /* 9. Non-zero LiveOut trailer padding (3 liveOuts = 12 bytes + 4 pad). */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x9000U, 32U, 1U);
    emit_sp_header(&b, 9U, 0x08U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    buf_align8(&b);
    buf_u16(&b, 0U); /* pad */
    buf_u16(&b, 3U); /* numLiveOuts = 3 */
    buf_u32(&b, 0x11223344U);
    buf_u32(&b, 0x55667788U);
    buf_u32(&b, 0x99AABBCCU);
    buf_align8(&b);

    assert(StackMapV2_Parse(&idx, b.data, b.size, NULL) == SMV2_OK);
    assert(idx.stats.uniquePcs == 1U);
    assert(idx.stats.emptyMapRecords == 1U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  printf("[PASS] test_adversarial_regressions\n");
}

static void test_p0_p1_review_fixes(void) {
#if defined(__x86_64__) || defined(_M_X64)
  uint16_t spReg = 7U;
  uint16_t fpReg = 6U;
#elif defined(__aarch64__) || defined(_M_ARM64)
  uint16_t spReg = 31U;
  uint16_t fpReg = 29U;
#else
  uint16_t spReg = 0U;
  uint16_t fpReg = 0U;
#endif
  StackMapV2Index idx;
  StackMapV2Options opts;
  SafepointFrameInfo fi;

  /* A. [P0-4a] AArch64-style returnAddrOffset + callerSpDeltaBytes writeback. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x10000U, 96U, 1U);
    emit_sp_header(&b, 1U, 0x10U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.csrHook = aarch64_writeback_csr_hook;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(StackMapV2_Lookup(0x10010U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.callerSpDeltaBytes == 96U);
    assert(fi.returnAddrOffset == 8);
    assert(fi.csrPresentMask == 1U);
    assert(fi.csrSaveOffsets[0] == 88U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* B. [P0-4a] UINT64_MAX dynamic frame sentinel: no CFI -> UNKNOWN, SP CFI -> OK. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x20000U, UINT64_MAX, 1U);
    emit_sp_header(&b, 2U, 0x20U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(StackMapV2_Lookup(0x20020U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.mapOffset == REFMAP_UNKNOWN_OFFSET);
    assert(idx.stats.unknownMapRecords == 1U);
    StackMapV2_Destroy(&idx);

    opts.csrHook = aarch64_writeback_csr_hook;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(StackMapV2_Lookup(0x20020U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.mapOffset == REFMAP_EMPTY_OFFSET);
    assert(fi.callerSpDeltaBytes == 96U);
    assert(fi.returnAddrOffset == 8);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* C. [P1-2] PIE slide stored in index and subtracted in StackMapV2_Lookup. */
  {
    const uintptr_t slide = (uintptr_t)0x555500000000ULL;
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 2U, 0U, 2U);
    emit_func(&b, 0x30000U, 64U, 1U);
    emit_func(&b, 0x31000U, 64U, 1U);
    emit_sp_header(&b, 3U, 0x10U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);
    emit_sp_header(&b, 4U, 0x20U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.pieSlide = slide;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(StackMapV2_Lookup(slide + 0x30010U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(StackMapV2_Lookup(slide + 0x31020U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(StackMapV2_Lookup(0x30010U, &fi, &idx) == SFS_LOOKUP_UNKNOWN);
    /* LookupWithSlide must NOT double-subtract idx->pieSlide. */
    assert(StackMapV2_LookupWithSlide(&idx, slide + 0x30010U, slide, &fi) ==
           SFS_LOOKUP_EXACT);
    StackMapV2_SetPieSlide(&idx, 0U);
    assert(StackMapV2_Lookup(0x30010U, &fi, &idx) == SFS_LOOKUP_EXACT);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* D. [P1-2] Fixed-frame FP-indirect -> SP-relative conversion via fpDeltaHook. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x40000U, 64U, 1U);
    emit_sp_header(&b, 5U, 0x08U, 5U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    /* [FP - 16] with fpToSpDelta=48 -> [SP + 32] */
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, fpReg, -16);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, fpReg, -16);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fpDeltaHook = fixed_fp_delta_hook;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(StackMapV2_Lookup(0x40008U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.mapOffset != REFMAP_UNKNOWN_OFFSET);
    assert(fi.mapOffset != REFMAP_EMPTY_OFFSET);
    /* Verify decoded slot offset is SP + 32. */
    uintptr_t fakeFrame[8];
    memset(fakeFrame, 0, sizeof(fakeFrame));
    fakeFrame[4] = (uintptr_t)0xCAFEBABEULL; /* offset 32 = 4 * 8 */
    VisitLog log;
    memset(&log, 0, sizeof(log));
    assert(ReferenceMap_Walk(idx.pool, idx.poolSize, fi.mapOffset,
                             (uintptr_t)fakeFrame, NULL, 0U,
                             REFMAP_WALK_SCAN_ONLY, record_slot, record_derived,
                             &log) == REFMAP_OK);
    assert(log.directStackHits == 1U);
    assert(log.lastSeenVals[0] == (uintptr_t)0xCAFEBABEULL);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* E. [P1-2] numLocs < 3 rejected or marked REFMAP_UNKNOWN_OFFSET (not empty). */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 1U, 0U, 1U);
    emit_func(&b, 0x50000U, 32U, 1U);
    emit_sp_header(&b, 6U, 0x04U, 2U); /* < 3 header locs */
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.fallbackOnUnsupportedDerived = false;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_ERR_FORMAT);

    opts.fallbackOnUnsupportedDerived = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(StackMapV2_Lookup(0x50004U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.mapOffset == REFMAP_UNKNOWN_OFFSET);
    assert(idx.stats.emptyMapRecords == 0U);
    StackMapV2_Destroy(&idx);
    free(b.data);
  }

  /* F. [P1-2] Conflicting duplicate PCs degrade to REFMAP_UNKNOWN_OFFSET;
   *    fnAddr == 0 linker-GC'd stub is skipped cleanly. */
  {
    Buf b = {NULL, 0U, 0U};
    emit_header(&b, 3U, 2U, 0U, 3U);
    emit_func(&b, 0U, 32U, 1U);       /* linker-GC'd stub */
    emit_func(&b, 0x60000U, 64U, 2U); /* conflicting duplicate PC */
    /* Stub record */
    emit_sp_header(&b, 7U, 0x04U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);
    /* Duplicate PC record 0: empty map */
    emit_sp_header(&b, 8U, 0x10U, 3U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_sp_trailer(&b);
    /* Duplicate PC record 1: SP+8 root (conflicts with empty map!) */
    emit_sp_header(&b, 9U, 0x10U, 5U);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 8);
    emit_loc(&b, SMV2_LOC_INDIRECT, 8U, spReg, 8);
    emit_sp_trailer(&b);

    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);
    assert(idx.count == 1U);
    assert(idx.stats.zeroAddrStubsSkipped == 1U);
    assert(idx.stats.duplicatePcsSkipped == 1U);
    assert(StackMapV2_Lookup(0x04U, &fi, &idx) == SFS_LOOKUP_UNKNOWN);
    assert(StackMapV2_Lookup(0x60010U, &fi, &idx) == SFS_LOOKUP_EXACT);
    assert(fi.mapOffset == REFMAP_UNKNOWN_OFFSET);
    assert(fi.callerSpDeltaBytes == 0U);
    assert(fi.returnAddrOffset == 0);
    assert(fi.csrPresentMask == 0U);
    StackMapV2_Destroy(&idx);

    opts.rejectDuplicatePcs = true;
    assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_ERR_DUPLICATE_PC);
    free(b.data);
  }

  printf("[PASS] test_p0_p1_review_fixes\n");
}



typedef struct {
  uint32_t calls;
  uintptr_t lastKey;
  bool returnBad;
} TestTransitionCtx;

static bool test_transition_hook(uintptr_t strippedPC,
                                 SafepointFrameInfo *outInfo,
                                 void *ctx) {
  TestTransitionCtx *tc = (TestTransitionCtx *)ctx;
  tc->calls++;
  tc->lastKey = strippedPC;
  if (tc->returnBad && strippedPC == (uintptr_t)0x50010U) {
    outInfo->callerSpDeltaBytes = 0U;
    outInfo->returnAddrOffset = 0;
    return true;
  }
  if (strippedPC == (uintptr_t)0x50010U) {
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 1U;
    outInfo->csrSaveOffsets[0] = 16U;
    return true;
  }
  return false;
}

static void test_c_transition_hook_adapter(void) {
  Buf b = {NULL, 0U, 0U};
  emit_header(&b, 3U, 1U, 0U, 1U);
  emit_func(&b, 0x70000U, 64U, 1U);
  emit_sp_header(&b, 100U, 0x10U, 3U);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_loc(&b, SMV2_LOC_CONSTANT, 8U, 0U, 0);
  emit_sp_trailer(&b);

  /* Default (NULL hook) returns SFS_LOOKUP_UNKNOWN */
  StackMapV2Index idx;
  memset(&idx, 0, sizeof(idx));
  assert(StackMapV2_Parse(&idx, b.data, b.size, NULL) == SMV2_OK);
  SafepointFrameInfo fi;
  assert(StackMapV2_Lookup(0x70010U, &fi, &idx) == SFS_LOOKUP_EXACT);
  assert(StackMapV2_Lookup(0x50010U, &fi, &idx) == SFS_LOOKUP_UNKNOWN);
  StackMapV2_Destroy(&idx);

  /* Wired hook resolves C transition on miss, skips on exact hit */
  TestTransitionCtx tc = {0U, 0U, false};
  StackMapV2Options opts;
  memset(&opts, 0, sizeof(opts));
  opts.allowNonPointerLocations = true;
  opts.transitionHook = test_transition_hook;
  opts.transitionHookCtx = &tc;
  assert(StackMapV2_Parse(&idx, b.data, b.size, &opts) == SMV2_OK);

  assert(StackMapV2_Lookup(0x70010U, &fi, &idx) == SFS_LOOKUP_EXACT);
  assert(tc.calls == 0U);

  assert(StackMapV2_Lookup(0x50010U, &fi, &idx) == SFS_LOOKUP_C_TRANSITION);
  assert(tc.calls == 1U);
  assert(tc.lastKey == 0x50010U);
  assert(fi.callerSpDeltaBytes == 64U);
  assert(fi.returnAddrOffset == 56);
  assert(fi.csrPresentMask == 1U);
  assert(fi.csrSaveOffsets[0] == 16U);

  /* Slide-adjusted lookup passes unslid PC to transition hook */
  assert(StackMapV2_LookupWithSlide(&idx, 0x10050010U, 0x10000000U, &fi) ==
         SFS_LOOKUP_C_TRANSITION);
  assert(tc.lastKey == 0x50010U);

  /* Unknown IP still returns SFS_LOOKUP_UNKNOWN */
  assert(StackMapV2_Lookup(0x99999U, &fi, &idx) == SFS_LOOKUP_UNKNOWN);

  /* Corrupt geometry from hook degrades to SFS_LOOKUP_UNKNOWN */
  tc.returnBad = true;
  assert(StackMapV2_Lookup(0x50010U, &fi, &idx) == SFS_LOOKUP_UNKNOWN);

  /* Empty index (count == 0) still invokes transitionHook */
  StackMapV2_Destroy(&idx);
  Buf emptyBuf = {NULL, 0U, 0U};
  emit_header(&emptyBuf, 3U, 0U, 0U, 0U);
  tc.calls = 0U;
  tc.returnBad = false;
  opts.pieSlide = 0x10000000U;
  assert(StackMapV2_Parse(&idx, emptyBuf.data, emptyBuf.size, &opts) == SMV2_OK);
  assert(idx.count == 0U);
  assert(StackMapV2_Lookup(0x10050010U, &fi, &idx) == SFS_LOOKUP_C_TRANSITION);
  assert(tc.calls == 1U && tc.lastKey == 0x50010U);
  /* key < pieSlide safely returns SFS_LOOKUP_UNKNOWN without calling hook */
  assert(StackMapV2_Lookup(0x50010U, &fi, &idx) == SFS_LOOKUP_UNKNOWN);
  assert(tc.calls == 1U);
  StackMapV2_Destroy(&idx);
  free(emptyBuf.data);

  free(b.data);
  printf("[PASS] test_c_transition_hook_adapter\n");
}

int main(int argc, char **argv) {
  test_reject_bad_inputs();
  test_empty_direct_csr_derived_and_dedup();
  test_duplicate_pcs_and_unsupported_derived();
  test_adversarial_regressions();
  test_p0_p1_review_fixes();
  test_c_transition_hook_adapter();
  if (argc > 1) {
    test_real_section_file(argv[1]);
  }
  printf("ALL StackMapV2Adapter TESTS PASSED\n");
  return 0;
}
