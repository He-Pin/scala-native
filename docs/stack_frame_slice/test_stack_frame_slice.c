/*
 * test_stack_frame_slice.c - Hard acceptance tests for ReferenceMap v2 &
 * StackFrameSlice v2.
 *
 * License: Apache-2.0
 */

#include "ReferenceMap.h"
#include "StackFrameSlice.h"

#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

#ifdef SFS_TEST_TSAN
#include <pthread.h>
#endif

typedef struct {
  int32_t locs[128];
  bool isReg[128];
  bool isNarrow[128];
  uint32_t count;
  uintptr_t sum;
} VisitCtx;

static void record_and_read_slot(void *slotPtr, int32_t loc, bool isNarrow,
                                 bool isReg, void *ctx) {
  VisitCtx *v = (VisitCtx *)ctx;
  assert(v->count < 128U);
  v->locs[v->count] = loc;
  v->isReg[v->count] = isReg;
  v->isNarrow[v->count] = isNarrow;
  if (isNarrow) {
    v->sum += (uintptr_t)SFS_LoadNarrowSlot(slotPtr);
  } else {
    v->sum += SFS_LoadPtrSlot(slotPtr);
  }
  v->count++;
}

typedef struct {
  uintptr_t baseA, baseB, baseC, baseR;
  intptr_t deltaA, deltaB, deltaR;
  uint32_t directVisits;
  uint32_t derivedObs;
} HeteroCtx;

static void hetero_reloc_slot(void *slotPtr, int32_t loc, bool isNarrow,
                              bool isReg, void *ctx) {
  (void)loc;
  (void)isReg;
  assert(!isNarrow);
  HeteroCtx *h = (HeteroCtx *)ctx;
  uintptr_t val = SFS_LoadPtrSlot(slotPtr);
  if (val == h->baseA) {
    val = (uintptr_t)((intptr_t)val + h->deltaA);
  } else if (val == h->baseB) {
    val = (uintptr_t)((intptr_t)val + h->deltaB);
  } else if (val == h->baseR) {
    val = (uintptr_t)((intptr_t)val + h->deltaR);
  }
  /* Pinned C (+0) and NULL stay unchanged. */
  SFS_StorePtrSlot(slotPtr, val);
  h->directVisits++;
}

static void hetero_derived_obs(void *derivedSlotPtr, void *baseSlotPtr,
                               int32_t derivedLoc, bool derivedIsReg,
                               int32_t baseLoc, bool baseIsReg, void *ctx) {
  (void)derivedLoc;
  (void)derivedIsReg;
  (void)baseLoc;
  (void)baseIsReg;
  HeteroCtx *h = (HeteroCtx *)ctx;
  uintptr_t d = SFS_LoadPtrSlot(derivedSlotPtr);
  uintptr_t b = SFS_LoadPtrSlot(baseSlotPtr);
  assert(d >= b);
  h->derivedObs++;
}

static void test_gate2_heterogeneous_reloc_and_normalize(void) {
  const uintptr_t objA = 0x100000U;
  const uintptr_t objSizeA = 0x48U;
  const uintptr_t objB = 0x200000U;
  const uintptr_t objC = 0x300000U; /* pinned (+0) */
  const uintptr_t objR = 0x400000U; /* CSR reg base */

  uintptr_t frame[12];
  uintptr_t regs[REFMAP_MAX_CSR_REGS];
  memset(frame, 0, sizeof(frame));
  memset(regs, 0, sizeof(regs));

  /* Slot 1 (byte 8): objA — deliberately OMITTED from raw directStackOffsets
   * to test auto-insertion by ReferenceMap_NormalizeAndEncode! */
  frame[1] = objA;
  frame[2] = objB;
  frame[3] = objC;
  frame[4] = 0U; /* NULL */
  frame[6] = objA + 13U;        /* odd interior pointer into A */
  frame[7] = objA + objSizeA;   /* one-past-the-end pointer of A */
  frame[8] = objB + 24U;        /* interior pointer into B */
  frame[9] = objR + 5U;         /* derived stack slot whose base is CSR reg 2 */
  regs[2] = objR;

  void *regAddrs[REFMAP_MAX_CSR_REGS];
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) regAddrs[r] = &regs[r];

  int32_t rawDirect[] = {16, 24, 32}; /* 8 (objA) intentionally omitted! */
  ReferenceMapRawDerived rawDerived[] = {
      {48, 8, false, 0U},  /* frame[6] -> base frame[1] (A) */
      {56, 8, false, 0U},  /* frame[7] -> base frame[1] (A) */
      {64, 16, false, 0U}, /* frame[8] -> base frame[2] (B) */
      {72, 0, true, 2U},   /* frame[9] -> base CSR reg 2 (R) */
  };
  ReferenceMapRawDesc raw = {
      .flags = 0U,
      .directStackCount = 3U,
      .directStackOffsetsBytes = rawDirect,
      .directRegMask = 0U, /* reg 2 auto-inserted by NormalizeAndEncode! */
      .derivedCount = 4U,
      .derived = rawDerived,
      .derivedRegMask = 0U,
      .derivedRegBaseIdx = NULL,
  };

  uint8_t scratch[2048];
  uint8_t table[128];
  uint32_t written = 0U;
  assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                         table, sizeof(table),
                                         &written) == REFMAP_OK);
  assert(written > 0U);

  /* SCAN_ONLY: verify ZERO byte mutation on both frame and regs. */
  uintptr_t frameSnap[12];
  uintptr_t regsSnap[REFMAP_MAX_CSR_REGS];
  memcpy(frameSnap, frame, sizeof(frame));
  memcpy(regsSnap, regs, sizeof(regs));
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  assert(ReferenceMap_WalkBounded(table, written, 0U, (uintptr_t)frame,
                                  sizeof(frame), regAddrs, REFMAP_MAX_CSR_REGS,
                                  REFMAP_WALK_SCAN_ONLY, record_and_read_slot,
                                  NULL, &vctx) == REFMAP_OK);
  assert(vctx.count == 5U); /* 4 stack direct (incl. auto-inserted A) + 1 CSR reg */
  assert(memcmp(frameSnap, frame, sizeof(frame)) == 0);
  assert(memcmp(regsSnap, regs, sizeof(regs)) == 0);

  /* RELOCATE: A +0x50000, B -0x1800, C +0, NULL, R +0x70000. */
  HeteroCtx hctx = {objA, objB, objC, objR, 0x50000, -0x1800, 0x70000, 0U, 0U};
  assert(ReferenceMap_WalkBounded(table, written, 0U, (uintptr_t)frame,
                                  sizeof(frame), regAddrs, REFMAP_MAX_CSR_REGS,
                                  REFMAP_WALK_RELOCATE, hetero_reloc_slot,
                                  hetero_derived_obs, &hctx) == REFMAP_OK);
  assert(hctx.directVisits == 5U);
  assert(hctx.derivedObs == 4U);
  assert(frame[1] == objA + 0x50000U);
  assert(frame[2] == objB - 0x1800U);
  assert(frame[3] == objC);
  assert(frame[4] == 0U);
  assert(frame[6] == objA + 0x50000U + 13U);
  assert(frame[7] == objA + 0x50000U + objSizeA);
  assert(frame[8] == objB - 0x1800U + 24U);
  assert(regs[2] == objR + 0x70000U);
  assert(frame[9] == objR + 0x70000U + 5U);
}

static void test_gate3_dos_canonicality_and_transactional(void) {
  uint8_t buf[64];
  uint32_t w = 99U;

  /* 1. Offset 0 valid, sentinels work. */
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_EMPTY_OFFSET, 0U, NULL, 0U,
                           REFMAP_WALK_SCAN_ONLY, record_and_read_slot, NULL,
                           &vctx) == REFMAP_OK);
  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_UNKNOWN_OFFSET, 0U, NULL, 0U,
                           REFMAP_WALK_SCAN_ONLY, record_and_read_slot, NULL,
                           &vctx) == REFMAP_ERR_UNKNOWN_IP);
  assert(vctx.count == 0U);

  /* 2. 9-byte DoS: countMinus1 = 536870911 (0x1FFFFFFF). */
  uint8_t dos9[9] = {0x00, 0x01, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x01, 0x00};
  assert(ReferenceMap_Walk(dos9, sizeof(dos9), 0U, (uintptr_t)0x10000U, NULL,
                           0U, REFMAP_WALK_SCAN_ONLY, record_and_read_slot,
                           NULL, &vctx) == REFMAP_ERR_LIMIT);
  assert(vctx.count == 0U);

  /* 3. countMinus1 = 0xFFFFFFFFU wraparound -> REFMAP_ERR_LIMIT. */
  uint8_t wrap[8] = {0x00, 0x01, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F};
  assert(ReferenceMap_Walk(wrap, sizeof(wrap), 0U, (uintptr_t)0x10000U, NULL,
                           0U, REFMAP_WALK_SCAN_ONLY, record_and_read_slot,
                           NULL, &vctx) == REFMAP_ERR_LIMIT);
  assert(vctx.count == 0U);

  /* 4. Overlong non-canonical varint [0x81, 0x00]. */
  uint8_t overlong[4] = {0x00, 0x81, 0x00, 0x00};
  assert(ReferenceMap_Walk(overlong, sizeof(overlong), 0U, (uintptr_t)0x10000U,
                           NULL, 0U, REFMAP_WALK_SCAN_ONLY,
                           record_and_read_slot, NULL, &vctx) == REFMAP_ERR_FORMAT);

  /* 5. D ∩ V != ∅ rejected with REFMAP_ERR_DISJOINT. */
  ReferenceMapRun run = {0, 0U, 2U}; /* slots 0, 1 */
  ReferenceMapDerivedStack ds = {1, 0U}; /* slot 1 overlaps direct! */
  ReferenceMapDesc badDisjoint = {REFMAP_FLAG_HAS_DERIVED, 1U, &run, 0U, 1U, &ds, 0U, NULL};
  w = 99U;
  assert(ReferenceMap_Encode(&badDisjoint, buf, sizeof(buf), &w) == REFMAP_ERR_DISJOINT);
  assert(w == 0U);

  /* 6. baseDirectIdx >= |D| rejected with REFMAP_ERR_BOUNDS. */
  ReferenceMapDerivedStack dsOob = {3, 2U}; /* |D| = 2, idx 2 OOB */
  ReferenceMapDesc badIdx = {REFMAP_FLAG_HAS_DERIVED, 1U, &run, 0U, 1U, &dsOob, 0U, NULL};
  w = 99U;
  assert(ReferenceMap_Encode(&badIdx, buf, sizeof(buf), &w) == REFMAP_ERR_BOUNDS);
  assert(w == 0U);

  /* 7. Misaligned frameBase -> REFMAP_ERR_ALIGNMENT. */
  ReferenceMapDesc okDesc = {0U, 1U, &run, 0U, 0U, NULL, 0U, NULL};
  assert(ReferenceMap_Encode(&okDesc, buf, sizeof(buf), &w) == REFMAP_OK);
  assert(ReferenceMap_Walk(buf, w, 0U, (uintptr_t)0x10002U, NULL, 0U,
                           REFMAP_WALK_SCAN_ONLY, record_and_read_slot, NULL,
                           &vctx) == REFMAP_ERR_ALIGNMENT);

  /* 8. NARROW_SLOTS cannot coexist with HAS_REG_ROOTS or HAS_DERIVED. */
  ReferenceMapDesc badNarrow = {REFMAP_FLAG_NARROW_SLOTS | REFMAP_FLAG_HAS_REG_ROOTS,
                                1U, &run, 1U, 0U, NULL, 0U, NULL};
  assert(ReferenceMap_Encode(&badNarrow, buf, sizeof(buf), &w) == REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 9. Transactional zero-mutation on mid-stream error (truncated derived). */
  uintptr_t frame[4] = {0xAAA1U, 0xBBB2U, 0xCCC3U, 0xDDD4U};
  uintptr_t frameCopy[4];
  memcpy(frameCopy, frame, sizeof(frame));
  uint8_t badMid[6] = {REFMAP_FLAG_HAS_DERIVED, 0x01, 0x00, 0x01, 0x01, 0x00};
  assert(ReferenceMap_WalkBounded(badMid, sizeof(badMid), 0U, (uintptr_t)frame,
                                  sizeof(frame), NULL, 0U, REFMAP_WALK_RELOCATE,
                                  record_and_read_slot, NULL, &vctx) != REFMAP_OK);
  assert(memcmp(frame, frameCopy, sizeof(frame)) == 0);
}

typedef struct {
  uint32_t frame0Off;
  uint32_t frame1Off;
  uint32_t fallbackCalls;
  bool forceLoop;
} MultiFrameCtx;

static StackFrameLookupStatus multi_lookup(uintptr_t strippedIP,
                                           SafepointFrameInfo *outInfo,
                                           void *ctx) {
  const MultiFrameCtx *mc = (const MultiFrameCtx *)ctx;
  if (strippedIP == (uintptr_t)0x1000U) {
    outInfo->mapOffset = mc->frame0Off;
    outInfo->frameSizeBytes = 32U;
    outInfo->callerSpDeltaBytes = mc->forceLoop ? 0U : 32U;
    outInfo->callerReturnIP = (uintptr_t)0x2000U;
    return SFS_LOOKUP_EXACT;
  }
  if (strippedIP == (uintptr_t)0x2000U) {
    outInfo->mapOffset = mc->frame1Off;
    outInfo->frameSizeBytes = 32U;
    outInfo->callerSpDeltaBytes = 32U;
    outInfo->callerReturnIP = (uintptr_t)0x9999U; /* tail C frame */
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static int multi_fallback(uintptr_t curSp, uint32_t remainingBytes,
                          uintptr_t curIP, void *ctx) {
  (void)curSp;
  (void)remainingBytes;
  assert(curIP == (uintptr_t)0x9999U);
  MultiFrameCtx *mc = (MultiFrameCtx *)ctx;
  mc->fallbackCalls++;
  return REFMAP_OK;
}

static void test_gate4_multiframe_and_antiloop(void) {
  uint8_t table[64];
  uint32_t pos = 0U, w = 0U;
  ReferenceMapRun r0 = {0, 0U, 1U};
  ReferenceMapDesc d0 = {0U, 1U, &r0, 0U, 0U, NULL, 0U, NULL};
  uint32_t off0 = pos;
  assert(ReferenceMap_Encode(&d0, table + pos, sizeof(table) - pos, &w) == REFMAP_OK);
  pos += w;

  ReferenceMapRun r1 = {1, 0U, 1U};
  ReferenceMapDesc d1 = {0U, 1U, &r1, 0U, 0U, NULL, 0U, NULL};
  uint32_t off1 = pos;
  assert(ReferenceMap_Encode(&d1, table + pos, sizeof(table) - pos, &w) == REFMAP_OK);
  pos += w;

  /* 3 frames x 32 bytes = 96 bytes payload. */
  uintptr_t payload[12];
  memset(payload, 0, sizeof(payload));
  payload[0] = 0x1111U; /* frame 0 slot 0 */
  payload[5] = 0x2222U; /* frame 1 slot 1 */

  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)payload, sizeof(payload),
                       SFS_FLAG_INLINE_PAYLOAD, NULL);
  StackFrameSlice_Publish(&slice, (uintptr_t)0x1000U, true, NULL, NULL);

  MultiFrameCtx mc = {off0, off1, 0U, false};
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  uint32_t walked = 0U;
  assert(StackFrameSlice_WalkChainSTW(&slice, table, pos, multi_lookup, &mc,
                                      multi_fallback, &mc,
                                      REFMAP_WALK_SCAN_ONLY,
                                      record_and_read_slot, NULL, &vctx,
                                      &walked) == REFMAP_OK);
  assert(walked == 3U); /* 2 managed + 1 conservative C tail */
  assert(mc.fallbackCalls == 1U);
  assert(vctx.count == 2U);
  assert(vctx.sum == 0x3333U);

  /* Corrupt callerSpDeltaBytes == 0 -> SFS_ERR_LOOP. */
  mc.forceLoop = true;
  assert(StackFrameSlice_WalkChainSTW(&slice, table, pos, multi_lookup, &mc,
                                      multi_fallback, &mc,
                                      REFMAP_WALK_SCAN_ONLY,
                                      record_and_read_slot, NULL, &vctx,
                                      &walked) == SFS_ERR_LOOP);
}

#ifdef SFS_TEST_TSAN
typedef struct {
  StackFrameSlice slice;
  StackFrameSlice immSlice;
  uintptr_t payload[8];
  uint8_t table[64];
  uint32_t tableSize;
  uint32_t immWalks;
  volatile uint32_t doneMutators;
} TsanCtx;

static StackFrameLookupStatus tsan_lookup(uintptr_t ip,
                                          SafepointFrameInfo *outInfo,
                                          void *ctx) {
  (void)ctx;
  if (ip == (uintptr_t)0x4242U) {
    outInfo->mapOffset = 0U;
    outInfo->frameSizeBytes = 64U;
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->callerReturnIP = 0U;
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static void tsan_read_slot(void *slotPtr, int32_t loc, bool isNarrow,
                           bool isReg, void *ctx) {
  (void)loc;
  (void)isNarrow;
  (void)isReg;
  (void)ctx;
  uintptr_t v = SFS_LoadPtrSlot(slotPtr);
  assert(v == 0xA000U || v == 0xB000U || v == 0x0U);
}

static void *tsan_mutator(void *arg) {
  TsanCtx *tc = (TsanCtx *)arg;
  for (int i = 0; i < 15000; ++i) {
    StackFrameSlice_BeginModify(&tc->slice);
    SFS_StorePtrSlot(&tc->payload[0], 0xA000U);
    SFS_StorePtrSlot(&tc->payload[1], 0xB000U);
    StackFrameSlice_Publish(&tc->slice, (uintptr_t)0x4242U, true, NULL, NULL);
    (void)StackFrameSlice_ConsumeDirty(&tc->slice);
  }
  __atomic_fetch_add(&tc->doneMutators, 1U, __ATOMIC_RELEASE);
  return NULL;
}

static void *tsan_gc_thread(void *arg) {
  TsanCtx *tc = (TsanCtx *)arg;
  while (SFS_LOAD_ACQUIRE(&tc->doneMutators) < 4U) {
    if (StackFrameSlice_ShouldWalk(&tc->immSlice)) {
      __atomic_fetch_add(&tc->immWalks, 1U, __ATOMIC_RELAXED);
    }
    uint32_t walked = 0U;
    int rc = StackFrameSlice_WalkChainConcurrent(
        &tc->slice, tc->table, tc->tableSize, tsan_lookup, NULL, NULL, NULL,
        REFMAP_WALK_SCAN_ONLY, tsan_read_slot, NULL, NULL, &walked);
    assert(rc == REFMAP_OK || rc == SFS_ERR_BUSY);
  }
  return NULL;
}

static void test_gate5_tsan_stress(void) {
  TsanCtx tc;
  memset(&tc, 0, sizeof(tc));
  ReferenceMapRun run = {0, 0U, 2U};
  ReferenceMapDesc desc = {0U, 1U, &run, 0U, 0U, NULL, 0U, NULL};
  assert(ReferenceMap_Encode(&desc, tc.table, sizeof(tc.table),
                             &tc.tableSize) == REFMAP_OK);
  tc.payload[0] = 0xA000U;
  tc.payload[1] = 0xB000U;
  StackFrameSlice_Init(&tc.slice, (uintptr_t)tc.payload, sizeof(tc.payload),
                       0U, NULL);
  StackFrameSlice_Publish(&tc.slice, (uintptr_t)0x4242U, true, NULL, NULL);
  StackFrameSlice_Init(&tc.immSlice, (uintptr_t)tc.payload, sizeof(tc.payload),
                       SFS_FLAG_IMMUTABLE, NULL);
  StackFrameSlice_Publish(&tc.immSlice, (uintptr_t)0x4242U, true, NULL, NULL);

  pthread_t mut[4], gc[4];
  for (int i = 0; i < 4; ++i) {
    assert(pthread_create(&mut[i], NULL, tsan_mutator, &tc) == 0);
    assert(pthread_create(&gc[i], NULL, tsan_gc_thread, &tc) == 0);
  }
  for (int i = 0; i < 4; ++i) {
    pthread_join(mut[i], NULL);
    pthread_join(gc[i], NULL);
  }
  assert(tc.immWalks == 0U);
}
#endif

int main(void) {
  test_gate2_heterogeneous_reloc_and_normalize();
  test_gate3_dos_canonicality_and_transactional();
  test_gate4_multiframe_and_antiloop();
#ifdef SFS_TEST_TSAN
  test_gate5_tsan_stress();
#endif
  printf("ALL StackFrameSlice v2 & ReferenceMap v2 tests PASSED\n");
  return 0;
}
