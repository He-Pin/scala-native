/*
 * test_stack_frame_slice.c - Round 2 adversarial & concurrency tests for
 * ReferenceMap v2 & StackFrameSlice v2.
 *
 * SPDX-License-Identifier: Apache-2.0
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
  if (v->count < 128U) {
    v->locs[v->count] = loc;
    v->isReg[v->count] = isReg;
    v->isNarrow[v->count] = isNarrow;
  }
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
  assert(SFS_LoadPtrSlot(derivedSlotPtr) >= SFS_LoadPtrSlot(baseSlotPtr));
  h->derivedObs++;
}

static void test_hetero_self_root_and_derived_reg(void) {
  const uintptr_t objA = 0x100000U;
  const uintptr_t objSizeA = 0x48U;
  const uintptr_t objB = 0x200000U;
  const uintptr_t objC = 0x300000U;
  const uintptr_t objR = 0x400000U;

  uintptr_t frame[12];
  uintptr_t regs[REFMAP_MAX_CSR_REGS];
  memset(frame, 0, sizeof(frame));
  memset(regs, 0, sizeof(regs));

  frame[1] = objA;              /* byte 8: auto-inserted */
  frame[2] = objB;              /* byte 16 */
  frame[3] = objC;              /* byte 24 (pinned) */
  frame[4] = 0U;                /* byte 32 (NULL) */
  frame[6] = objA + 13U;        /* byte 48: odd interior into A */
  frame[7] = objA + objSizeA;   /* byte 56: one-past-the-end of A */
  frame[8] = objB + 24U;        /* byte 64: interior into B */
  frame[9] = objR + 5U;         /* byte 72: stack derived from reg 2 */
  regs[2] = objR;               /* CSR reg 2 base */
  regs[5] = objA + 31U;         /* CSR reg 5 derived from stack base A */

  void *regAddrs[REFMAP_MAX_CSR_REGS];
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) regAddrs[r] = &regs[r];

  int32_t rawDirect[] = {16, 24, 32};
  ReferenceMapRawDerived rawDerived[] = {
      {false, 0U, 48, false, 0U, 8},   /* frame[6] -> A */
      {false, 0U, 56, false, 0U, 8},   /* frame[7] -> A */
      {false, 0U, 56, false, 0U, 8},   /* duplicate pair -> deduped! */
      {false, 0U, 64, false, 0U, 16},  /* frame[8] -> B */
      {false, 0U, 72, true,  2U, 0},   /* frame[9] -> CSR reg 2 */
      {true,  5U, 0,  false, 0U, 8},   /* CSR reg 5 -> A (derivedRegMask != 0!) */
      {false, 0U, 24, false, 0U, 24},  /* self-root stack pair -> folded into D */
      {true,  2U, 0,  true,  2U, 0},   /* self-root reg pair -> folded into D */
  };
  ReferenceMapRawDesc raw = {0U, 3U, rawDirect, 0U, 8U, rawDerived};

  uint8_t scratch[REFMAP_SCRATCH_BYTES(3U, 8U)];
  uint8_t table[128];
  uint32_t written = 0U;
  assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, (uint32_t)sizeof(scratch),
                                         table, (uint32_t)sizeof(table),
                                         &written) == REFMAP_OK);

  uintptr_t frameSnap[12], regsSnap[REFMAP_MAX_CSR_REGS];
  memcpy(frameSnap, frame, sizeof(frame));
  memcpy(regsSnap, regs, sizeof(regs));
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  assert(ReferenceMap_WalkBounded(table, written, 0U, (uintptr_t)frame,
                                  (uint32_t)sizeof(frame), regAddrs,
                                  REFMAP_MAX_CSR_REGS, REFMAP_WALK_SCAN_ONLY,
                                  record_and_read_slot, NULL, &vctx) == REFMAP_OK);
  assert(vctx.count == 5U);
  assert(memcmp(frameSnap, frame, sizeof(frame)) == 0);
  assert(memcmp(regsSnap, regs, sizeof(regs)) == 0);

  HeteroCtx hctx = {objA, objB, objC, objR, 0x50000, -0x1800, 0x70000, 0U, 0U};
  assert(ReferenceMap_WalkBounded(table, written, 0U, (uintptr_t)frame,
                                  (uint32_t)sizeof(frame), regAddrs,
                                  REFMAP_MAX_CSR_REGS, REFMAP_WALK_RELOCATE,
                                  hetero_reloc_slot, hetero_derived_obs,
                                  &hctx) == REFMAP_OK);
  assert(hctx.directVisits == 5U);
  assert(hctx.derivedObs == 5U); /* 4 unique stack + 1 reg derived */
  assert(frame[1] == objA + 0x50000U);
  assert(frame[2] == objB - 0x1800U);
  assert(frame[3] == objC);
  assert(frame[4] == 0U);
  assert(frame[6] == objA + 0x50000U + 13U);
  assert(frame[7] == objA + 0x50000U + objSizeA);
  assert(frame[8] == objB - 0x1800U + 24U);
  assert(regs[2] == objR + 0x70000U);
  assert(frame[9] == objR + 0x70000U + 5U);
  assert(regs[5] == objA + 0x50000U + 31U);

  /* Zero-scratch reg-only NormalizeAndEncode. */
  ReferenceMapRawDesc regOnly = {0U, 0U, NULL, (1U << 3), 0U, NULL};
  assert(ReferenceMap_NormalizeAndEncode(&regOnly, NULL, 0U, table,
                                         (uint32_t)sizeof(table),
                                         &written) == REFMAP_OK);
  assert(written > 0U);
}

static void narrow_reloc_slot(void *slotPtr, int32_t loc, bool isNarrow,
                              bool isReg, void *ctx) {
  (void)loc;
  assert(isNarrow && !isReg);
  uint32_t v = SFS_LoadNarrowSlot(slotPtr);
  if (v != 0U) {
    SFS_StoreNarrowSlot(slotPtr, v + 0x100U);
  }
  (*(uint32_t *)ctx)++;
}

static void test_narrow_slots_positive(void) {
  uint32_t slots[8] = {0U, 0x10U, 0x20U, 0U, 0x30U, 0U, 0U, 0U};
  ReferenceMapRun runs[] = {
      {1, 0U, 2U}, /* byte 4, 8 */
      {0, 0U, 1U}, /* wait: gap=1 slot -> use gapMinus1=0 */
  };
  runs[1].gapMinus1 = 0U; /* skips slot 3 -> slot 4 (byte 16) */
  ReferenceMapDesc desc = {REFMAP_FLAG_NARROW_SLOTS, 2U, runs, 0U, 0U, NULL, 0U, NULL};
  uint8_t table[32];
  uint32_t w = 0U;
  assert(ReferenceMap_Encode(&desc, table, (uint32_t)sizeof(table), &w) == REFMAP_OK);
  uint32_t visited = 0U;
  assert(ReferenceMap_WalkBounded(table, w, 0U, (uintptr_t)slots,
                                  (uint32_t)sizeof(slots), NULL, 0U,
                                  REFMAP_WALK_RELOCATE, narrow_reloc_slot, NULL,
                                  &visited) == REFMAP_OK);
  assert(visited == 3U);
  assert(slots[1] == 0x110U && slots[2] == 0x120U && slots[4] == 0x130U);
}

static void add_0x2000_slot(void *slotPtr, int32_t loc, bool isNarrow,
                            bool isReg, void *ctx) {
  (void)loc; (void)isNarrow; (void)isReg; (void)ctx;
  uintptr_t v = SFS_LoadPtrSlot(slotPtr);
  SFS_StorePtrSlot(slotPtr, v + 0x2000U);
}

static void test_streaming_fallback_gt64_roots(void) {
  uintptr_t frame[80];
  for (int i = 0; i < 80; ++i) frame[i] = 0x10000U + (uintptr_t)i * 0x100U;
  /* Derived slot 76 points to base slot 70 (> 64 direct cache cap!). */
  frame[76] = frame[70] + 19U;
  ReferenceMapRun run = {0, 0U, 72U};
  ReferenceMapDerivedStack ds = {76, 70U};
  ReferenceMapDesc desc = {REFMAP_FLAG_HAS_DERIVED, 1U, &run, 0U, 1U, &ds, 0U, NULL};
  uint8_t table[64];
  uint32_t w = 0U;
  assert(ReferenceMap_Encode(&desc, table, (uint32_t)sizeof(table), &w) == REFMAP_OK);
  uintptr_t expectedDerived = frame[70] + 0x2000U + 19U;
  assert(ReferenceMap_WalkBounded(table, w, 0U, (uintptr_t)frame,
                                  (uint32_t)sizeof(frame), NULL, 0U,
                                  REFMAP_WALK_RELOCATE, add_0x2000_slot, NULL,
                                  NULL) == REFMAP_OK);
  assert(frame[76] == expectedDerived);
}

static uint32_t g_wbCalls = 0U;
static void test_wb_cb(void *sliceObj, void *parentSliceObj, void *ctx) {
  (void)sliceObj; (void)parentSliceObj; (void)ctx;
  g_wbCalls++;
}

static void test_memcpy_move_and_write_barrier(void) {
  uint8_t inlineBuf[sizeof(StackFrameSlice) + 64U];
  memset(inlineBuf, 0, sizeof(inlineBuf));
  StackFrameSlice *inSlice = (StackFrameSlice *)inlineBuf;
  uintptr_t inPayload = (uintptr_t)(inlineBuf + sizeof(StackFrameSlice));
  StackFrameSlice_Init(inSlice, inPayload, 64U, SFS_FLAG_INLINE_PAYLOAD, NULL);
  /* Move header + inline payload together via memcpy! */
  uint8_t movedBuf[sizeof(StackFrameSlice) + 64U];
  memcpy(movedBuf, inlineBuf, sizeof(inlineBuf));
  StackFrameSlice *movedIn = (StackFrameSlice *)movedBuf;
  assert(StackFrameSlice_PayloadBase(movedIn) ==
         (uintptr_t)(movedBuf + sizeof(StackFrameSlice)));

  /* External payload (!INLINE_PAYLOAD) keeps absolute address after memcpy. */
  uintptr_t extFrame[8];
  StackFrameSlice extSlice;
  StackFrameSlice_Init(&extSlice, (uintptr_t)extFrame, (uint32_t)sizeof(extFrame),
                       0U, NULL);
  StackFrameSlice movedExt;
  memcpy(&movedExt, &extSlice, sizeof(extSlice));
  assert(StackFrameSlice_PayloadBase(&movedExt) == (uintptr_t)extFrame);

  /* Write barrier fires even when parentSliceObj == NULL; skipped for IMMUTABLE. */
  g_wbCalls = 0U;
  StackFrameSlice_Publish(&extSlice, (uintptr_t)0x1000U, true, test_wb_cb, NULL);
  assert(g_wbCalls == 1U);

  StackFrameSlice immSlice;
  StackFrameSlice_Init(&immSlice, (uintptr_t)extFrame, (uint32_t)sizeof(extFrame),
                       SFS_FLAG_IMMUTABLE, NULL);
  StackFrameSlice_Publish(&immSlice, (uintptr_t)0x1000U, true, test_wb_cb, NULL);
  assert(g_wbCalls == 1U);
  assert(!StackFrameSlice_ShouldWalk(&immSlice));
}

typedef struct {
  uint32_t recOff;
} RecLookupCtx;

static StackFrameLookupStatus recursive_lookup(uintptr_t strippedIP,
                                               SafepointFrameInfo *outInfo,
                                               void *ctx) {
  const RecLookupCtx *rc = (const RecLookupCtx *)ctx;
  if (strippedIP == (uintptr_t)0x5000U) {
    outInfo->mapOffset = rc->recOff;
    outInfo->frameSizeBytes = 32U;
    outInfo->callerSpDeltaBytes = 32U;
    outInfo->returnAddrOffset = 16; /* slot 2 in oldSp */
    outInfo->csrPresentMask = (1U << 3);
    outInfo->csrSaveOffsets[3] = 24U; /* slot 3 in oldSp */
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static void test_recursive_identical_ip_and_csr_chain(void) {
  /* Direct stack slot 0 + CSR reg 3 in every frame. */
  ReferenceMapRun run = {0, 0U, 1U};
  ReferenceMapDesc desc = {REFMAP_FLAG_HAS_REG_ROOTS, 1U, &run, (1U << 3),
                           0U, NULL, 0U, NULL};
  uint8_t table[32];
  uint32_t w = 0U;
  assert(ReferenceMap_Encode(&desc, table, (uint32_t)sizeof(table), &w) == REFMAP_OK);

  /* 3 recursive frames x 32 bytes (4 ptr slots each) = 96 bytes. */
  uintptr_t payload[12];
  memset(payload, 0, sizeof(payload));
  /* Frame 0 */
  payload[0] = 0x1000U;
  payload[2] = 0x5000U; /* returnAddr -> frame 1 */
  payload[3] = 0x1100U; /* saved CSR reg 3 for frame 1 */
  /* Frame 1 */
  payload[4] = 0x2000U;
  payload[6] = 0x5000U; /* returnAddr -> frame 2 */
  payload[7] = 0x2200U; /* saved CSR reg 3 for frame 2 */
  /* Frame 2 (bottom) */
  payload[8] = 0x3000U;

  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                       0U, NULL);
  slice.topCsrValidMask = (uint16_t)(1U << 3);
  slice.topRegSaveSlots[3] = 0x0100U;
  StackFrameSlice_Publish(&slice, (uintptr_t)0x5000U, false, NULL, NULL);

  RecLookupCtx rctx = {0U};
  uint32_t walked = 0U;
  assert(StackFrameSlice_RelocateChainSTW(&slice, table, w, recursive_lookup,
                                          &rctx, NULL, NULL, add_0x2000_slot,
                                          NULL, NULL, &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(slice.topRegSaveSlots[3] == 0x2100U);
  assert(payload[0] == 0x3000U && payload[3] == 0x3100U);
  assert(payload[4] == 0x4000U && payload[7] == 0x4200U);
  assert(payload[8] == 0x5000U);

  /* Unresolved CSR register returns REFMAP_ERR_UNRESOLVED_REG. */
  slice.topCsrValidMask = 0U;
  assert(StackFrameSlice_ScanChainSTW(&slice, table, w, recursive_lookup,
                                      &rctx, NULL, NULL, NULL, NULL, NULL,
                                      &walked) == REFMAP_ERR_UNRESOLVED_REG);
}

static void test_dos_and_transactional(void) {
  uint8_t buf[64];
  uint32_t w = 99U;
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_EMPTY_OFFSET, 0U, NULL, 0U,
                           REFMAP_WALK_SCAN_ONLY, record_and_read_slot, NULL,
                           &vctx) == REFMAP_OK);
  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_UNKNOWN_OFFSET, 0U, NULL, 0U,
                           REFMAP_WALK_SCAN_ONLY, record_and_read_slot, NULL,
                           &vctx) == REFMAP_ERR_UNKNOWN_IP);
  uint8_t dos9[9] = {0x00, 0x01, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x01, 0x00};
  assert(ReferenceMap_Walk(dos9, sizeof(dos9), 0U, (uintptr_t)0x10000U, NULL,
                           0U, REFMAP_WALK_SCAN_ONLY, record_and_read_slot,
                           NULL, &vctx) == REFMAP_ERR_LIMIT);
  uint8_t overlong[4] = {0x00, 0x81, 0x00, 0x00};
  assert(ReferenceMap_Walk(overlong, sizeof(overlong), 0U, (uintptr_t)0x10000U,
                           NULL, 0U, REFMAP_WALK_SCAN_ONLY,
                           record_and_read_slot, NULL, &vctx) == REFMAP_ERR_FORMAT);
  ReferenceMapRun run = {0, 0U, 2U};
  ReferenceMapDerivedStack ds = {1, 0U};
  ReferenceMapDesc badD = {REFMAP_FLAG_HAS_DERIVED, 1U, &run, 0U, 1U, &ds, 0U, NULL};
  assert(ReferenceMap_Encode(&badD, buf, (uint32_t)sizeof(buf), &w) == REFMAP_ERR_DISJOINT);
  assert(w == 0U);
  uintptr_t frame[4] = {0xAAA1U, 0xBBB2U, 0xCCC3U, 0xDDD4U};
  uintptr_t snap[4];
  memcpy(snap, frame, sizeof(frame));
  uint8_t badMid[6] = {REFMAP_FLAG_HAS_DERIVED, 0x01, 0x00, 0x01, 0x01, 0x00};
  assert(ReferenceMap_WalkBounded(badMid, sizeof(badMid), 0U, (uintptr_t)frame,
                                  (uint32_t)sizeof(frame), NULL, 0U,
                                  REFMAP_WALK_RELOCATE, record_and_read_slot,
                                  NULL, &vctx) != REFMAP_OK);
  assert(memcmp(frame, snap, sizeof(frame)) == 0);
}

#ifdef SFS_TEST_TSAN
typedef struct {
  StackFrameSlice slice;
  StackFrameSlice immSlice;
  uintptr_t payload[8];
  uint8_t table[64];
  uint32_t off1, off2;
  uint32_t tableSize;
  uint32_t immWalks;
  volatile uint32_t activeWalkers;
  volatile uint32_t doneMutators;
} TsanCtx;

static StackFrameLookupStatus tsan_lookup(uintptr_t ip,
                                          SafepointFrameInfo *outInfo,
                                          void *ctx) {
  const TsanCtx *tc = (const TsanCtx *)ctx;
  if (ip == (uintptr_t)0x1111U) {
    outInfo->mapOffset = tc->off1;
    outInfo->frameSizeBytes = 64U;
    outInfo->callerSpDeltaBytes = 64U;
    return SFS_LOOKUP_EXACT;
  }
  if (ip == (uintptr_t)0x2222U) {
    outInfo->mapOffset = tc->off2;
    outInfo->frameSizeBytes = 64U;
    outInfo->callerSpDeltaBytes = 64U;
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static void tsan_reloc_slot(void *slotPtr, int32_t loc, bool isNarrow,
                            bool isReg, void *ctx) {
  (void)loc; (void)isNarrow; (void)isReg;
  TsanCtx *tc = (TsanCtx *)ctx;
  uint32_t active = __atomic_fetch_add(&tc->activeWalkers, 1U, __ATOMIC_ACQ_REL);
  assert(active == 0U);
  uintptr_t v = SFS_LoadPtrSlot(slotPtr);
  /* Distinct non-torn tags: 0x1000+ or 0x2000+. */
  assert((v & ~(uintptr_t)0xFFFFFU) == 0x100000U ||
         (v & ~(uintptr_t)0xFFFFFU) == 0x200000U);
  SFS_StorePtrSlot(slotPtr, v);
  __atomic_fetch_sub(&tc->activeWalkers, 1U, __ATOMIC_ACQ_REL);
}

static void *tsan_mutator(void *arg) {
  TsanCtx *tc = (TsanCtx *)arg;
  for (int i = 0; i < 15000; ++i) {
    StackFrameSlice_BeginModify(&tc->slice);
    if ((i & 1) == 0) {
      SFS_StorePtrSlot(&tc->payload[0], 0x100000U | (uintptr_t)(i & 0xFF));
      SFS_StorePtrSlot(&tc->payload[1], 0x100000U | (uintptr_t)(i & 0xFF));
      StackFrameSlice_CommitModified(&tc->slice, (uintptr_t)0x1111U, true, NULL, NULL);
    } else {
      SFS_StorePtrSlot(&tc->payload[2], 0x200000U | (uintptr_t)(i & 0xFF));
      SFS_StorePtrSlot(&tc->payload[3], 0x200000U | (uintptr_t)(i & 0xFF));
      StackFrameSlice_CommitModified(&tc->slice, (uintptr_t)0x2222U, true, NULL, NULL);
    }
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
        &tc->slice, tc->table, tc->tableSize, tsan_lookup, tc, NULL, NULL,
        REFMAP_WALK_RELOCATE, tsan_reloc_slot, NULL, tc, &walked);
    assert(rc == REFMAP_OK || rc == SFS_ERR_BUSY);
  }
  return NULL;
}


typedef struct {
  StackFrameSlice slice;
  volatile uint32_t go;
  volatile uint32_t stop;
  uintptr_t winnerIP;
  uintptr_t loserIP;
} PubRaceCtx;

static void *pub_race_thread_a(void *arg) {
  PubRaceCtx *pc = (PubRaceCtx *)arg;
  while (!SFS_LOAD_ACQUIRE(&pc->go)) {}
  StackFrameSlice_Publish(&pc->slice, pc->loserIP, true, NULL, NULL);
  return NULL;
}

static void *pub_race_thread_b(void *arg) {
  PubRaceCtx *pc = (PubRaceCtx *)arg;
  while (!SFS_LOAD_ACQUIRE(&pc->go)) {}
  StackFrameSlice_Publish(&pc->slice, pc->winnerIP, true, NULL, NULL);
  return NULL;
}

static void *pub_race_observer(void *arg) {
  PubRaceCtx *pc = (PubRaceCtx *)arg;
  while (!SFS_LOAD_ACQUIRE(&pc->stop)) {
    uint32_t f = (uint32_t)SFS_LOAD_ACQUIRE(&pc->slice.flags);
    if ((f & SFS_STATE_MASK) == SFS_STATE_PUBLISHED) {
      uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&pc->slice.ip);
      assert(ip != (uintptr_t)0U);
      assert(ip == pc->winnerIP || ip == pc->loserIP);
    }
  }
  return NULL;
}

static void *pub_race_commit_owner(void *arg) {
  PubRaceCtx *pc = (PubRaceCtx *)arg;
  while (!SFS_LOAD_ACQUIRE(&pc->go)) {}
  StackFrameSlice_CommitModified(&pc->slice, pc->winnerIP, true, NULL, NULL);
  return NULL;
}

static void test_racing_publish_never_corrupts_ip(void) {
  uintptr_t payload[4] = {0U, 0U, 0U, 0U};
  /* Test both Publish(0xAAAA) vs Publish(0xBBBB) and Publish(0) vs Publish(0xBBBB). */
  uintptr_t loserIPs[2] = {(uintptr_t)0xAAAAU, (uintptr_t)0U};
  for (int mode = 0; mode < 2; ++mode) {
    for (int it = 0; it < 2000; ++it) {
      PubRaceCtx pc;
      memset(&pc, 0, sizeof(pc));
      pc.loserIP = loserIPs[mode];
      pc.winnerIP = (uintptr_t)0xBBBBU;
      StackFrameSlice_Init(&pc.slice, (uintptr_t)payload,
                           (uint32_t)sizeof(payload), 0U, NULL);
      pthread_t ta, tb, to;
      assert(pthread_create(&to, NULL, pub_race_observer, &pc) == 0);
      assert(pthread_create(&ta, NULL, pub_race_thread_a, &pc) == 0);
      assert(pthread_create(&tb, NULL, pub_race_thread_b, &pc) == 0);
      SFS_STORE_RELEASE(&pc.go, 1U);
      pthread_join(ta, NULL);
      pthread_join(tb, NULL);
      SFS_STORE_RELEASE(&pc.stop, 1U);
      pthread_join(to, NULL);
      uint32_t f = (uint32_t)SFS_LOAD_ACQUIRE(&pc.slice.flags);
      uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&pc.slice.ip);
      if ((f & SFS_STATE_MASK) == SFS_STATE_PUBLISHED) {
        assert(ip != (uintptr_t)0U);
        assert(ip == pc.winnerIP || ip == pc.loserIP);
      } else {
        assert((f & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);
        assert(ip == (uintptr_t)0U);
      }
    }
  }

  /* Verify BeginModify + CommitModified never collides with racing Publish. */
  for (int mode = 0; mode < 2; ++mode) {
    for (int it = 0; it < 2000; ++it) {
      PubRaceCtx pc;
      memset(&pc, 0, sizeof(pc));
      pc.loserIP = loserIPs[mode];
      pc.winnerIP = (uintptr_t)0xCCCCU;
      StackFrameSlice_Init(&pc.slice, (uintptr_t)payload,
                           (uint32_t)sizeof(payload), 0U, NULL);
      StackFrameSlice_BeginModify(&pc.slice);
      pthread_t ta, tb, to;
      assert(pthread_create(&to, NULL, pub_race_observer, &pc) == 0);
      assert(pthread_create(&ta, NULL, pub_race_thread_a, &pc) == 0);
      assert(pthread_create(&tb, NULL, pub_race_commit_owner, &pc) == 0);
      SFS_STORE_RELEASE(&pc.go, 1U);
      pthread_join(ta, NULL);
      pthread_join(tb, NULL);
      SFS_STORE_RELEASE(&pc.stop, 1U);
      pthread_join(to, NULL);
      uint32_t f = (uint32_t)SFS_LOAD_ACQUIRE(&pc.slice.flags);
      uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&pc.slice.ip);
      assert((f & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
      assert(ip == pc.winnerIP);
    }
  }
}

static void test_tsan_stress(void) {
  TsanCtx tc;
  memset(&tc, 0, sizeof(tc));
  ReferenceMapRun r1 = {0, 0U, 2U};
  ReferenceMapDesc d1 = {0U, 1U, &r1, 0U, 0U, NULL, 0U, NULL};
  uint32_t w = 0U;
  tc.off1 = 0U;
  assert(ReferenceMap_Encode(&d1, tc.table, (uint32_t)sizeof(tc.table), &w) == REFMAP_OK);
  tc.off2 = w;
  ReferenceMapRun r2 = {2, 0U, 2U};
  ReferenceMapDesc d2 = {0U, 1U, &r2, 0U, 0U, NULL, 0U, NULL};
  uint32_t w2 = 0U;
  assert(ReferenceMap_Encode(&d2, tc.table + w, (uint32_t)sizeof(tc.table) - w, &w2) == REFMAP_OK);
  tc.tableSize = w + w2;

  tc.payload[0] = 0x100001U; tc.payload[1] = 0x100001U;
  tc.payload[2] = 0x200001U; tc.payload[3] = 0x200001U;
  StackFrameSlice_Init(&tc.slice, (uintptr_t)tc.payload, (uint32_t)sizeof(tc.payload),
                       0U, NULL);
  StackFrameSlice_Publish(&tc.slice, (uintptr_t)0x1111U, true, NULL, NULL);
  StackFrameSlice_Init(&tc.immSlice, (uintptr_t)tc.payload, (uint32_t)sizeof(tc.payload),
                       SFS_FLAG_IMMUTABLE, NULL);
  StackFrameSlice_Publish(&tc.immSlice, (uintptr_t)0x1111U, true, NULL, NULL);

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


static void test_self_roots_only_no_overrun(void) {
  uintptr_t frame[8] = {0U, 0x1000U, 0x2000U, 0x3000U, 0U, 0U, 0U, 0U};
  ReferenceMapRawDerived selfPairs[3] = {
      {false, 0U, 8,  false, 0U, 8},
      {false, 0U, 16, false, 0U, 16},
      {false, 0U, 24, false, 0U, 24},
  };
  ReferenceMapRawDesc raw = {0U, 0U, NULL, 0U, 3U, selfPairs};
  uint8_t scratch[REFMAP_SCRATCH_BYTES(0U, 3U)];
  uint8_t table[64];
  uint32_t w = 0U;
  assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, (uint32_t)sizeof(scratch),
                                         table, (uint32_t)sizeof(table),
                                         &w) == REFMAP_OK);
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  assert(ReferenceMap_WalkBounded(table, w, 0U, (uintptr_t)frame,
                                  (uint32_t)sizeof(frame), NULL, 0U,
                                  REFMAP_WALK_SCAN_ONLY, record_and_read_slot,
                                  NULL, &vctx) == REFMAP_OK);
  assert(vctx.count == 3U && vctx.sum == 0x6000U);
  assert(ReferenceMap_WalkBounded(table, w, 0U, (uintptr_t)frame,
                                  (uint32_t)sizeof(frame), NULL, 0U,
                                  REFMAP_WALK_RELOCATE, add_0x2000_slot,
                                  NULL, NULL) == REFMAP_OK);
  assert(frame[1] == 0x3000U && frame[2] == 0x4000U && frame[3] == 0x5000U);
}

static StackFrameLookupStatus misaligned_ret_lookup(uintptr_t strippedIP,
                                                    SafepointFrameInfo *outInfo,
                                                    void *ctx) {
  (void)ctx;
  if (strippedIP == (uintptr_t)0x7000U) {
    outInfo->mapOffset = REFMAP_EMPTY_OFFSET;
    outInfo->frameSizeBytes = 32U;
    outInfo->callerSpDeltaBytes = 32U;
    outInfo->returnAddrOffset = 18; /* misaligned! */
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static void test_publish_zero_and_misaligned_return(void) {
  uintptr_t frame[16];
  memset(frame, 0, sizeof(frame));
  StackFrameSlice s;
  StackFrameSlice_Init(&s, (uintptr_t)frame, (uint32_t)sizeof(frame), 0U, NULL);
  g_wbCalls = 0U;
  StackFrameSlice_Publish(&s, (uintptr_t)0U, true, test_wb_cb, NULL);
  assert(!StackFrameSlice_ShouldWalk(&s));
  assert((SFS_LOAD_ACQUIRE(&s.flags) & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);
  assert(g_wbCalls == 0U);

  StackFrameSlice_Publish(&s, (uintptr_t)0x7000U, false, NULL, NULL);
  uint32_t walked = 0U;
  assert(StackFrameSlice_ScanChainSTW(&s, NULL, 0U, misaligned_ret_lookup, NULL,
                                      NULL, NULL, NULL, NULL, NULL,
                                      &walked) == REFMAP_ERR_ALIGNMENT);
}


static StackFrameLookupStatus x86_bottom_lookup(uintptr_t strippedIP,
                                                SafepointFrameInfo *outInfo,
                                                void *ctx) {
  (void)ctx;
  if (strippedIP == (uintptr_t)0x8000U) {
    outInfo->mapOffset = REFMAP_EMPTY_OFFSET;
    outInfo->frameSizeBytes = 32U;
    outInfo->callerSpDeltaBytes = 40U;
    outInfo->returnAddrOffset = 32;
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static StackFrameLookupStatus bad_csr_mask_lookup(uintptr_t strippedIP,
                                                  SafepointFrameInfo *outInfo,
                                                  void *ctx) {
  (void)ctx;
  if (strippedIP == (uintptr_t)0x9000U) {
    outInfo->mapOffset = REFMAP_EMPTY_OFFSET;
    outInfo->frameSizeBytes = 32U;
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 16;
    outInfo->csrPresentMask = (1U << REFMAP_MAX_CSR_REGS); /* out of range! */
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static void test_round3_edge_cases(void) {
  /* 16-byte header alignment (240B on 64-bit). */
  assert(sizeof(StackFrameSlice) % 16U == 0U);
#if UINTPTR_MAX == UINT64_MAX
  assert(sizeof(StackFrameSlice) == 240U);
#endif

  /* WalkChainConcurrent on UNPUBLISHED returns REFMAP_OK with 0 callbacks. */
  uintptr_t frame[16];
  memset(frame, 0, sizeof(frame));
  StackFrameSlice s;
  StackFrameSlice_Init(&s, (uintptr_t)frame, 32U, 0U, NULL);
  uint32_t walked = 99U;
  VisitCtx vctx;
  memset(&vctx, 0, sizeof(vctx));
  assert(StackFrameSlice_WalkChainConcurrent(&s, NULL, 0U, x86_bottom_lookup, NULL,
                                             NULL, NULL, REFMAP_WALK_SCAN_ONLY,
                                             record_and_read_slot, NULL, &vctx,
                                             &walked) == REFMAP_OK);
  assert(walked == 0U && vctx.count == 0U);

  /* x86_64 bottom frame: remaining == frameSizeBytes (32 == 32), callerSpDelta=40. */
  StackFrameSlice_Publish(&s, (uintptr_t)0x8000U, false, NULL, NULL);
  walked = 0U;
  assert(StackFrameSlice_ScanChainSTW(&s, NULL, 0U, x86_bottom_lookup, NULL,
                                      NULL, NULL, NULL, NULL, NULL,
                                      &walked) == REFMAP_OK);
  assert(walked == 1U);

  /* Truncated half return slot: remaining == 36, frameSize=32, callerSpDelta=40. */
  StackFrameSlice_Init(&s, (uintptr_t)frame, 36U, 0U, NULL);
  StackFrameSlice_Publish(&s, (uintptr_t)0x8000U, false, NULL, NULL);
  assert(StackFrameSlice_ScanChainSTW(&s, NULL, 0U, x86_bottom_lookup, NULL,
                                      NULL, NULL, NULL, NULL, NULL,
                                      &walked) == REFMAP_ERR_BOUNDS);

  /* Invalid ReferenceMapWalkMode returns REFMAP_ERR_ARG. */
  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_EMPTY_OFFSET, 0U, NULL, 0U,
                           (ReferenceMapWalkMode)99, NULL, NULL, NULL) == REFMAP_ERR_ARG);

  /* Out-of-range csrPresentMask returns REFMAP_ERR_LIMIT. */
  StackFrameSlice_Init(&s, (uintptr_t)frame, 128U, 0U, NULL);
  StackFrameSlice_Publish(&s, (uintptr_t)0x9000U, false, NULL, NULL);
  assert(StackFrameSlice_ScanChainSTW(&s, NULL, 0U, bad_csr_mask_lookup, NULL,
                                      NULL, NULL, NULL, NULL, NULL,
                                      &walked) == REFMAP_ERR_LIMIT);
}

#ifdef SFS_TEST_TSAN

typedef struct {
  StackFrameSlice slice;
  volatile uint32_t go;
} DirtyPubRaceCtx;

static void *dirty_race_consume(void *arg) {
  DirtyPubRaceCtx *dc = (DirtyPubRaceCtx *)arg;
  while (!SFS_LOAD_ACQUIRE(&dc->go)) {}
  for (int i = 0; i < 64; ++i) {
    (void)StackFrameSlice_ConsumeDirty(&dc->slice);
  }
  return NULL;
}

static void *dirty_race_publish(void *arg) {
  DirtyPubRaceCtx *dc = (DirtyPubRaceCtx *)arg;
  while (!SFS_LOAD_ACQUIRE(&dc->go)) {}
  StackFrameSlice_Publish(&dc->slice, (uintptr_t)0xDDDDU, false, NULL, NULL);
  return NULL;
}

static void test_publish_vs_consume_dirty(void) {
  uintptr_t payload[4] = {0U, 0U, 0U, 0U};
  for (int it = 0; it < 2000; ++it) {
    DirtyPubRaceCtx dc;
    memset(&dc, 0, sizeof(dc));
    StackFrameSlice_Init(&dc.slice, (uintptr_t)payload,
                         (uint32_t)sizeof(payload), SFS_FLAG_DIRTY, NULL);
    pthread_t tp, tc;
    assert(pthread_create(&tc, NULL, dirty_race_consume, &dc) == 0);
    assert(pthread_create(&tp, NULL, dirty_race_publish, &dc) == 0);
    SFS_STORE_RELEASE(&dc.go, 1U);
    pthread_join(tp, NULL);
    pthread_join(tc, NULL);
    uint32_t f = (uint32_t)SFS_LOAD_ACQUIRE(&dc.slice.flags);
    uintptr_t ip = (uintptr_t)SFS_LOAD_ACQUIRE(&dc.slice.ip);
    assert((f & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
    assert(ip == (uintptr_t)0xDDDDU);
  }
}

#endif


/* ---------------- C transition frame pierce bridge tests ---------------- */

typedef struct {
  uintptr_t sp[16];
  uint32_t bytes[16];
  uintptr_t ip[16];
  uint32_t lastBytes;
  uint32_t count;
} FallbackLog;

static int log_fallback(uintptr_t curSp, uint32_t remainingBytes,
                        uintptr_t curIP, void *ctx) {
  FallbackLog *log = (FallbackLog *)ctx;
  if (log->count < 16U) {
    log->sp[log->count] = curSp;
    log->bytes[log->count] = remainingBytes;
    log->ip[log->count] = curIP;
  }
  log->lastBytes = remainingBytes;
  log->count++;
  return REFMAP_OK;
}

typedef struct {
  uint32_t mapManaged1;
  uint32_t mapManaged2;
  uint32_t corruptMode;
  uint32_t loopCount;
} TransitionLookupCtx;

static StackFrameLookupStatus transition_lookup_fn(uintptr_t strippedIP,
                                                   SafepointFrameInfo *outInfo,
                                                   void *ctx) {
  TransitionLookupCtx *tc = (TransitionLookupCtx *)ctx;
  if (tc->corruptMode == 1U && strippedIP == (uintptr_t)0xC0001U) {
    /* Zero callerSpDeltaBytes */
    outInfo->callerSpDeltaBytes = 0U;
    outInfo->returnAddrOffset = 0;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 2U && strippedIP == (uintptr_t)0xC0001U) {
    /* Out-of-bounds returnAddrOffset */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 64;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 3U && strippedIP == (uintptr_t)0xC0001U) {
    /* Misaligned returnAddrOffset */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 52;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 4U && strippedIP == (uintptr_t)0xC0001U) {
    /* Exceed SFS_MAX_C_TRANSITION_DEPTH */
    tc->loopCount++;
    outInfo->callerSpDeltaBytes = 16U;
    outInfo->returnAddrOffset = 8;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 5U && strippedIP == (uintptr_t)0xC0001U) {
    /* Out-of-bounds CSR save offset */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 1U;
    outInfo->csrSaveOffsets[0] = 64U;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 6U && strippedIP == (uintptr_t)0xC0001U) {
    /* Overlapping CSR save offset == returnAddrOffset */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 1U;
    outInfo->csrSaveOffsets[0] = 56U;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 7U && strippedIP == (uintptr_t)0xC0001U) {
    /* Duplicate/overlapping CSR save offsets */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 0x3U;
    outInfo->csrSaveOffsets[0] = 16U;
    outInfo->csrSaveOffsets[1] = 16U;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (tc->corruptMode == 8U && strippedIP == (uintptr_t)0xC0001U) {
    /* Misaligned callerSpDeltaBytes */
    outInfo->callerSpDeltaBytes = 60U;
    outInfo->returnAddrOffset = 48;
    return SFS_LOOKUP_C_TRANSITION;
  }

  if (strippedIP == (uintptr_t)0xC0001U) {
    /* switchTo: 64B C frame, CSR reg 0 saved at +16, RA at +56 */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 1U;
    outInfo->csrSaveOffsets[0] = 16U;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (strippedIP == (uintptr_t)0xC0002U) {
    /* oneshot_suspend: 48B C frame, RA at +40 */
    outInfo->callerSpDeltaBytes = 48U;
    outInfo->returnAddrOffset = 40;
    outInfo->csrPresentMask = 0U;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (strippedIP == (uintptr_t)0xA0001U) {
    outInfo->mapOffset = tc->mapManaged1;
    outInfo->frameSizeBytes = 64U;
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 0U;
    return SFS_LOOKUP_EXACT;
  }
  if (strippedIP == (uintptr_t)0xA0002U) {
    outInfo->mapOffset = tc->mapManaged2;
    outInfo->frameSizeBytes = 64U;
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 0U;
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

typedef struct {
  uintptr_t fromRef;
  uintptr_t toRef;
  bool mutate;
  uint32_t visits;
  uint32_t relocated;
} SimpleRelocCtx;

static void simple_reloc_visitor(void *slotPtr, int32_t loc, bool isNarrow,
                                 bool isReg, void *ctx) {
  (void)loc;
  (void)isReg;
  assert(!isNarrow);
  SimpleRelocCtx *rc = (SimpleRelocCtx *)ctx;
  rc->visits++;
  uintptr_t v = SFS_LoadPtrSlot(slotPtr);
  if (rc->mutate && v == rc->fromRef) {
    SFS_StorePtrSlot(slotPtr, rc->toRef);
    rc->relocated++;
  }
}

static void test_c_transition_pierce_bridge(void) {
  uint8_t table[256];
  uint32_t off1 = 0U, off2 = 0U;
  uint8_t scratch[128];
  uint32_t len1 = 0U, len2 = 0U;

  /* Managed Frame 1: stack slot +8 and CSR reg 0 */
  int32_t slots1[] = {8};
  ReferenceMapRawDesc d1 = {0U, 1U, slots1, 1U, 0U, NULL};
  assert(ReferenceMap_NormalizeAndEncode(&d1, scratch, sizeof(scratch),
                                         table, sizeof(table),
                                         &len1) == REFMAP_OK);
  off1 = 0U;

  /* Managed Frame 2: stack slot +16 */
  int32_t slots2[] = {16};
  ReferenceMapRawDesc d2 = {0U, 1U, slots2, 0U, 0U, NULL};
  assert(ReferenceMap_NormalizeAndEncode(&d2, scratch, sizeof(scratch),
                                         table + len1, sizeof(table) - len1,
                                         &len2) == REFMAP_OK);
  off2 = len1;

  const uintptr_t oldObj = (uintptr_t)0x10000000ULL;
  const uintptr_t newObj = (uintptr_t)0x20000000ULL;

  /* Stack: switchTo(64B) -> oneshot_suspend(48B) -> Managed1(64B) -> Managed2(64B) = 240B */
  uint8_t payload[240];
  memset(payload, 0, sizeof(payload));
  /* switchTo saved CSR reg 0 at payload + 16 */
  SFS_StorePtrSlot(payload + 16, oldObj);
  /* switchTo return addr at payload + 56 -> oneshot_suspend */
  SFS_StorePtrSlot(payload + 56, (uintptr_t)0xC0002U);
  /* oneshot_suspend return addr at payload + 64 + 40 = 104 -> Managed1 */
  SFS_StorePtrSlot(payload + 104, (uintptr_t)0xA0001U);
  /* Managed1 live stack slot at payload + 112 + 8 = 120 */
  SFS_StorePtrSlot(payload + 120, oldObj);
  /* Managed1 return addr at payload + 112 + 56 = 168 -> Managed2 */
  SFS_StorePtrSlot(payload + 168, (uintptr_t)0xA0002U);
  /* Managed2 live stack slot at payload + 176 + 16 = 192 */
  SFS_StorePtrSlot(payload + 192, oldObj);

  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                       0U, NULL);
  StackFrameSlice_Publish(&slice, (uintptr_t)0xC0001U, false, NULL, NULL);

  TransitionLookupCtx tctx = {off1, off2, 0U, 0U};

  /* 1. SCAN_ONLY (STW): exact 2 fallback calls, zero mutations */
  {
    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    SimpleRelocCtx rctx = {oldObj, newObj, false, 0U, 0U};
    uint32_t walked = 0U;
    assert(StackFrameSlice_ScanChainSTW(
               &slice, table, len1 + len2, transition_lookup_fn, &tctx,
               log_fallback, &flog, simple_reloc_visitor, NULL, &rctx,
               &walked) == REFMAP_OK);
    assert(walked == 4U);
    assert(flog.count == 2U);
    assert(flog.sp[0] == (uintptr_t)payload);
    assert(flog.bytes[0] == 64U);
    assert(flog.sp[1] == (uintptr_t)(payload + 64));
    assert(flog.bytes[1] == 48U);
    assert(rctx.visits == 3U);
    assert(SFS_LoadPtrSlot(payload + 16) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 120) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 192) == oldObj);
  }

  /* 2. WalkChainConcurrent (SCAN_ONLY): same exact bridge behavior */
  {
    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    SimpleRelocCtx rctx = {oldObj, newObj, false, 0U, 0U};
    uint32_t walked = 0U;
    assert(StackFrameSlice_WalkChainConcurrent(
               &slice, table, len1 + len2, transition_lookup_fn, &tctx,
               log_fallback, &flog, REFMAP_WALK_SCAN_ONLY,
               simple_reloc_visitor, NULL, &rctx, &walked) == REFMAP_OK);
    assert(walked == 4U);
    assert(flog.count == 2U);
    assert(flog.bytes[0] == 64U && flog.bytes[1] == 48U);
    assert(rctx.visits == 3U);
  }

  /* 3. RelocateChainSTW: C transition frames fail closed with SFS_ERR_PINNED */
  {
    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    SimpleRelocCtx rctx = {oldObj, newObj, true, 0U, 0U};
    uint32_t walked = 0U;
    assert(StackFrameSlice_RelocateChainSTW(
               &slice, table, len1 + len2, transition_lookup_fn, &tctx,
               log_fallback, &flog, simple_reloc_visitor, NULL, &rctx,
               &walked) == SFS_ERR_PINNED);
    assert(StackFrameSlice_IsPinned(&slice) == true);
    assert(walked == 0U);
    assert(flog.count == 0U);
    assert(rctx.visits == 0U);
    assert(rctx.relocated == 0U);
    assert(SFS_LoadPtrSlot(payload + 16) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 120) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 192) == oldObj);
  }

  /* 4. Unknown IP falls back to conservative remainder scan + break */
  {
    StackFrameSlice unk;
    StackFrameSlice_Init(&unk, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U, NULL);
    StackFrameSlice_Publish(&unk, (uintptr_t)0xDEADBEEFU, false, NULL, NULL);
    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    uint32_t walked = 0U;
    assert(StackFrameSlice_ScanChainSTW(
               &unk, table, len1 + len2, transition_lookup_fn, &tctx,
               log_fallback, &flog, simple_reloc_visitor, NULL, NULL,
               &walked) == REFMAP_OK);
    assert(walked == 1U);
    assert(flog.count == 1U);
    assert(flog.sp[0] == (uintptr_t)payload);
    assert(flog.bytes[0] == (uint32_t)sizeof(payload));
  }

  /* 5. Corrupt metadata & depth guard fail safely to remainder scan + break */
  for (uint32_t mode = 1U; mode <= 8U; ++mode) {
    uint8_t loopBuf[16U * (SFS_MAX_C_TRANSITION_DEPTH + 4U)];
    memset(loopBuf, 0, sizeof(loopBuf));
    for (uint32_t i = 0U; i < SFS_MAX_C_TRANSITION_DEPTH + 3U; ++i) {
      SFS_StorePtrSlot(loopBuf + i * 16U + 8U, (uintptr_t)0xC0001U);
    }
    TransitionLookupCtx cctx = {off1, off2, mode, 0U};
    StackFrameSlice cs;
    StackFrameSlice_Init(&cs, (uintptr_t)loopBuf, (uint32_t)sizeof(loopBuf),
                         0U, NULL);
    StackFrameSlice_Publish(&cs, (uintptr_t)0xC0001U, false, NULL, NULL);
    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    uint32_t walked = 0U;
    assert(StackFrameSlice_ScanChainSTW(
               &cs, table, len1 + len2, transition_lookup_fn, &cctx,
               log_fallback, &flog, simple_reloc_visitor, NULL, NULL,
               &walked) == REFMAP_OK);
    if (mode == 4U) {
      assert(flog.count == SFS_MAX_C_TRANSITION_DEPTH + 1U);
      assert(flog.lastBytes ==
             (uint32_t)sizeof(loopBuf) - 16U * SFS_MAX_C_TRANSITION_DEPTH);
    } else {
      assert(flog.count == 1U);
      assert(flog.bytes[0] == (uint32_t)sizeof(loopBuf));
      assert(walked == 1U);
    }
  }

  /* 6. Missing fallbackFn returns REFMAP_ERR_UNKNOWN_IP */
  {
    uint32_t walked = 0U;
    assert(StackFrameSlice_ScanChainSTW(
               &slice, table, len1 + len2, transition_lookup_fn, &tctx,
               NULL, NULL, simple_reloc_visitor, NULL, NULL,
               &walked) == REFMAP_ERR_UNKNOWN_IP);
  }
}

static int failing_fallback(uintptr_t curSp, uint32_t remainingBytes,
                            uintptr_t curIP, void *ctx) {
  (void)curSp;
  (void)remainingBytes;
  (void)curIP;
  (void)ctx;
  return REFMAP_ERR_BOUNDS;
}

typedef struct {
  uintptr_t base;
  intptr_t delta;
  uint32_t derivedObs;
} DerivedCsrRelocCtx;

static void derived_csr_slot(void *slotPtr, int32_t loc, bool isNarrow,
                             bool isReg, void *ctx) {
  (void)loc;
  (void)isReg;
  assert(!isNarrow);
  DerivedCsrRelocCtx *dc = (DerivedCsrRelocCtx *)ctx;
  uintptr_t v = SFS_LoadPtrSlot(slotPtr);
  if (v == dc->base) {
    SFS_StorePtrSlot(slotPtr, (uintptr_t)((intptr_t)v + dc->delta));
  }
}

static void derived_csr_observer(void *derivedSlotPtr, void *baseSlotPtr,
                                 int32_t derivedLoc, bool derivedIsReg,
                                 int32_t baseLoc, bool baseIsReg,
                                 void *ctx) {
  (void)derivedSlotPtr;
  (void)baseSlotPtr;
  (void)derivedLoc;
  (void)baseLoc;
  DerivedCsrRelocCtx *dc = (DerivedCsrRelocCtx *)ctx;
  assert(derivedIsReg && baseIsReg);
  dc->derivedObs++;
}

static StackFrameLookupStatus derived_csr_lookup(uintptr_t strippedIP,
                                                 SafepointFrameInfo *outInfo,
                                                 void *ctx) {
  uint32_t mapOff = *(const uint32_t *)ctx;
  if (strippedIP == (uintptr_t)0xC0010U) {
    /* C transition frame saving CSR 0 (base) at +16 and CSR 1 (derived) at +24 */
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 0x3U;
    outInfo->csrSaveOffsets[0] = 16U;
    outInfo->csrSaveOffsets[1] = 24U;
    return SFS_LOOKUP_C_TRANSITION;
  }
  if (strippedIP == (uintptr_t)0xA0010U) {
    outInfo->mapOffset = mapOff;
    outInfo->frameSizeBytes = 64U;
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    outInfo->csrPresentMask = 0U;
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static StackFrameLookupStatus bottom_c_lookup(uintptr_t strippedIP,
                                              SafepointFrameInfo *outInfo,
                                              void *ctx) {
  (void)ctx;
  if (strippedIP == (uintptr_t)0xC0020U) {
    outInfo->callerSpDeltaBytes = 64U;
    outInfo->returnAddrOffset = 56;
    return SFS_LOOKUP_C_TRANSITION;
  }
  return SFS_LOOKUP_UNKNOWN;
}

static void test_c_transition_round2_edge_cases(void) {
  /* (c) & (d) Derived CSR register saved in C transition frame across both
   * RelocateChainSTW and WalkChainConcurrent(REFMAP_WALK_RELOCATE). */
  uint8_t table[128];
  uint8_t scratch[128];
  uint32_t encLen = 0U;
  ReferenceMapRawDerived drv = {true, 1U, 0, true, 0U, 0};
  ReferenceMapRawDesc desc = {0U, 0U, NULL, 1U, 1U, &drv};
  assert(ReferenceMap_NormalizeAndEncode(&desc, scratch, sizeof(scratch),
                                         table, sizeof(table),
                                         &encLen) == REFMAP_OK);
  uint32_t mapOff = 0U;

  for (int useConcurrent = 0; useConcurrent < 2; ++useConcurrent) {
    const uintptr_t oldBase = (uintptr_t)0x50000000ULL;
    const intptr_t delta = 0x1000;
    const uintptr_t oldDerived = oldBase + 32U;

    uint8_t payload[128];
    memset(payload, 0, sizeof(payload));
    SFS_StorePtrSlot(payload + 16, oldBase);
    SFS_StorePtrSlot(payload + 24, oldDerived);
    SFS_StorePtrSlot(payload + 56, (uintptr_t)0xA0010U);

    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U, NULL);
    StackFrameSlice_Publish(&slice, (uintptr_t)0xC0010U, false, NULL, NULL);

    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    DerivedCsrRelocCtx dctx = {oldBase, delta, 0U};
    uint32_t walked = 0U;
    int rc;
    if (useConcurrent) {
      rc = StackFrameSlice_WalkChainConcurrent(
          &slice, table, encLen, derived_csr_lookup, &mapOff,
          log_fallback, &flog, REFMAP_WALK_RELOCATE,
          derived_csr_slot, derived_csr_observer, &dctx, &walked);
    } else {
      rc = StackFrameSlice_RelocateChainSTW(
          &slice, table, encLen, derived_csr_lookup, &mapOff,
          log_fallback, &flog, derived_csr_slot, derived_csr_observer, &dctx,
          &walked);
    }
    assert(rc == SFS_ERR_PINNED);
    assert(StackFrameSlice_IsPinned(&slice) == true);
    assert(walked == 0U);
    assert(flog.count == 0U);
    assert(dctx.derivedObs == 0U);
    assert(SFS_LoadPtrSlot(payload + 16) == oldBase);
    assert(SFS_LoadPtrSlot(payload + 24) == oldDerived);
  }

  /* (e) fallbackFn returning non-REFMAP_OK error propagates cleanly. */
  {
    uint8_t payload[128];
    memset(payload, 0, sizeof(payload));
    SFS_StorePtrSlot(payload + 56, (uintptr_t)0xA0010U);
    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U, NULL);
    StackFrameSlice_Publish(&slice, (uintptr_t)0xC0010U, false, NULL, NULL);
    uint32_t walked = 0U;
    assert(StackFrameSlice_ScanChainSTW(
               &slice, table, encLen, derived_csr_lookup, &mapOff,
               failing_fallback, NULL, derived_csr_slot, NULL, NULL,
               &walked) == REFMAP_ERR_BOUNDS);
  }

  /* (f) Bottom C transition frame (remaining == callerSpDeltaBytes) terminates cleanly. */
  {
    uint8_t payload[64];
    memset(payload, 0, sizeof(payload));
    SFS_StorePtrSlot(payload + 56, (uintptr_t)0xDEADBEEFU);
    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U, NULL);
    StackFrameSlice_Publish(&slice, (uintptr_t)0xC0020U, false, NULL, NULL);
    FallbackLog flog;
    memset(&flog, 0, sizeof(flog));
    uint32_t walked = 0U;
    assert(StackFrameSlice_ScanChainSTW(
               &slice, NULL, 0U, bottom_c_lookup, NULL,
               log_fallback, &flog, NULL, NULL, NULL,
               &walked) == REFMAP_OK);
    assert(walked == 1U);
    assert(flog.count == 1U);
    assert(flog.bytes[0] == 64U);
  }
}


static void test_db04_concurrent_relocate_guards(void) {
  const uintptr_t oldObj = (uintptr_t)0x30000000ULL;
  const uintptr_t newObj = (uintptr_t)0x40000000ULL;
  uint8_t table[128];
  uint32_t len1 = 0U, len2 = 0U;
  ReferenceMapRun run1 = {1, 0, 1};
  ReferenceMapDesc d1;
  memset(&d1, 0, sizeof(d1));
  d1.directRunCount = 1U;
  d1.directRuns = &run1;
  assert(ReferenceMap_Encode(&d1, table, sizeof(table), &len1) == REFMAP_OK);
  ReferenceMapRun run2 = {2, 0, 1};
  ReferenceMapDesc d2;
  memset(&d2, 0, sizeof(d2));
  d2.directRunCount = 1U;
  d2.directRuns = &run2;
  assert(ReferenceMap_Encode(&d2, table + len1, sizeof(table) - len1, &len2) ==
         REFMAP_OK);
  TransitionLookupCtx tctx = {0U, len1, 0U, 0U};

  /* 1. SFS_FLAG_PINNED -> SFS_ERR_PINNED, 0 slot writes */
  {
    _Alignas(16) uint8_t payload[240];
    memset(payload, 0, sizeof(payload));
    SFS_StorePtrSlot(payload + 16, oldObj);
    SFS_StorePtrSlot(payload + 56, (uintptr_t)0xC0002U);
    SFS_StorePtrSlot(payload + 104, (uintptr_t)0xA0010U);
    SFS_StorePtrSlot(payload + 120, oldObj);
    SFS_StorePtrSlot(payload + 168, (uintptr_t)0xB0010U);
    SFS_StorePtrSlot(payload + 192, oldObj);
    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U, NULL);
    StackFrameSlice_Publish(&slice, (uintptr_t)0xC0001U, false, NULL, NULL);
    StackFrameSlice_Pin(&slice);
    SimpleRelocCtx rctx = {oldObj, newObj, true, 0U, 0U};
    uint32_t walked = 0U;
    assert(StackFrameSlice_WalkChainConcurrent(
               &slice, table, len1 + len2, transition_lookup_fn, &tctx,
               NULL, NULL, REFMAP_WALK_RELOCATE,
               simple_reloc_visitor, NULL, &rctx, &walked) == SFS_ERR_PINNED);
    assert(rctx.visits == 0U);
    assert(rctx.relocated == 0U);
    assert(SFS_LoadPtrSlot(payload + 16) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 120) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 192) == oldObj);
  }

  /* 2. SFS_FLAG_INLINE_PAYLOAD | (1U << 16) -> SFS_ERR_BUSY, 0 slot writes */
  {
    _Alignas(16) uint8_t inlineBuf[sizeof(StackFrameSlice) + 128U];
    memset(inlineBuf, 0, sizeof(inlineBuf));
    StackFrameSlice *slice = (StackFrameSlice *)inlineBuf;
    uint8_t *payload = inlineBuf + sizeof(StackFrameSlice);
    SFS_StorePtrSlot(payload + 8, oldObj);
    slice->payloadRef = (intptr_t)sizeof(StackFrameSlice);
    slice->payloadSizeBytes = 128U;
    slice->ip = (uintptr_t)0xA0010U;
    slice->flags = SFS_STATE_PUBLISHED | SFS_FLAG_INLINE_PAYLOAD | (1U << 16);
    SimpleRelocCtx rctx = {oldObj, newObj, true, 0U, 0U};
    uint32_t walked = 0U;
    assert(StackFrameSlice_WalkChainConcurrent(
               slice, table, len1 + len2, transition_lookup_fn, &tctx,
               NULL, NULL, REFMAP_WALK_RELOCATE,
               simple_reloc_visitor, NULL, &rctx, &walked) == SFS_ERR_BUSY);
    assert(rctx.visits == 0U);
    assert(rctx.relocated == 0U);
    assert(SFS_LoadPtrSlot(payload + 8) == oldObj);
  }

  /* 3. Unpinned C-transition chain -> pre-validation pins & returns SFS_ERR_PINNED, 0 slot writes */
  {
    _Alignas(16) uint8_t payload[240];
    memset(payload, 0, sizeof(payload));
    SFS_StorePtrSlot(payload + 16, oldObj);
    SFS_StorePtrSlot(payload + 56, (uintptr_t)0xC0002U);
    SFS_StorePtrSlot(payload + 104, (uintptr_t)0xA0010U);
    SFS_StorePtrSlot(payload + 120, oldObj);
    SFS_StorePtrSlot(payload + 168, (uintptr_t)0xB0010U);
    SFS_StorePtrSlot(payload + 192, oldObj);
    StackFrameSlice slice;
    StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U, NULL);
    StackFrameSlice_Publish(&slice, (uintptr_t)0xC0001U, false, NULL, NULL);
    SimpleRelocCtx rctx = {oldObj, newObj, true, 0U, 0U};
    uint32_t walked = 0U;
    assert(StackFrameSlice_WalkChainConcurrent(
               &slice, table, len1 + len2, transition_lookup_fn, &tctx,
               NULL, NULL, REFMAP_WALK_RELOCATE,
               simple_reloc_visitor, NULL, &rctx, &walked) == SFS_ERR_PINNED);
    assert(StackFrameSlice_IsPinned(&slice) == true);
    assert((slice.flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
    assert(rctx.visits == 0U);
    assert(rctx.relocated == 0U);
    assert(SFS_LoadPtrSlot(payload + 16) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 120) == oldObj);
    assert(SFS_LoadPtrSlot(payload + 192) == oldObj);
  }
}

int main(void) {
  test_round3_edge_cases();
  test_self_roots_only_no_overrun();
  test_publish_zero_and_misaligned_return();
  test_hetero_self_root_and_derived_reg();
  test_narrow_slots_positive();
  test_streaming_fallback_gt64_roots();
  test_memcpy_move_and_write_barrier();
  test_recursive_identical_ip_and_csr_chain();
  test_dos_and_transactional();
  test_c_transition_pierce_bridge();
  test_c_transition_round2_edge_cases();
  test_db04_concurrent_relocate_guards();
#ifdef SFS_TEST_TSAN
  test_tsan_stress();
  test_racing_publish_never_corrupts_ip();
  test_publish_vs_consume_dirty();
#endif
  printf("ALL StackFrameSlice v2 & ReferenceMap v2 Round-2 tests PASSED\n");
  return 0;
}
