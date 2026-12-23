/*
 * test_stack_frame_slice.c - Adversarial unit & concurrency tests for
 * ReferenceMap & StackFrameSlice.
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
  int32_t offsets[64];
  bool compressed[64];
  uint32_t count;
  int32_t derivedBase[16];
  int32_t derivedOff[16];
  uint32_t derivedCount;
} RecordCtx;

static void record_slot(void *slotPtr, int32_t byteOffset, bool isCompressed,
                        void *ctx) {
  (void)slotPtr;
  RecordCtx *r = (RecordCtx *)ctx;
  assert(r->count < 64U);
  r->offsets[r->count] = byteOffset;
  r->compressed[r->count] = isCompressed;
  r->count++;
}

static void record_derived(void *derivedSlotPtr, void *baseSlotPtr,
                           int32_t derivedOffset, int32_t baseOffset,
                           void *ctx) {
  (void)derivedSlotPtr;
  (void)baseSlotPtr;
  RecordCtx *r = (RecordCtx *)ctx;
  assert(r->derivedCount < 16U);
  r->derivedBase[r->derivedCount] = baseOffset;
  r->derivedOff[r->derivedCount] = derivedOffset;
  r->derivedCount++;
}

static void test_empty_and_sentinels(void) {
  uint8_t buf[16];
  uint32_t written = 99U;
  ReferenceMapDesc desc = {0, 0, NULL, 0, NULL};
  assert(ReferenceMap_Encode(&desc, buf, sizeof(buf), &written) == REFMAP_OK);
  assert(written == 0U);

  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_EMPTY_OFFSET, 0U, record_slot,
                           record_derived, &ctx) == REFMAP_OK);
  assert(ctx.count == 0U);
  assert(ctx.derivedCount == 0U);

  assert(ReferenceMap_Walk(NULL, 0U, REFMAP_LOOKUP_UNKNOWN, 0U, record_slot,
                           record_derived, &ctx) == REFMAP_ERR_NOT_FOUND);
  assert(REFMAP_EMPTY_OFFSET == UINT32_MAX);
  assert(REFMAP_LOOKUP_UNKNOWN == UINT32_MAX - 1U);
}

static void test_offset_zero_valid_and_monotonic_runs(void) {
  uint8_t table[128];
  memset(table, 0, sizeof(table));
  /* Strictly monotonic non-overlapping runs:
   *   run 0: slots 2, 3, 4 (bytes 16, 24, 32)
   *   run 1: gap 0 -> slots 5, 6 (bytes 40, 48)
   *   run 2: gap 2 -> slot 9 (byte 72) */
  ReferenceMapRun runs[] = {
      {2, 3},
      {0, 2},
      {2, 1},
  };
  /* Derived pointers using base slots 16 and 72; derived slots 80 and 88. */
  ReferenceMapDerived derived[] = {
      {16, 64}, /* base=16, derived=80 */
      {72, 16}, /* base=72, derived=88 */
  };
  ReferenceMapDesc desc = {
      .flags = 0,
      .runCount = 3,
      .runs = runs,
      .derivedCount = 2,
      .derived = derived,
  };
  uint32_t written = 0U;
  /* Encode directly at offset 0 (no reserved sentinel byte needed). */
  assert(ReferenceMap_Encode(&desc, table, sizeof(table), &written) ==
         REFMAP_OK);
  assert(written > 0U);

  uintptr_t frame[16];
  memset(frame, 0, sizeof(frame));
  frame[2] = 0x1000U;
  frame[10] = 0x1020U;
  frame[9] = 0x2000U;
  frame[11] = 0x2010U;

  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(table, written, 0U, (uintptr_t)frame,
                           record_slot, record_derived, &ctx) == REFMAP_OK);

  int32_t expSlots[] = {16, 24, 32, 40, 48, 72};
  assert(ctx.count == 6U);
  for (uint32_t i = 0; i < 6U; ++i) {
    assert(ctx.offsets[i] == expSlots[i]);
    assert(!ctx.compressed[i]);
  }
  assert(ctx.derivedCount == 2U);
  assert(ctx.derivedBase[0] == 16 && ctx.derivedOff[0] == 80);
  assert(ctx.derivedBase[1] == 72 && ctx.derivedOff[1] == 88);
  assert(frame[10] == 0x1020U && frame[11] == 0x2010U);
}

static void test_compressed_refs_and_derived_rejection(void) {
  uint8_t table[64];
  memset(table, 0, sizeof(table));
  ReferenceMapRun runs[] = {
      {0, 2}, /* bytes 0, 4 */
      {3, 2}, /* cursor 2 -> 5: bytes 20, 24 */
  };
  ReferenceMapDesc desc = {
      .flags = REFMAP_FLAG_COMPRESSED,
      .runCount = 2,
      .runs = runs,
      .derivedCount = 0,
      .derived = NULL,
  };
  uint32_t written = 0U;
  assert(ReferenceMap_Encode(&desc, table, sizeof(table), &written) ==
         REFMAP_OK);

  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(table, written, 0U, (uintptr_t)0x20000U,
                           record_slot, record_derived, &ctx) == REFMAP_OK);
  int32_t exp[] = {0, 4, 20, 24};
  assert(ctx.count == 4U);
  for (uint32_t i = 0; i < 4U; ++i) {
    assert(ctx.offsets[i] == exp[i]);
    assert(ctx.compressed[i]);
  }

  /* REFMAP_FLAG_COMPRESSED | REFMAP_FLAG_HAS_DERIVED must be rejected. */
  ReferenceMapDerived d = {0, 8};
  ReferenceMapDesc bad = {
      .flags = REFMAP_FLAG_COMPRESSED | REFMAP_FLAG_HAS_DERIVED,
      .runCount = 1,
      .runs = runs,
      .derivedCount = 1,
      .derived = &d,
  };
  written = 99U;
  assert(ReferenceMap_Encode(&bad, table, sizeof(table), &written) ==
         REFMAP_ERR_FORMAT);
  assert(written == 0U);

  uint8_t rawBad[4] = {
      (uint8_t)(REFMAP_FLAG_COMPRESSED | REFMAP_FLAG_HAS_DERIVED),
      0x01, 0x00, 0x01
  };
  assert(ReferenceMap_Walk(rawBad, sizeof(rawBad), 0U, (uintptr_t)0x20000U,
                           record_slot, record_derived, NULL) ==
         REFMAP_ERR_FORMAT);
}

typedef struct {
  uintptr_t lookupIP;
  uint32_t lookupOff;
} FakeLookup;

static uint32_t fake_lookup(uintptr_t ip, void *ctx) {
  const FakeLookup *fl = (const FakeLookup *)ctx;
  if (ip == fl->lookupIP) {
    return fl->lookupOff;
  }
  if (ip == (uintptr_t)0xBAD00000U) {
    return REFMAP_LOOKUP_UNKNOWN;
  }
  return REFMAP_EMPTY_OFFSET;
}

typedef struct {
  uintptr_t oldBaseA;
  uintptr_t oldBaseB;
  uintptr_t deltaA;
  uintptr_t deltaB;
  uint32_t visited;
  uintptr_t seenSum;
} MultiMoveCtx;

static void scan_only_visitor(void *slotPtr, int32_t byteOffset,
                              bool isCompressed, void *ctx) {
  (void)byteOffset;
  (void)isCompressed;
  MultiMoveCtx *m = (MultiMoveCtx *)ctx;
  uintptr_t val = 0U;
  memcpy(&val, slotPtr, sizeof(val));
  m->seenSum += val;
  m->visited++;
}

static void multi_relocate_visitor(void *slotPtr, int32_t byteOffset,
                                   bool isCompressed, void *ctx) {
  (void)byteOffset;
  (void)isCompressed;
  MultiMoveCtx *m = (MultiMoveCtx *)ctx;
  uintptr_t val = 0U;
  memcpy(&val, slotPtr, sizeof(val));
  if (val == m->oldBaseA) {
    val += m->deltaA;
  } else if (val == m->oldBaseB) {
    val += m->deltaB;
  }
  memcpy(slotPtr, &val, sizeof(val));
  m->visited++;
}

static uint32_t g_derivedPostCount = 0U;
static void post_reloc_observer(void *derivedSlotPtr, void *baseSlotPtr,
                                int32_t derivedOffset, int32_t baseOffset,
                                void *ctx) {
  (void)derivedSlotPtr;
  (void)baseSlotPtr;
  (void)derivedOffset;
  (void)baseOffset;
  (void)ctx;
  g_derivedPostCount++;
}

static void test_multi_object_different_deltas_and_one_past_end(void) {
  /* Frame with 8 pointer slots (64 bytes). Fill sentinels BEFORE Init. */
  uintptr_t frame[8];
  for (int i = 0; i < 8; ++i) frame[i] = 0xDEAD0000U + (uintptr_t)i;
  const uintptr_t baseA = 0x1000U;
  const uintptr_t objSizeA = 0x40U;
  const uintptr_t baseB = 0x2000U;
  frame[1] = baseA;                 /* byte 8:  base A */
  frame[2] = baseB;                 /* byte 16: base B */
  frame[4] = baseA + 0x18U;         /* byte 32: interior ptr into A */
  frame[5] = baseA + objSizeA;      /* byte 40: one-past-the-end ptr of A */
  frame[6] = baseB + 0x08U;         /* byte 48: interior ptr into B */

  uint8_t table[128];
  memset(table, 0, sizeof(table));
  ReferenceMapRun runs[] = {{1, 2}}; /* slots 1, 2 (bytes 8, 16) */
  ReferenceMapDerived derived[] = {
      {8, 24},  /* baseA (8)  -> derived 32 (slot 4) */
      {8, 32},  /* baseA (8)  -> derived 40 (slot 5, one-past-the-end) */
      {16, 32}, /* baseB (16) -> derived 48 (slot 6) */
  };
  ReferenceMapDesc desc = {0, 1, runs, 3, derived};
  uint32_t written = 0U;
  assert(ReferenceMap_Encode(&desc, table, sizeof(table), &written) ==
         REFMAP_OK);

  FakeLookup lk = {(uintptr_t)0xCAFEBABEU, 0U};
  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)frame, sizeof(frame),
                       STACK_FRAME_SLICE_FLAG_NONE);
  assert(!StackFrameSlice_ShouldWalk(&slice));
  assert(frame[0] == 0xDEAD0000U);

  /* BeginFill -> PublishIP -> AfterFill */
  StackFrameSlice_BeginFill(&slice);
  assert(!StackFrameSlice_ShouldWalk(&slice));
  StackFrameSlice_PublishIP(&slice, (uintptr_t)0xCAFEBABEU);
  StackFrameSlice_AfterFill(&slice);
  assert(StackFrameSlice_ShouldWalk(&slice));
  assert(StackFrameSlice_ConsumeDirty(&slice) == true);
  assert(StackFrameSlice_ConsumeDirty(&slice) == false);

  /* 1. Read-only scan mode (derivedVisitor == NULL) must NOT mutate frame. */
  MultiMoveCtx scanCtx = {baseA, baseB, 0U, 0U, 0U, 0U};
  assert(StackFrameSlice_WalkRefs(&slice, table, written, fake_lookup, &lk,
                                  scan_only_visitor, NULL,
                                  &scanCtx) == REFMAP_OK);
  assert(scanCtx.visited == 2U);
  assert(scanCtx.seenSum == baseA + baseB);
  assert(frame[1] == baseA && frame[2] == baseB);
  assert(frame[4] == baseA + 0x18U);
  assert(frame[5] == baseA + objSizeA);
  assert(frame[6] == baseB + 0x08U);

  /* 2. Relocate mode with DIFFERENT deltas for A (+0x50000) and B (+0x90000). */
  g_derivedPostCount = 0U;
  MultiMoveCtx moveCtx = {baseA, baseB, 0x50000U, 0x90000U, 0U, 0U};
  assert(StackFrameSlice_WalkRefs(&slice, table, written, fake_lookup, &lk,
                                  multi_relocate_visitor, post_reloc_observer,
                                  &moveCtx) == REFMAP_OK);
  assert(moveCtx.visited == 2U);
  assert(g_derivedPostCount == 3U);
  assert(frame[1] == baseA + 0x50000U);
  assert(frame[2] == baseB + 0x90000U);
  assert(frame[4] == baseA + 0x50000U + 0x18U);
  assert(frame[5] == baseA + 0x50000U + objSizeA);
  assert(frame[6] == baseB + 0x90000U + 0x08U);

  /* 3. Unknown PC returns REFMAP_ERR_NOT_FOUND. */
  StackFrameSlice_PublishIP(&slice, (uintptr_t)0xBAD00000U);
  assert(StackFrameSlice_WalkRefs(&slice, table, written, fake_lookup, &lk,
                                  scan_only_visitor, NULL,
                                  &scanCtx) == REFMAP_ERR_NOT_FOUND);

  /* 4. Immutable slice skipped by AfterFill, ConsumeDirty, ShouldWalk. */
  StackFrameSlice imm;
  StackFrameSlice_Init(&imm, (uintptr_t)frame, sizeof(frame),
                       STACK_FRAME_SLICE_FLAG_IMMUTABLE);
  StackFrameSlice_PublishIP(&imm, (uintptr_t)0xCAFEBABEU);
  StackFrameSlice_AfterFill(&imm);
  assert(!StackFrameSlice_ShouldWalk(&imm));
  assert(!StackFrameSlice_ConsumeDirty(&imm));
}

static void test_disjoint_and_dos_and_canonical(void) {
  uint8_t buf[64];
  uint32_t w = 99U;

  /* 1. Exact 9-byte DoS input: flags=0, runCount=1, gap=0, refsCount=0x20000000. */
  uint8_t dos9[9] = {0x00, 0x01, 0x00, 0x80, 0x80, 0x80, 0x80, 0x02, 0x00};
  assert(ReferenceMap_Walk(dos9, sizeof(dos9), 0U, (uintptr_t)0x10000U,
                           record_slot, NULL, NULL) == REFMAP_ERR_OVERFLOW);

  /* 2. refsCount > REFMAP_MAX_SLOTS rejected in Encode & sets w = 0. */
  ReferenceMapRun tooMany = {0, REFMAP_MAX_SLOTS + 1U};
  ReferenceMapDesc tooManyDesc = {0, 1, &tooMany, 0, NULL};
  w = 99U;
  assert(ReferenceMap_Encode(&tooManyDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_OVERFLOW);
  assert(w == 0U);

  /* 3. Cumulative slots > REFMAP_MAX_SLOTS rejected in Encode. */
  ReferenceMapRun cumRuns[2] = {{0, REFMAP_MAX_SLOTS}, {0, 1}};
  ReferenceMapDesc cumDesc = {0, 2, cumRuns, 0, NULL};
  w = 99U;
  assert(ReferenceMap_Encode(&cumDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_OVERFLOW);
  assert(w == 0U);

  /* 4. refsCount == 0 rejected in Encode. */
  ReferenceMapRun zeroRun = {0, 0};
  ReferenceMapDesc zeroDesc = {0, 1, &zeroRun, 0, NULL};
  w = 99U;
  assert(ReferenceMap_Encode(&zeroDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_OVERFLOW);
  assert(w == 0U);

  /* 5. Non-monotonic overlapping run (gap < 0 after run 0) rejected. */
  ReferenceMapRun overlapRuns[2] = {{1, 2}, {-1, 1}};
  ReferenceMapDesc overlapDesc = {0, 2, overlapRuns, 0, NULL};
  w = 99U;
  assert(ReferenceMap_Encode(&overlapDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 6. Derived with baseOffset NOT in runs[] rejected. */
  ReferenceMapRun rBase = {0, 1}; /* byte 0 only */
  ReferenceMapDerived dMissing = {8, 8};
  ReferenceMapDesc dMissingDesc = {0, 1, &rBase, 1, &dMissing};
  w = 99U;
  assert(ReferenceMap_Encode(&dMissingDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 7. Derived with derivedDelta == 0 rejected. */
  ReferenceMapDerived dZero = {0, 0};
  ReferenceMapDesc dZeroDesc = {0, 1, &rBase, 1, &dZero};
  w = 99U;
  assert(ReferenceMap_Encode(&dZeroDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 8. Derived overlapping a direct slot rejected. */
  ReferenceMapRun rTwo = {0, 2}; /* bytes 0, 8 */
  ReferenceMapDerived dHitDirect = {0, 8};
  ReferenceMapDesc dHitDesc = {0, 1, &rTwo, 1, &dHitDirect};
  w = 99U;
  assert(ReferenceMap_Encode(&dHitDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 9. Two derived slots overlapping (same derivedOffset) rejected. */
  ReferenceMapDerived dDup[2] = {{0, 16}, {8, 8}};
  ReferenceMapDesc dDupDesc = {0, 1, &rTwo, 2, dDup};
  w = 99U;
  assert(ReferenceMap_Encode(&dDupDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 10. Unaligned derived offset rejected. */
  ReferenceMapDerived dUnalign = {0, 12};
  ReferenceMapDesc dUnalignDesc = {0, 1, &rBase, 1, &dUnalign};
  w = 99U;
  assert(ReferenceMap_Encode(&dUnalignDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  assert(w == 0U);

  /* 11. Unaligned frameBase rejected. */
  assert(ReferenceMap_Encode(&dHitDesc, buf, sizeof(buf), &w) ==
         REFMAP_ERR_FORMAT);
  ReferenceMapRun rOk = {0, 1};
  ReferenceMapDesc okDesc = {0, 1, &rOk, 0, NULL};
  assert(ReferenceMap_Encode(&okDesc, buf, sizeof(buf), &w) == REFMAP_OK);
  assert(ReferenceMap_Walk(buf, w, 0U, (uintptr_t)0x10002U,
                           record_slot, NULL, NULL) == REFMAP_ERR_ARG);

  /* 12. frameSizeBytes > UINTPTR_MAX - frameBase wraparound rejected. */
  assert(ReferenceMap_WalkBounded(buf, w, 0U, UINTPTR_MAX - 7U, 16U,
                                  record_slot, NULL, NULL) == REFMAP_ERR_BOUNDS);

  /* 13. Overlong non-canonical varint (trailing 0x00) rejected. */
  uint8_t overlong[4] = {0x00, 0x81, 0x00, 0x00};
  assert(ReferenceMap_Walk(overlong, sizeof(overlong), 0U, (uintptr_t)0x10000U,
                           record_slot, NULL, NULL) == REFMAP_ERR_FORMAT);

  /* 14. HAS_DERIVED with derivedCount == 0 rejected. */
  uint8_t badDerivedFlag[4] = {REFMAP_FLAG_HAS_DERIVED, 0x01, 0x00, 0x01};
  uint8_t badDerivedCount[5] = {REFMAP_FLAG_HAS_DERIVED, 0x01, 0x00, 0x01, 0x00};
  assert(ReferenceMap_Walk(badDerivedFlag, sizeof(badDerivedFlag), 0U,
                           (uintptr_t)0x10000U, record_slot, NULL, NULL) ==
         REFMAP_ERR_TRUNCATED);
  assert(ReferenceMap_Walk(badDerivedCount, sizeof(badDerivedCount), 0U,
                           (uintptr_t)0x10000U, record_slot, NULL, NULL) ==
         REFMAP_ERR_FORMAT);

  /* 15. runCount == 0 in non-empty stream rejected. */
  uint8_t emptyRuns[2] = {0x00, 0x00};
  assert(ReferenceMap_Walk(emptyRuns, sizeof(emptyRuns), 0U,
                           (uintptr_t)0x10000U, record_slot, NULL, NULL) ==
         REFMAP_ERR_FORMAT);

  /* 16. Zero-capacity buffer sets *outBytesWritten = 0. */
  w = 99U;
  assert(ReferenceMap_Encode(&okDesc, buf, 0U, &w) == REFMAP_ERR_OVERFLOW);
  assert(w == 0U);

  /* 17. NULL slice safety. */
  StackFrameSlice_Init(NULL, 0U, 0U, 0U);
  StackFrameSlice_BeginFill(NULL);
  StackFrameSlice_PublishIP(NULL, 1U);
  StackFrameSlice_AfterFill(NULL);
  assert(!StackFrameSlice_ConsumeDirty(NULL));
  assert(!StackFrameSlice_ShouldWalk(NULL));
  assert(StackFrameSlice_WalkRefs(NULL, NULL, 0U, NULL, NULL, NULL, NULL, NULL) ==
         REFMAP_OK);
}

#ifdef SFS_TEST_TSAN
typedef struct {
  StackFrameSlice slice;
  uintptr_t frame[4];
  uint8_t table[32];
  uint32_t tableSize;
  volatile int done;
} TsanCtx;

static void tsan_noop_slot(void *slotPtr, int32_t byteOff, bool isComp, void *ctx) {
  (void)byteOff;
  (void)isComp;
  (void)ctx;
  uintptr_t v = 0U;
  memcpy(&v, slotPtr, sizeof(v));
  (void)v;
}

static uint32_t tsan_lookup(uintptr_t ip, void *ctx) {
  (void)ctx;
  return (ip == (uintptr_t)0x1234U) ? 0U : REFMAP_EMPTY_OFFSET;
}

static void *tsan_writer(void *arg) {
  TsanCtx *tc = (TsanCtx *)arg;
  for (int i = 0; i < 20000; ++i) {
    StackFrameSlice_BeginFill(&tc->slice);
    StackFrameSlice_PublishIP(&tc->slice, (uintptr_t)0x1234U);
    StackFrameSlice_AfterFill(&tc->slice);
    (void)StackFrameSlice_ConsumeDirty(&tc->slice);
  }
  __atomic_store_n(&tc->done, 1, __ATOMIC_RELEASE);
  return NULL;
}

static void *tsan_reader(void *arg) {
  TsanCtx *tc = (TsanCtx *)arg;
  while (!__atomic_load_n(&tc->done, __ATOMIC_ACQUIRE)) {
    if (StackFrameSlice_ShouldWalk(&tc->slice)) {
      int rc = StackFrameSlice_WalkRefs(&tc->slice, tc->table, tc->tableSize,
                                        tsan_lookup, NULL, tsan_noop_slot,
                                        NULL, NULL);
      assert(rc == REFMAP_OK);
    }
  }
  return NULL;
}

static void test_tsan_concurrency(void) {
  TsanCtx tc;
  memset(&tc, 0, sizeof(tc));
  ReferenceMapRun run = {0, 2};
  ReferenceMapDesc desc = {0, 1, &run, 0, NULL};
  assert(ReferenceMap_Encode(&desc, tc.table, sizeof(tc.table),
                             &tc.tableSize) == REFMAP_OK);
  tc.frame[0] = 0x1000U;
  tc.frame[1] = 0x2000U;
  StackFrameSlice_Init(&tc.slice, (uintptr_t)tc.frame, sizeof(tc.frame),
                       STACK_FRAME_SLICE_FLAG_NONE);

  pthread_t w, r1, r2;
  assert(pthread_create(&w, NULL, tsan_writer, &tc) == 0);
  assert(pthread_create(&r1, NULL, tsan_reader, &tc) == 0);
  assert(pthread_create(&r2, NULL, tsan_reader, &tc) == 0);
  pthread_join(w, NULL);
  pthread_join(r1, NULL);
  pthread_join(r2, NULL);
}
#endif

int main(void) {
  test_empty_and_sentinels();
  test_offset_zero_valid_and_monotonic_runs();
  test_compressed_refs_and_derived_rejection();
  test_multi_object_different_deltas_and_one_past_end();
  test_disjoint_and_dos_and_canonical();
#ifdef SFS_TEST_TSAN
  test_tsan_concurrency();
#endif
  printf("ALL StackFrameSlice & ReferenceMap tests PASSED\n");
  return 0;
}
