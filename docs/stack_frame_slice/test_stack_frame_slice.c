/*
 * test_stack_frame_slice.c - Standalone unit tests for ReferenceMap & StackFrameSlice.
 *
 * License: Apache-2.0
 */

#include "ReferenceMap.h"
#include "StackFrameSlice.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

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

static void record_derived(void **derivedSlotPtr, void **baseSlotPtr,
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

static void test_empty_map(void) {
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
}

static void test_roundtrip_and_negative_gaps(void) {
  /* Table byte 0 reserved for empty-map sentinel. */
  uint8_t table[128];
  memset(table, 0, sizeof(table));
  ReferenceMapRun runs[] = {
      {2, 3},   /* slots 2, 3, 4 (bytes 16, 24, 32) */
      {-4, 2},  /* cursor was 5 -> 1: slots 1, 2 (bytes 8, 16) */
      {5, 1},   /* cursor was 3 -> 8: slot 8 (byte 64) */
  };
  ReferenceMapDerived derived[] = {
      {16, 40},  /* base=16, derived=56 */
      {64, -24}, /* base=64, derived=40 */
  };
  ReferenceMapDesc desc = {
      .flags = 0,
      .runCount = 3,
      .runs = runs,
      .derivedCount = 2,
      .derived = derived,
  };
  uint32_t written = 0U;
  assert(ReferenceMap_Encode(&desc, table + 1, sizeof(table) - 1, &written) ==
         REFMAP_OK);
  assert(written > 0U);

  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(table, 1U + written, 1U, (uintptr_t)0x10000U,
                           record_slot, record_derived, &ctx) == REFMAP_OK);

  int32_t expSlots[] = {16, 24, 32, 8, 16, 64};
  assert(ctx.count == 6U);
  for (uint32_t i = 0; i < 6U; ++i) {
    assert(ctx.offsets[i] == expSlots[i]);
    assert(!ctx.compressed[i]);
  }
  assert(ctx.derivedCount == 2U);
  assert(ctx.derivedBase[0] == 16 && ctx.derivedOff[0] == 56);
  assert(ctx.derivedBase[1] == 64 && ctx.derivedOff[1] == 40);
}

static void test_compressed_refs(void) {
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
  assert(ReferenceMap_Encode(&desc, table + 1, sizeof(table) - 1, &written) ==
         REFMAP_OK);

  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(table, 1U + written, 1U, (uintptr_t)0x20000U,
                           record_slot, record_derived, &ctx) == REFMAP_OK);
  int32_t exp[] = {0, 4, 20, 24};
  assert(ctx.count == 4U);
  for (uint32_t i = 0; i < 4U; ++i) {
    assert(ctx.offsets[i] == exp[i]);
    assert(ctx.compressed[i]);
  }
}

static void test_error_bounds(void) {
  uint8_t tiny[2] = {0x00, 0x01};
  assert(ReferenceMap_Walk(tiny, sizeof(tiny), 2U, 0U, record_slot,
                           record_derived, NULL) == REFMAP_ERR_BOUNDS);
  assert(ReferenceMap_Walk(tiny, sizeof(tiny), 1U, 0U, record_slot,
                           record_derived, NULL) == REFMAP_ERR_TRUNCATED);
  ReferenceMapRun run = {1, 1};
  ReferenceMapDesc desc = {0, 1, &run, 0, NULL};
  uint32_t written = 0U;
  assert(ReferenceMap_Encode(&desc, tiny, 2U, &written) == REFMAP_ERR_OVERFLOW);
}

typedef struct {
  uintptr_t lookupIP;
  uint32_t lookupOff;
} FakeLookup;

static uint32_t fake_lookup(uintptr_t ip, void *ctx) {
  const FakeLookup *fl = (const FakeLookup *)ctx;
  return (ip == fl->lookupIP) ? fl->lookupOff : REFMAP_EMPTY_OFFSET;
}

typedef struct {
  uintptr_t delta;
  uint32_t visited;
  uintptr_t seenSum;
} MoveCtx;

static void scan_only_visitor(void *slotPtr, int32_t byteOffset,
                              bool isCompressed, void *ctx) {
  (void)byteOffset;
  (void)isCompressed;
  MoveCtx *m = (MoveCtx *)ctx;
  uintptr_t val = *(uintptr_t *)slotPtr;
  m->seenSum += val;
  m->visited++;
}

static void relocate_visitor(void *slotPtr, int32_t byteOffset,
                             bool isCompressed, void *ctx) {
  (void)byteOffset;
  (void)isCompressed;
  MoveCtx *m = (MoveCtx *)ctx;
  uintptr_t *slot = (uintptr_t *)slotPtr;
  if (*slot != 0U) {
    *slot += m->delta;
  }
  m->visited++;
}

static void relocate_derived_visitor(void **derivedSlotPtr, void **baseSlotPtr,
                                     int32_t derivedOffset, int32_t baseOffset,
                                     void *ctx) {
  (void)baseSlotPtr;
  (void)derivedOffset;
  (void)baseOffset;
  MoveCtx *m = (MoveCtx *)ctx;
  uintptr_t *dSlot = (uintptr_t *)derivedSlotPtr;
  *dSlot += m->delta;
}

static void test_stack_frame_slice_lifecycle(void) {
  /* Frame with 8 pointer slots (64 bytes). Fill sentinel values BEFORE Init
   * to verify Init does NOT zero the payload. */
  uintptr_t frame[8];
  for (int i = 0; i < 8; ++i) frame[i] = 0xDEAD0000U + (uintptr_t)i;
  frame[1] = 0x1000U; /* base obj A */
  frame[2] = 0x2000U; /* base obj B */
  frame[5] = 0x1018U; /* derived ptr = base A + 0x18 */

  uint8_t table[64];
  memset(table, 0, sizeof(table));
  ReferenceMapRun runs[] = {{1, 2}}; /* slots 1, 2 (bytes 8, 16) */
  ReferenceMapDerived derived[] = {{8, 32}}; /* base byte 8 -> derived byte 40 (slot 5) */
  ReferenceMapDesc desc = {0, 1, runs, 1, derived};
  uint32_t written = 0U;
  assert(ReferenceMap_Encode(&desc, table + 1, sizeof(table) - 1, &written) ==
         REFMAP_OK);

  FakeLookup lk = {(uintptr_t)0xCAFEBABEU, 1U};
  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)frame, sizeof(frame),
                       STACK_FRAME_SLICE_FLAG_NONE);
  /* Uninitialized slice (ip == 0) must NOT be walked and payload not zeroed. */
  assert(!StackFrameSlice_ShouldWalk(&slice));
  assert(frame[0] == 0xDEAD0000U);

  MoveCtx scanCtx = {0U, 0U, 0U};
  assert(StackFrameSlice_WalkRefs(&slice, table, 1U + written, fake_lookup, &lk,
                                  scan_only_visitor, NULL,
                                  &scanCtx) == REFMAP_OK);
  assert(scanCtx.visited == 0U);

  /* Publish IP with release fence and mark dirty via AfterFill. */
  StackFrameSlice_PublishIP(&slice, (uintptr_t)0xCAFEBABEU);
  StackFrameSlice_AfterFill(&slice);
  assert(StackFrameSlice_ShouldWalk(&slice));
  assert((atomic_load(&slice.flags) & STACK_FRAME_SLICE_FLAG_DIRTY) != 0U);

  /* 1. Read-only scan mode (Commix/Immix). */
  assert(StackFrameSlice_WalkRefs(&slice, table, 1U + written, fake_lookup, &lk,
                                  scan_only_visitor, NULL,
                                  &scanCtx) == REFMAP_OK);
  assert(scanCtx.visited == 2U);
  assert(scanCtx.seenSum == 0x3000U);
  assert(frame[1] == 0x1000U && frame[2] == 0x2000U && frame[5] == 0x1018U);

  /* 2. In-place relocating mode (Helix) including derived pointer update. */
  MoveCtx moveCtx = {0x50000U, 0U, 0U};
  assert(StackFrameSlice_WalkRefs(&slice, table, 1U + written, fake_lookup, &lk,
                                  relocate_visitor, relocate_derived_visitor,
                                  &moveCtx) == REFMAP_OK);
  assert(moveCtx.visited == 2U);
  assert(frame[1] == 0x51000U);
  assert(frame[2] == 0x52000U);
  assert(frame[5] == 0x51018U);

  /* Immutable slice must be skipped by both AfterFill and ShouldWalk. */
  StackFrameSlice imm;
  StackFrameSlice_Init(&imm, (uintptr_t)frame, sizeof(frame),
                       STACK_FRAME_SLICE_FLAG_IMMUTABLE);
  StackFrameSlice_PublishIP(&imm, (uintptr_t)0xCAFEBABEU);
  StackFrameSlice_AfterFill(&imm);
  assert(!StackFrameSlice_ShouldWalk(&imm));
  assert((atomic_load(&imm.flags) & STACK_FRAME_SLICE_FLAG_DIRTY) == 0U);
}


static uint32_t g_visitOrder = 0U;
static uint32_t g_slotOrder = 0U;
static uint32_t g_derivedOrder = 0U;

static void order_slot(void *slotPtr, int32_t byteOffset, bool isCompressed, void *ctx) {
  (void)slotPtr; (void)byteOffset; (void)isCompressed; (void)ctx;
  g_slotOrder = ++g_visitOrder;
}

static void order_derived(void **d, void **b, int32_t doff, int32_t boff, void *ctx) {
  (void)d; (void)b; (void)doff; (void)boff; (void)ctx;
  g_derivedOrder = ++g_visitOrder;
}

static void test_review_edge_cases(void) {
  /* 1. Reserved flag bits rejected on both encode & walk. */
  ReferenceMapRun r = {0, 1};
  ReferenceMapDesc badDesc = {0x04U, 1, &r, 0, NULL};
  uint8_t buf[32];
  uint32_t w = 0U;
  assert(ReferenceMap_Encode(&badDesc, buf, sizeof(buf), &w) == REFMAP_ERR_FORMAT);
  uint8_t badEntry[4] = {0x00, 0x04, 0x01, 0x00};
  assert(ReferenceMap_Walk(badEntry, sizeof(badEntry), 1U, 0U, record_slot,
                           record_derived, NULL) == REFMAP_ERR_FORMAT);

  /* 2. Truncated mid-varint (continuation bit set at end of buffer). */
  uint8_t trunc[3] = {0x00, 0x00, 0x80};
  assert(ReferenceMap_Walk(trunc, sizeof(trunc), 1U, 0U, record_slot,
                           record_derived, NULL) == REFMAP_ERR_TRUNCATED);

  /* 3. 5-byte overflowing varint (byte 4 has bits in 0xF0). */
  uint8_t ovf[7] = {0x00, 0x00, 0x80, 0x80, 0x80, 0x80, 0x10};
  assert(ReferenceMap_Walk(ovf, sizeof(ovf), 1U, 0U, record_slot,
                           record_derived, NULL) == REFMAP_ERR_OVERFLOW);

  /* 4. Derived offset int32_t overflow (INT32_MAX + 1). */
  uint8_t table[64];
  memset(table, 0, sizeof(table));
  ReferenceMapDerived ovfD = {2147483647, 1};
  ReferenceMapDesc dDesc = {0, 0, NULL, 1, &ovfD};
  assert(ReferenceMap_Encode(&dDesc, table + 1, sizeof(table) - 1, &w) == REFMAP_OK);
  assert(ReferenceMap_Walk(table, 1U + w, 1U, (uintptr_t)0x10000U,
                           record_slot, record_derived, NULL) == REFMAP_ERR_OVERFLOW);

  /* 5. INT32_MIN / INT32_MAX zigzag round-trip (base=INT32_MIN, delta=INT32_MAX). */
  ReferenceMapDerived limD = {(-2147483647 - 1), 2147483647};
  ReferenceMapDesc lDesc = {0, 0, NULL, 1, &limD};
  assert(ReferenceMap_Encode(&lDesc, table + 1, sizeof(table) - 1, &w) == REFMAP_OK);
  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(table, 1U + w, 1U, (uintptr_t)0x100000000ULL,
                           record_slot, record_derived, &ctx) == REFMAP_OK);
  assert(ctx.derivedCount == 1U);
  assert(ctx.derivedBase[0] == (-2147483647 - 1));
  assert(ctx.derivedOff[0] == -1);

  /* 6. Direct slots strictly visited before derived pointers. */
  g_visitOrder = g_slotOrder = g_derivedOrder = 0U;
  ReferenceMapRun ordRun = {0, 1};
  ReferenceMapDerived ordD = {0, 8};
  ReferenceMapDesc ordDesc = {0, 1, &ordRun, 1, &ordD};
  assert(ReferenceMap_Encode(&ordDesc, table + 1, sizeof(table) - 1, &w) == REFMAP_OK);
  assert(ReferenceMap_Walk(table, 1U + w, 1U, (uintptr_t)0x20000U,
                           order_slot, order_derived, NULL) == REFMAP_OK);
  assert(g_slotOrder == 1U && g_derivedOrder == 2U);

  /* 7. NULL slice safety. */
  StackFrameSlice_Init(NULL, 0U, 0U, 0U);
  StackFrameSlice_PublishIP(NULL, 1U);
  StackFrameSlice_AfterFill(NULL);
  assert(!StackFrameSlice_ShouldWalk(NULL));
  assert(StackFrameSlice_WalkRefs(NULL, NULL, 0U, NULL, NULL, NULL, NULL, NULL) ==
         REFMAP_OK);
}


static void test_adversarial_cases(void) {
  uint8_t table[64];
  memset(table, 0, sizeof(table));
  uint32_t w = 0U;

  /* 1. Huge refsCount overflow/DoS caught in O(1) before invoking visitor. */
  ReferenceMapRun hugeRun = {0, 0xFFFFFFFFU};
  ReferenceMapDesc hugeDesc = {0, 1, &hugeRun, 0, NULL};
  assert(ReferenceMap_Encode(&hugeDesc, table + 1, sizeof(table) - 1, &w) == REFMAP_OK);
  RecordCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  assert(ReferenceMap_Walk(table, 1U + w, 1U, (uintptr_t)0x10000U,
                           record_slot, record_derived, &ctx) == REFMAP_ERR_OVERFLOW);
  assert(ctx.count == 0U);

  /* 2. Huge runCount header with tiny buffer rejected in O(1). */
  uint8_t dosHdr[5] = {0x00, 0x00, 0xFF, 0xFF, 0x01};
  assert(ReferenceMap_Walk(dosHdr, sizeof(dosHdr), 1U, 0U,
                           record_slot, record_derived, NULL) == REFMAP_ERR_TRUNCATED);

  /* 3. Zero-capacity buffer on non-empty encode -> REFMAP_ERR_OVERFLOW; empty + NULL -> OK. */
  ReferenceMapRun r1 = {0, 1};
  ReferenceMapDesc ne = {0, 1, &r1, 0, NULL};
  assert(ReferenceMap_Encode(&ne, table, 0U, &w) == REFMAP_ERR_OVERFLOW);
  ReferenceMapDesc empty = {0, 0, NULL, 0, NULL};
  assert(ReferenceMap_Encode(&empty, NULL, 0U, &w) == REFMAP_OK);
  assert(w == 0U);

  /* 4. WalkBounded rejects out-of-bounds direct and derived slots. */
  ReferenceMapRun oobRun = {2, 1}; /* byte offset 16 */
  ReferenceMapDesc oobDesc = {0, 1, &oobRun, 0, NULL};
  assert(ReferenceMap_Encode(&oobDesc, table + 1, sizeof(table) - 1, &w) == REFMAP_OK);
  assert(ReferenceMap_WalkBounded(table, 1U + w, 1U, (uintptr_t)0x10000U, 16U,
                                  record_slot, NULL, &ctx) == REFMAP_ERR_BOUNDS);
  assert(ReferenceMap_WalkBounded(table, 1U + w, 1U, (uintptr_t)0x10000U, 24U,
                                  record_slot, NULL, &ctx) == REFMAP_OK);

  /* 5. Walk with both visitors NULL still validates stream cleanly. */
  assert(ReferenceMap_WalkBounded(table, 1U + w, 1U, (uintptr_t)0x10000U, 24U,
                                  NULL, NULL, NULL) == REFMAP_OK);

  /* 6. StackFrameSlice WalkRefs rejects out-of-bounds slot via frameSizeBytes. */
  uintptr_t smallFrame[2] = {0x1111U, 0x2222U};
  StackFrameSlice s;
  StackFrameSlice_Init(&s, (uintptr_t)smallFrame, sizeof(smallFrame),
                       STACK_FRAME_SLICE_FLAG_NONE);
  StackFrameSlice_PublishIP(&s, (uintptr_t)0xABCDU);
  FakeLookup lk = {(uintptr_t)0xABCDU, 1U};
  assert(StackFrameSlice_WalkRefs(&s, table, 1U + w, fake_lookup, &lk,
                                  scan_only_visitor, NULL, &ctx) == REFMAP_ERR_BOUNDS);

  /* 7. Negative slot offset rejected by WalkBounded. */
  ReferenceMapRun negRun = {-1, 1};
  ReferenceMapDesc negDesc = {0, 1, &negRun, 0, NULL};
  assert(ReferenceMap_Encode(&negDesc, table + 1, sizeof(table) - 1, &w) == REFMAP_OK);
  assert(ReferenceMap_WalkBounded(table, 1U + w, 1U, (uintptr_t)0x10000U, 64U,
                                  record_slot, NULL, &ctx) == REFMAP_ERR_BOUNDS);
}

int main(void) {
  test_empty_map();
  test_roundtrip_and_negative_gaps();
  test_compressed_refs();
  test_error_bounds();
  test_stack_frame_slice_lifecycle();
  test_review_edge_cases();
  test_adversarial_cases();
  printf("ALL StackFrameSlice & ReferenceMap tests PASSED\n");
  return 0;
}
