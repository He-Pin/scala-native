/*
 * test_delimcc_shims.c - End-to-end verification of HelixDelimccOneshot and
 * HelixDelimccMultishot StackFrameSlice v2 integration shims.
 *
 * License: Apache-2.0
 */

#include "HelixDelimccMultishot.h"
#include "HelixDelimccOneshot.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- Fake safepoint lookup & ReferenceMap v2 fixtures ---- */

#define IP_LEAF_REC   ((uintptr_t)0x00401000U)
#define IP_CALLER     ((uintptr_t)0x00402000U)
#define IP_UNKNOWN    ((uintptr_t)0x00409999U)

#define FRAME_SIZE_BYTES      ((uint32_t)64U)
#define CALLER_SP_DELTA_BYTES ((uint32_t)64U)
#define RET_ADDR_OFFSET       (48)
#define CSR0_SAVE_OFFSET      (40)

typedef struct {
  uint32_t recMapOffset;
  uint32_t callerMapOffset;
} TestLookupCtx;

static StackFrameLookupStatus test_lookup(uintptr_t strippedIP,
                                          SafepointFrameInfo *outInfo,
                                          void *ctx) {
  const TestLookupCtx *lc = (const TestLookupCtx *)ctx;
  memset(outInfo, 0, sizeof(*outInfo));
  if (strippedIP == IP_LEAF_REC) {
    outInfo->mapOffset = lc->recMapOffset;
    outInfo->frameSizeBytes = FRAME_SIZE_BYTES;
    outInfo->callerSpDeltaBytes = CALLER_SP_DELTA_BYTES;
    outInfo->returnAddrOffset = RET_ADDR_OFFSET;
    outInfo->csrPresentMask = 1U;
    outInfo->csrSaveOffsets[0] = CSR0_SAVE_OFFSET;
    return SFS_LOOKUP_EXACT;
  }
  if (strippedIP == IP_CALLER) {
    outInfo->mapOffset = lc->callerMapOffset;
    outInfo->frameSizeBytes = FRAME_SIZE_BYTES;
    outInfo->callerSpDeltaBytes = CALLER_SP_DELTA_BYTES;
    outInfo->returnAddrOffset = RET_ADDR_OFFSET;
    outInfo->csrPresentMask = 0U;
    return SFS_LOOKUP_EXACT;
  }
  return SFS_LOOKUP_UNKNOWN;
}

typedef struct {
  uint32_t count;
  uintptr_t values[64];
  uint32_t derivedCount;
  uintptr_t derivedAfter[16];
  uintptr_t relocateDelta;
  bool doRelocate;
} TestVisitCtx;

static void test_slot_visitor(void *slotPtr,
                              int32_t location,
                              bool isNarrow,
                              bool isReg,
                              void *ctx) {
  (void)location;
  (void)isNarrow;
  (void)isReg;
  TestVisitCtx *vc = (TestVisitCtx *)ctx;
  uintptr_t val = SFS_LoadPtrSlot(slotPtr);
  if (vc->count < 64U) {
    vc->values[vc->count] = val;
  }
  vc->count++;
  if (vc->doRelocate && val != (uintptr_t)0U) {
    SFS_StorePtrSlot(slotPtr, val + vc->relocateDelta);
  }
}

static void test_derived_observer(void *derivedSlotPtr,
                                  void *baseSlotPtr,
                                  int32_t derivedLocation,
                                  bool derivedIsReg,
                                  int32_t baseLocation,
                                  bool baseIsReg,
                                  void *ctx) {
  (void)baseSlotPtr;
  (void)derivedLocation;
  (void)derivedIsReg;
  (void)baseLocation;
  (void)baseIsReg;
  TestVisitCtx *vc = (TestVisitCtx *)ctx;
  if (vc->derivedCount < 16U) {
    vc->derivedAfter[vc->derivedCount] = SFS_LoadPtrSlot(derivedSlotPtr);
  }
  vc->derivedCount++;
}

typedef struct {
  uint32_t calls;
  void *lastSlice;
  void *lastParent;
} TestWbCtx;

static void test_wb(void *sliceObj, void *parentSliceObj, void *ctx) {
  TestWbCtx *wb = (TestWbCtx *)ctx;
  wb->calls++;
  wb->lastSlice = sliceObj;
  wb->lastParent = parentSliceObj;
}

static uint32_t build_test_refmap_table(uint8_t *table,
                                        uint32_t cap,
                                        TestLookupCtx *outCtx) {
  uint8_t scratch[2048];
  uint32_t pos = 0U;

  /* Recursive frame map:
   * - direct stack slot at offset 8 (base obj)
   * - direct CSR reg 0
   * - derived stack slot at offset 16 derived from stack offset 8
   */
  int32_t recDirectOffsets[1] = {8};
  ReferenceMapRawDerived recDerived[1];
  memset(recDerived, 0, sizeof(recDerived));
  recDerived[0].derivedIsReg = false;
  recDerived[0].slotOffsetBytes = 16;
  recDerived[0].baseIsReg = false;
  recDerived[0].baseOffsetBytes = 8;

  ReferenceMapRawDesc recDesc;
  memset(&recDesc, 0, sizeof(recDesc));
  recDesc.flags = 0U;
  recDesc.directStackCount = 1U;
  recDesc.directStackOffsetsBytes = recDirectOffsets;
  recDesc.directRegMask = 1U; /* CSR 0 */
  recDesc.derivedCount = 1U;
  recDesc.derived = recDerived;

  uint32_t written = 0U;
  int rc = ReferenceMap_NormalizeAndEncode(&recDesc,
                                           scratch,
                                           (uint32_t)sizeof(scratch),
                                           table + pos,
                                           cap - pos,
                                           &written);
  assert(rc == REFMAP_OK);
  outCtx->recMapOffset = pos;
  pos += written;

  /* Caller frame map: direct stack slots at offsets 8 and 24. */
  int32_t callerDirectOffsets[2] = {8, 24};
  ReferenceMapRawDesc callerDesc;
  memset(&callerDesc, 0, sizeof(callerDesc));
  callerDesc.flags = 0U;
  callerDesc.directStackCount = 2U;
  callerDesc.directStackOffsetsBytes = callerDirectOffsets;
  callerDesc.directRegMask = 0U;
  callerDesc.derivedCount = 0U;
  callerDesc.derived = NULL;

  written = 0U;
  rc = ReferenceMap_NormalizeAndEncode(&callerDesc,
                                       scratch,
                                       (uint32_t)sizeof(scratch),
                                       table + pos,
                                       cap - pos,
                                       &written);
  assert(rc == REFMAP_OK);
  outCtx->callerMapOffset = pos;
  pos += written;
  return pos;
}

/* Populate a 3-frame stack: [IP_LEAF_REC] -> [IP_LEAF_REC] -> [IP_CALLER]. */
static void populate_3frame_stack(uint8_t *base,
                                  uintptr_t objBaseTag,
                                  uintptr_t *outTopCsr0) {
  memset(base, 0, (size_t)FRAME_SIZE_BYTES * 3U);

  /* Frame 0 (top, IP_LEAF_REC) */
  uint8_t *f0 = base;
  uintptr_t obj0 = objBaseTag + 0x100U;
  SFS_StorePtrSlot(f0 + 8, obj0);
  SFS_StorePtrSlot(f0 + 16, obj0 + 0x20U); /* derived */
  SFS_StorePtrSlot(f0 + CSR0_SAVE_OFFSET, objBaseTag + 0x150U); /* saved CSR0 for frame 1 */
  SFS_StorePtrSlot(f0 + RET_ADDR_OFFSET, IP_LEAF_REC);

  /* Frame 1 (recursive, identical strippedIP = IP_LEAF_REC) */
  uint8_t *f1 = base + FRAME_SIZE_BYTES;
  uintptr_t obj1 = objBaseTag + 0x200U;
  SFS_StorePtrSlot(f1 + 8, obj1);
  SFS_StorePtrSlot(f1 + 16, obj1 + 0x30U); /* derived */
  SFS_StorePtrSlot(f1 + CSR0_SAVE_OFFSET, objBaseTag + 0x250U);
  SFS_StorePtrSlot(f1 + RET_ADDR_OFFSET, IP_CALLER);

  /* Frame 2 (bottom, IP_CALLER) */
  uint8_t *f2 = base + (size_t)FRAME_SIZE_BYTES * 2U;
  SFS_StorePtrSlot(f2 + 8, objBaseTag + 0x300U);
  SFS_StorePtrSlot(f2 + 24, objBaseTag + 0x310U);
  SFS_StorePtrSlot(f2 + RET_ADDR_OFFSET, (uintptr_t)0U);

  *outTopCsr0 = objBaseTag + 0x050U;
}

/* ---- Oneshot Tests ---- */

static void test_oneshot_null_and_bounds(const uint8_t *table,
                                         uint32_t tableSize,
                                         TestLookupCtx *lc) {
  uint32_t walked = 99U;
  HelixDelimccOneshot_Destroy(NULL);
  HelixDelimccOneshot_Resume(NULL);
  HelixDelimccOneshot_VisitHeaderRefs(NULL, test_slot_visitor, NULL);
  assert(HelixDelimccOneshot_Park(NULL, 0U, 0U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_OK);
  assert(HelixDelimccOneshot_ScanSTW(NULL, table, tableSize, test_lookup, lc,
                                     NULL, NULL, test_slot_visitor, NULL, NULL,
                                     &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(HelixDelimccOneshot_RelocateSTW(NULL, table, tableSize, test_lookup, lc,
                                         NULL, NULL, test_slot_visitor, NULL, NULL,
                                         &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(HelixDelimccOneshot_WalkConcurrent(NULL, table, tableSize, test_lookup, lc,
                                            NULL, NULL, REFMAP_WALK_SCAN_ONLY,
                                            test_slot_visitor, NULL, NULL,
                                            &walked) == REFMAP_OK);
  assert(walked == 0U);

  StackFrameSlice *s = HelixDelimccOneshot_Create();
  assert(s != NULL);
  assert(HelixDelimccOneshot_Park(s, 0U, 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(HelixDelimccOneshot_Park(s, 64U, 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS); /* span == 0 */
  assert(HelixDelimccOneshot_Park(s, 128U, 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(HelixDelimccOneshot_Park(s, 64U, 128U, 0U, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG); /* ip == 0 */
  assert(HelixDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 1U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert((s->flags & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);

  /* Reject Park while PUBLISHED, GC_BUSY, MODIFYING, or IMMUTABLE. */
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_PUBLISHED);
  assert(HelixDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_GC_BUSY);
  assert(HelixDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_MODIFYING);
  assert(HelixDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_FLAG_IMMUTABLE | SFS_STATE_PUBLISHED);
  assert(HelixDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  HelixDelimccOneshot_Resume(s); /* no-op on IMMUTABLE */
  assert((s->flags & SFS_FLAG_IMMUTABLE) != 0U);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_UNPUBLISHED);
  HelixDelimccOneshot_Resume(s); /* no-op on UNPUBLISHED */
  HelixDelimccOneshot_Destroy(s);
}

static void test_oneshot_end_to_end(const uint8_t *table,
                                    uint32_t tableSize,
                                    TestLookupCtx *lc) {
  enum { NUM_COROS = 3 };
  uint8_t *stacks[NUM_COROS];
  StackFrameSlice *slices[NUM_COROS];
  uintptr_t topCsr0[NUM_COROS];
  uintptr_t dummyParent = (uintptr_t)0xCAFE0000U;
  const uintptr_t relocDelta = (uintptr_t)0x100000U;

  for (int i = 0; i < NUM_COROS; ++i) {
    stacks[i] = (uint8_t *)malloc((size_t)FRAME_SIZE_BYTES * 3U);
    assert(stacks[i] != NULL);
    populate_3frame_stack(stacks[i],
                          (uintptr_t)0x20000000U + (uintptr_t)i * 0x1000U,
                          &topCsr0[i]);
    slices[i] = HelixDelimccOneshot_Create();
    assert(slices[i] != NULL);

    uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
    memset(csrSlots, 0, sizeof(csrSlots));
    csrSlots[0] = topCsr0[i];

    TestWbCtx wb;
    memset(&wb, 0, sizeof(wb));
    void *parentPtr = (i == 0) ? (void *)dummyParent : (void *)slices[i - 1];
    int rc = HelixDelimccOneshot_Park(
        slices[i],
        (uintptr_t)stacks[i],
        (uintptr_t)(stacks[i] + (size_t)FRAME_SIZE_BYTES * 3U),
        IP_LEAF_REC,
        1U,
        csrSlots,
        parentPtr,
        test_wb,
        &wb);
    assert(rc == REFMAP_OK);
    assert((slices[i]->flags & SFS_FLAG_INLINE_PAYLOAD) == 0U);
    assert((slices[i]->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
    assert((slices[i]->flags & SFS_FLAG_DIRTY) != 0U);
    assert(wb.calls == 1U);
    assert(wb.lastSlice == (void *)slices[i]);
    assert(wb.lastParent == parentPtr);
  }

  /* Scan all 3 suspended stacks read-only, then relocate all roots. */
  for (int i = 0; i < NUM_COROS; ++i) {
    uintptr_t baseTag = (uintptr_t)0x20000000U + (uintptr_t)i * 0x1000U;
    uint32_t walked = 0U;

    TestVisitCtx vc;
    memset(&vc, 0, sizeof(vc));
    int rc = HelixDelimccOneshot_ScanSTW(slices[i], table, tableSize,
                                         test_lookup, lc, NULL, NULL,
                                         test_slot_visitor, NULL, &vc, &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    /* Frame 0: stack[8] + csr0; Frame 1: stack[8] + csr0; Frame 2: stack[8] + stack[24]. */
    assert(vc.count == 6U);
    assert(vc.values[0] == baseTag + 0x100U);
    assert(vc.values[1] == baseTag + 0x050U);
    assert(vc.values[2] == baseTag + 0x200U);
    assert(vc.values[3] == baseTag + 0x150U);
    assert(vc.values[4] == baseTag + 0x300U);
    assert(vc.values[5] == baseTag + 0x310U);

    /* Relocate STW: verify zero pinning — every direct, CSR, and derived slot moves! */
    memset(&vc, 0, sizeof(vc));
    vc.doRelocate = true;
    vc.relocateDelta = relocDelta;
    walked = 0U;
    rc = HelixDelimccOneshot_RelocateSTW(slices[i], table, tableSize,
                                         test_lookup, lc, NULL, NULL,
                                         test_slot_visitor, test_derived_observer,
                                         &vc, &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    assert(vc.count == 6U);
    assert(vc.derivedCount == 2U);
    assert(SFS_LoadPtrSlot(stacks[i] + 8) == baseTag + 0x100U + relocDelta);
    assert(SFS_LoadPtrSlot(stacks[i] + 16) == baseTag + 0x120U + relocDelta);
    assert(slices[i]->topRegSaveSlots[0] == baseTag + 0x050U + relocDelta);
    assert(SFS_LoadPtrSlot(stacks[i] + FRAME_SIZE_BYTES + 8) == baseTag + 0x200U + relocDelta);
    assert(SFS_LoadPtrSlot(stacks[i] + FRAME_SIZE_BYTES + 16) == baseTag + 0x230U + relocDelta);
    assert(SFS_LoadPtrSlot(stacks[i] + CSR0_SAVE_OFFSET) == baseTag + 0x150U + relocDelta);
    assert(SFS_LoadPtrSlot(stacks[i] + (size_t)FRAME_SIZE_BYTES * 2U + 8) == baseTag + 0x300U + relocDelta);
    assert(SFS_LoadPtrSlot(stacks[i] + (size_t)FRAME_SIZE_BYTES * 2U + 24) == baseTag + 0x310U + relocDelta);

    /* Concurrent scan sees relocated roots and leaves slice PUBLISHED. */
    memset(&vc, 0, sizeof(vc));
    walked = 0U;
    rc = HelixDelimccOneshot_WalkConcurrent(slices[i], table, tableSize,
                                            test_lookup, lc, NULL, NULL,
                                            REFMAP_WALK_SCAN_ONLY,
                                            test_slot_visitor, NULL, &vc,
                                            &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    assert(vc.count == 6U);
    assert(vc.values[0] == baseTag + 0x100U + relocDelta);
    assert((slices[i]->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);

    /* Header ref visit on coroutine 0 relocates parentSliceObj. */
    if (i == 0) {
      TestVisitCtx hvc;
      memset(&hvc, 0, sizeof(hvc));
      hvc.doRelocate = true;
      hvc.relocateDelta = 0x40U;
      HelixDelimccOneshot_VisitHeaderRefs(slices[0], test_slot_visitor, &hvc);
      assert(hvc.count == 1U);
      assert((uintptr_t)slices[0]->parentSliceObj == dummyParent + 0x40U);
    }

    /* Resume unpublishes with zero write-barrier traffic; subsequent scan walks 0 frames. */
    HelixDelimccOneshot_Resume(slices[i]);
    assert((slices[i]->flags & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);
    assert(slices[i]->ip == (uintptr_t)0U);
    walked = 99U;
    rc = HelixDelimccOneshot_ScanSTW(slices[i], table, tableSize,
                                     test_lookup, lc, NULL, NULL,
                                     test_slot_visitor, NULL, &vc, &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 0U);
  }

  /* Re-park coroutine 0 with fresh stack values to verify reuse across suspend cycles. */
  uintptr_t freshTag = (uintptr_t)0x30000000U;
  populate_3frame_stack(stacks[0], freshTag, &topCsr0[0]);
  uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
  memset(csrSlots, 0, sizeof(csrSlots));
  csrSlots[0] = topCsr0[0];
  assert(HelixDelimccOneshot_Park(
             slices[0],
             (uintptr_t)stacks[0],
             (uintptr_t)(stacks[0] + (size_t)FRAME_SIZE_BYTES * 3U),
             IP_LEAF_REC,
             1U,
             csrSlots,
             NULL,
             NULL,
             NULL) == REFMAP_OK);
  TestVisitCtx vc;
  memset(&vc, 0, sizeof(vc));
  uint32_t walked = 0U;
  assert(HelixDelimccOneshot_ScanSTW(slices[0], table, tableSize,
                                     test_lookup, lc, NULL, NULL,
                                     test_slot_visitor, NULL, &vc, &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(vc.values[0] == freshTag + 0x100U);
  HelixDelimccOneshot_Resume(slices[0]);

  for (int i = 0; i < NUM_COROS; ++i) {
    HelixDelimccOneshot_Destroy(slices[i]);
    free(stacks[i]);
  }
}

/* ---- Multishot Tests ---- */

static void test_multishot_size_helpers_and_errors(const uint8_t *table,
                                                   uint32_t tableSize,
                                                   TestLookupCtx *lc) {
#if UINTPTR_MAX == UINT64_MAX
  assert(sizeof(StackFrameSlice) == 176U);
  assert(sizeof(StackFrameSlice) % 16U == 0U);
  assert(HelixDelimccMultishot_PayloadOffset(0U) == 176U);
  assert(HelixDelimccMultishot_PayloadOffset(8U) == 176U);
  assert(HelixDelimccMultishot_PayloadOffset(16U) == 176U);
  assert(HelixDelimccMultishot_PayloadOffset(32U) == 192U);
  assert(HelixDelimccMultishot_PayloadOffset(64U) == 192U);
  assert(HelixDelimccMultishot_CalcBufferSize(192U, 0U) == 368U);
  assert(HelixDelimccMultishot_CalcBufferSize(192U, 32U) == 384U);
#endif
  assert(HelixDelimccMultishot_PayloadOffset(3U) == 0U);
  assert(HelixDelimccMultishot_PayloadOffset(12U) == 0U);
  assert(HelixDelimccMultishot_CalcBufferSize(128U, 5U) == 0U);

  uintptr_t payloadOut = 1234U;
  assert(HelixDelimccMultishot_PrepareResume(NULL, &payloadOut) == REFMAP_OK);
  assert(payloadOut == 0U);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             NULL, 0U, 0U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_OK);
  uint32_t walked = 99U;
  assert(HelixDelimccMultishot_ScanSTW(NULL, table, tableSize, test_lookup, lc,
                                       NULL, NULL, test_slot_visitor, NULL, NULL,
                                       &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(HelixDelimccMultishot_RelocateSTW(NULL, table, tableSize, test_lookup, lc,
                                           NULL, NULL, test_slot_visitor, NULL, NULL,
                                           &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(HelixDelimccMultishot_WalkConcurrent(NULL, table, tableSize, test_lookup, lc,
                                              NULL, NULL, REFMAP_WALK_SCAN_ONLY,
                                              test_slot_visitor, NULL, NULL,
                                              &walked) == REFMAP_OK);
  assert(walked == 0U);
  HelixDelimccMultishot_VisitHeaderRefs(NULL, test_slot_visitor, NULL);

  /* Reject overlapping header/payload and zero-length payload. */
  uint8_t tmp[512];
  memset(tmp, 0, sizeof(tmp));
  StackFrameSlice *s = (StackFrameSlice *)tmp;
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + 16), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 0U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, 0U, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG); /* ip == 0 */
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 1U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert((s->flags & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);

  /* Reject CaptureAfterMemcpy while PUBLISHED, GC_BUSY, MODIFYING, or IMMUTABLE. */
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_PUBLISHED);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_GC_BUSY);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  assert(HelixDelimccMultishot_PrepareResume(s, &payloadOut) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_MODIFYING);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  assert(HelixDelimccMultishot_PrepareResume(s, &payloadOut) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_UNPUBLISHED);
  assert(HelixDelimccMultishot_PrepareResume(s, &payloadOut) == REFMAP_ERR_ARG);

  /* Verify IMMUTABLE multishot snapshot allows PrepareResume when PUBLISHED && ip != 0. */
  uintptr_t immPayloadAddr = (uintptr_t)(tmp + sizeof(StackFrameSlice));
  StackFrameSlice_Init(s, immPayloadAddr, 64U, SFS_FLAG_INLINE_PAYLOAD, NULL);
  SFS_STORE_RELEASE(&s->ip, IP_LEAF_REC);
  SFS_STORE_RELEASE(&s->flags,
                    SFS_FLAG_INLINE_PAYLOAD | SFS_FLAG_IMMUTABLE | SFS_STATE_PUBLISHED);
  assert(HelixDelimccMultishot_CaptureAfterMemcpy(
             s, immPayloadAddr, 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  payloadOut = 0U;
  assert(HelixDelimccMultishot_PrepareResume(s, &payloadOut) == REFMAP_OK);
  assert(payloadOut == immPayloadAddr);
}

static void test_multishot_move_and_resume(const uint8_t *table,
                                           uint32_t tableSize,
                                           TestLookupCtx *lc) {
  const uint32_t payloadSize = FRAME_SIZE_BYTES * 3U;
  const size_t totalSize = HelixDelimccMultishot_CalcBufferSize(payloadSize, 0U);
  const size_t payloadOffset = HelixDelimccMultishot_PayloadOffset(0U);
  assert(totalSize == payloadOffset + payloadSize);

  /* Allocate original BlobArray container A. */
  uint8_t *blobA = (uint8_t *)malloc(totalSize);
  assert(blobA != NULL);
  memset(blobA, 0, totalSize);

  /* Stage source stack and memcpy into BlobArray payload (just like delimcc_multishot.c). */
  uint8_t srcStack[FRAME_SIZE_BYTES * 3U];
  uintptr_t topCsr0 = 0U;
  const uintptr_t baseTag = (uintptr_t)0x50000000U;
  populate_3frame_stack(srcStack, baseTag, &topCsr0);
  memcpy(blobA + payloadOffset, srcStack, payloadSize);

  StackFrameSlice *sliceA = (StackFrameSlice *)blobA;
  uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
  memset(csrSlots, 0, sizeof(csrSlots));
  csrSlots[0] = topCsr0;

  uintptr_t parentObj = (uintptr_t)0xBEEF0000U;
  TestWbCtx wb;
  memset(&wb, 0, sizeof(wb));
  int rc = HelixDelimccMultishot_CaptureAfterMemcpy(
      sliceA,
      (uintptr_t)(blobA + payloadOffset),
      payloadSize,
      IP_LEAF_REC,
      1U,
      csrSlots,
      (void *)parentObj,
      test_wb,
      &wb);
  assert(rc == REFMAP_OK);
  assert((sliceA->flags & SFS_FLAG_INLINE_PAYLOAD) != 0U);
  assert((sliceA->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
  assert((sliceA->flags & SFS_FLAG_DIRTY) != 0U);
  assert((size_t)sliceA->payloadRef == payloadOffset);
  assert(wb.calls == 1U);

  /* Pre-move scan at blobA. */
  TestVisitCtx vc;
  memset(&vc, 0, sizeof(vc));
  uint32_t walked = 0U;
  assert(HelixDelimccMultishot_ScanSTW(sliceA, table, tableSize,
                                       test_lookup, lc, NULL, NULL,
                                       test_slot_visitor, NULL, &vc, &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(vc.count == 6U);
  assert(vc.values[0] == baseTag + 0x100U);

  /* Simulate Helix moving the entire BlobArray container to a brand-new address B! */
  uint8_t *blobB = (uint8_t *)malloc(totalSize);
  assert(blobB != NULL);
  assert(blobB != blobA);
  memcpy(blobB, blobA, totalSize);
  /* Poison and free old allocation A so any stale absolute pointer fails ASan immediately. */
  memset(blobA, 0xDD, totalSize);
  free(blobA);
  blobA = NULL;

  StackFrameSlice *sliceB = (StackFrameSlice *)blobB;
  uintptr_t livePayload = 0U;
  assert(HelixDelimccMultishot_PrepareResume(sliceB, &livePayload) == REFMAP_OK);
  assert(livePayload == (uintptr_t)(blobB + payloadOffset));
  assert((sliceB->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);

  /* Scan at relocated address B before object relocation. */
  memset(&vc, 0, sizeof(vc));
  walked = 0U;
  assert(HelixDelimccMultishot_ScanSTW(sliceB, table, tableSize,
                                       test_lookup, lc, NULL, NULL,
                                       test_slot_visitor, NULL, &vc, &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(vc.count == 6U);
  assert(vc.values[0] == baseTag + 0x100U);
  assert(vc.values[1] == baseTag + 0x050U);
  assert(vc.values[2] == baseTag + 0x200U);
  assert(vc.values[3] == baseTag + 0x150U);
  assert(vc.values[4] == baseTag + 0x300U);
  assert(vc.values[5] == baseTag + 0x310U);

  /* Relocate all object roots inside the moved BlobArray B. */
  const uintptr_t relocDelta = (uintptr_t)0x200000U;
  memset(&vc, 0, sizeof(vc));
  vc.doRelocate = true;
  vc.relocateDelta = relocDelta;
  walked = 0U;
  assert(HelixDelimccMultishot_RelocateSTW(sliceB, table, tableSize,
                                           test_lookup, lc, NULL, NULL,
                                           test_slot_visitor,
                                           test_derived_observer,
                                           &vc, &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(vc.count == 6U);
  assert(vc.derivedCount == 2U);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + 8) == baseTag + 0x100U + relocDelta);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + 16) == baseTag + 0x120U + relocDelta);
  assert(sliceB->topRegSaveSlots[0] == baseTag + 0x050U + relocDelta);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + FRAME_SIZE_BYTES + 8) == baseTag + 0x200U + relocDelta);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + FRAME_SIZE_BYTES + 16) == baseTag + 0x230U + relocDelta);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + CSR0_SAVE_OFFSET) == baseTag + 0x150U + relocDelta);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + (size_t)FRAME_SIZE_BYTES * 2U + 8) == baseTag + 0x300U + relocDelta);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + (size_t)FRAME_SIZE_BYTES * 2U + 24) == baseTag + 0x310U + relocDelta);

  /* Header ref visit relocates parentSliceObj. */
  TestVisitCtx hvc;
  memset(&hvc, 0, sizeof(hvc));
  hvc.doRelocate = true;
  hvc.relocateDelta = 0x80U;
  HelixDelimccMultishot_VisitHeaderRefs(sliceB, test_slot_visitor, &hvc);
  assert(hvc.count == 1U);
  assert((uintptr_t)sliceB->parentSliceObj == parentObj + 0x80U);

  /* Multi-shot: PrepareResume must succeed repeatedly without unpublishing. */
  for (int shot = 0; shot < 3; ++shot) {
    uintptr_t shotPayload = 0U;
    assert(HelixDelimccMultishot_PrepareResume(sliceB, &shotPayload) == REFMAP_OK);
    assert(shotPayload == (uintptr_t)(blobB + payloadOffset));
    assert(SFS_LoadPtrSlot((const void *)(shotPayload + 8)) ==
           baseTag + 0x100U + relocDelta);
    assert((sliceB->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
  }

  /* Concurrent scan after move + relocate. */
  memset(&vc, 0, sizeof(vc));
  walked = 0U;
  assert(HelixDelimccMultishot_WalkConcurrent(sliceB, table, tableSize,
                                              test_lookup, lc, NULL, NULL,
                                              REFMAP_WALK_SCAN_ONLY,
                                              test_slot_visitor, NULL, &vc,
                                              &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(vc.count == 6U);
  assert(vc.values[0] == baseTag + 0x100U + relocDelta);
  assert((sliceB->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);

  free(blobB);
}

int main(void) {
  uint8_t refMapTable[1024];
  TestLookupCtx lc;
  memset(&lc, 0, sizeof(lc));
  uint32_t tableSize = build_test_refmap_table(refMapTable,
                                               (uint32_t)sizeof(refMapTable),
                                               &lc);
  assert(tableSize > 0U);

  test_oneshot_null_and_bounds(refMapTable, tableSize, &lc);
  test_oneshot_end_to_end(refMapTable, tableSize, &lc);
  test_multishot_size_helpers_and_errors(refMapTable, tableSize, &lc);
  test_multishot_move_and_resume(refMapTable, tableSize, &lc);

  printf("PASS: test_delimcc_shims\n");
  return 0;
}
