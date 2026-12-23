/*
 * test_delimcc_shims.c - End-to-end verification of StackSliceDelimccOneshot and
 * StackSliceDelimccMultishot StackFrameSlice v2 integration shims.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif

#include "StackSliceDelimccMultishot.h"
#include "StackSliceDelimccOneshot.h"

#include <assert.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__unix__) || defined(__APPLE__)
#include <sys/mman.h>
#include <unistd.h>
#define HAS_POSIX_MMAP 1
#endif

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

  int32_t callerDirectOffsets[2] = {8, 24};
  ReferenceMapRawDesc callerDesc;
  memset(&callerDesc, 0, sizeof(callerDesc));
  callerDesc.flags = 0U;
  callerDesc.directStackCount = 2U;
  callerDesc.directStackOffsetsBytes = callerDirectOffsets;
  callerDesc.directRegMask = 0U;
  callerDesc.derivedCount = 0U;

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

static void populate_3frame_stack(uint8_t *base,
                                  uintptr_t objBaseTag,
                                  uintptr_t *outTopCsr0) {
  memset(base, 0, (size_t)FRAME_SIZE_BYTES * 3U);

  /* Frame 0 (top, IP_LEAF_REC) */
  SFS_StorePtrSlot(base + 8, objBaseTag + 0x100U);
  SFS_StorePtrSlot(base + 16, objBaseTag + 0x120U); /* derived from +0x100 (+0x20) */
  SFS_StorePtrSlot(base + CSR0_SAVE_OFFSET, objBaseTag + 0x150U);
  SFS_StorePtrSlot(base + RET_ADDR_OFFSET, IP_LEAF_REC);

  /* Frame 1 (middle, IP_LEAF_REC) */
  uint8_t *f1 = base + FRAME_SIZE_BYTES;
  SFS_StorePtrSlot(f1 + 8, objBaseTag + 0x200U);
  SFS_StorePtrSlot(f1 + 16, objBaseTag + 0x230U); /* derived from +0x200 (+0x30) */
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
  uint16_t csrMask = 0xFFFFU;
  StackSliceDelimccOneshot_Destroy(NULL);
  assert(StackSliceDelimccOneshot_Resume(NULL, NULL, 0U, &csrMask) == REFMAP_OK);
  assert(csrMask == 0U);
  assert(StackSliceDelimccOneshot_Resume(NULL, NULL, 4U, NULL) == REFMAP_ERR_ARG);
  StackSliceDelimccOneshot_VisitHeaderRefs(NULL, test_slot_visitor, NULL);
  assert(StackSliceDelimccOneshot_Park(NULL, 0U, 0U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_OK);
  assert(StackSliceDelimccOneshot_ScanSTW(NULL, table, tableSize, test_lookup, lc,
                                     NULL, NULL, test_slot_visitor, NULL, NULL,
                                     &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(StackSliceDelimccOneshot_RelocateSTW(NULL, table, tableSize, test_lookup, lc,
                                         NULL, NULL, test_slot_visitor, NULL, NULL,
                                         &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(StackSliceDelimccOneshot_WalkConcurrent(NULL, table, tableSize, test_lookup, lc,
                                            NULL, NULL, REFMAP_WALK_SCAN_ONLY,
                                            test_slot_visitor, NULL, NULL,
                                            &walked) == REFMAP_OK);
  assert(walked == 0U);

  /* SWITCH_FRAME offset helper validation (P0-3c). */
  assert(StackSliceDelimccOneshot_AdjustedTopSp(0U, 64U, 4096U) == 0U);
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1024U, 0U, 4096U) == 0U);
  assert(StackSliceDelimccOneshot_AdjustedTopSp(UINTPTR_MAX - 8U, 16U, 0U) == 0U);
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1024U, 64U, 1088U) == 0U); /* == bottom */
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1024U, 64U, 1056U) == 0U); /* > bottom */
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1024U, 64U, 4096U) == 1088U);
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1024U, 64U, 0U) == 1088U);
  /* Unaligned adjusted SP must be rejected. */
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1025U, 64U, 4096U) == 0U);
  assert(StackSliceDelimccOneshot_AdjustedTopSp(1024U, 65U, 4096U) == 0U);

  StackFrameSlice *s = StackSliceDelimccOneshot_Create();
  assert(s != NULL);
  assert(StackSliceDelimccOneshot_Park(s, 0U, 64U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 64U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(StackSliceDelimccOneshot_Park(s, 128U, 64U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, 0U, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 1U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_ERR_ARG);
  /* Invalid guard-page intervals (P1-3(1)). */
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, 0U, 4096U,
                                  NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL,
                                  UINTPTR_MAX - 8U, 64U, NULL, NULL,
                                  NULL) == REFMAP_ERR_BOUNDS);
  assert((s->flags & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);

  /* Reject Park while PUBLISHED, GC_BUSY, MODIFYING, or IMMUTABLE. */
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_PUBLISHED);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_GC_BUSY);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_MODIFYING);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_FLAG_IMMUTABLE | SFS_STATE_PUBLISHED);
  assert(StackSliceDelimccOneshot_Park(s, 64U, 128U, IP_LEAF_REC, 0U, NULL, 0U, 0U,
                                  NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert(StackSliceDelimccOneshot_Resume(s, NULL, 0U, NULL) == REFMAP_OK);
  assert((s->flags & SFS_FLAG_IMMUTABLE) != 0U);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_UNPUBLISHED);
  assert(StackSliceDelimccOneshot_Resume(s, NULL, 0U, NULL) == REFMAP_OK);
  StackSliceDelimccOneshot_Destroy(s);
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
    const size_t switchFrameBytes = 64U;
    stacks[i] = (uint8_t *)malloc(switchFrameBytes + (size_t)FRAME_SIZE_BYTES * 3U);
    assert(stacks[i] != NULL);
    memset(stacks[i], 0xAA, switchFrameBytes);
    uint8_t *managedBase = stacks[i] + switchFrameBytes;
    populate_3frame_stack(managedBase,
                          (uintptr_t)0x20000000U + (uintptr_t)i * 0x1000U,
                          &topCsr0[i]);
    slices[i] = StackSliceDelimccOneshot_Create();
    assert(slices[i] != NULL);

    uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
    memset(csrSlots, 0, sizeof(csrSlots));
    csrSlots[0] = topCsr0[i];

    uintptr_t stackBottom = (uintptr_t)(managedBase + (size_t)FRAME_SIZE_BYTES * 3U);
    uintptr_t adjustedTopSp = StackSliceDelimccOneshot_AdjustedTopSp(
        (uintptr_t)stacks[i], switchFrameBytes, stackBottom);
    assert(adjustedTopSp == (uintptr_t)managedBase);

    TestWbCtx wb;
    memset(&wb, 0, sizeof(wb));
    void *parentPtr = (i == 0) ? (void *)dummyParent : (void *)slices[i - 1];
    int rc = StackSliceDelimccOneshot_Park(
        slices[i],
        adjustedTopSp,
        stackBottom,
        IP_LEAF_REC,
        1U,
        csrSlots,
        0U,
        0U,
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

  for (int i = 0; i < NUM_COROS; ++i) {
    uint8_t *managedBase = stacks[i] + 64U;
    uintptr_t baseTag = (uintptr_t)0x20000000U + (uintptr_t)i * 0x1000U;
    uint32_t walked = 0U;

    TestVisitCtx vc;
    memset(&vc, 0, sizeof(vc));
    int rc = StackSliceDelimccOneshot_ScanSTW(slices[i], table, tableSize,
                                         test_lookup, lc, NULL, NULL,
                                         test_slot_visitor, NULL, &vc, &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    assert(vc.count == 6U);
    assert(vc.values[0] == baseTag + 0x100U);
    assert(vc.values[1] == baseTag + 0x050U);
    assert(vc.values[2] == baseTag + 0x200U);
    assert(vc.values[3] == baseTag + 0x150U);
    assert(vc.values[4] == baseTag + 0x300U);
    assert(vc.values[5] == baseTag + 0x310U);

    /* Relocate STW: every direct, CSR, and derived slot moves. */
    memset(&vc, 0, sizeof(vc));
    vc.doRelocate = true;
    vc.relocateDelta = relocDelta;
    walked = 0U;
    rc = StackSliceDelimccOneshot_RelocateSTW(slices[i], table, tableSize,
                                         test_lookup, lc, NULL, NULL,
                                         test_slot_visitor, test_derived_observer,
                                         &vc, &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    assert(vc.count == 6U);
    assert(vc.derivedCount == 2U);
    assert(SFS_LoadPtrSlot(managedBase + 8) == baseTag + 0x100U + relocDelta);
    assert(SFS_LoadPtrSlot(managedBase + 16) == baseTag + 0x120U + relocDelta);
    assert(slices[i]->topRegSaveSlots[0] == baseTag + 0x050U + relocDelta);
    assert(SFS_LoadPtrSlot(managedBase + FRAME_SIZE_BYTES + 8) == baseTag + 0x200U + relocDelta);
    assert(SFS_LoadPtrSlot(managedBase + FRAME_SIZE_BYTES + 16) == baseTag + 0x230U + relocDelta);
    assert(SFS_LoadPtrSlot(managedBase + CSR0_SAVE_OFFSET) == baseTag + 0x150U + relocDelta);
    assert(SFS_LoadPtrSlot(managedBase + (size_t)FRAME_SIZE_BYTES * 2U + 8) == baseTag + 0x300U + relocDelta);
    assert(SFS_LoadPtrSlot(managedBase + (size_t)FRAME_SIZE_BYTES * 2U + 24) == baseTag + 0x310U + relocDelta);

    /* Concurrent scan sees relocated roots and leaves slice PUBLISHED. */
    memset(&vc, 0, sizeof(vc));
    walked = 0U;
    rc = StackSliceDelimccOneshot_WalkConcurrent(slices[i], table, tableSize,
                                            test_lookup, lc, NULL, NULL,
                                            REFMAP_WALK_SCAN_ONLY,
                                            test_slot_visitor, NULL, &vc,
                                            &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    assert(vc.count == 6U);
    assert(vc.values[0] == baseTag + 0x100U + relocDelta);
    assert((slices[i]->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);

    if (i == 0) {
      TestVisitCtx hvc;
      memset(&hvc, 0, sizeof(hvc));
      hvc.doRelocate = true;
      hvc.relocateDelta = 0x40U;
      StackSliceDelimccOneshot_VisitHeaderRefs(slices[0], test_slot_visitor, &hvc);
      assert(hvc.count == 1U);
      assert((uintptr_t)slices[0]->parentSliceObj == dummyParent + 0x40U);
    }

    /* P0-3a: Resume exports relocated topRegSaveSlots[] and clears slice. */
    uintptr_t exportedCsr[REFMAP_MAX_CSR_REGS];
    memset(exportedCsr, 0, sizeof(exportedCsr));
    uint16_t exportedMask = 0U;
    assert(StackSliceDelimccOneshot_Resume(slices[i], exportedCsr, REFMAP_MAX_CSR_REGS,
                                      &exportedMask) == REFMAP_OK);
    assert(exportedMask == 1U);
    assert(exportedCsr[0] == baseTag + 0x050U + relocDelta);
    assert(slices[i]->topRegSaveSlots[0] == 0U);
    assert(slices[i]->topCsrValidMask == 0U);
    assert((slices[i]->flags & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);
    assert(slices[i]->ip == (uintptr_t)0U);

    walked = 99U;
    rc = StackSliceDelimccOneshot_ScanSTW(slices[i], table, tableSize,
                                     test_lookup, lc, NULL, NULL,
                                     test_slot_visitor, NULL, &vc, &walked);
    assert(rc == REFMAP_OK);
    assert(walked == 0U);
  }

  /* P0-3a: verify Resume bounds error preserves slice state & high CSR slot. */
  uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
  memset(csrSlots, 0, sizeof(csrSlots));
  csrSlots[3] = (uintptr_t)0x99887766U;
  uint8_t *managedBase0 = stacks[0] + 64U;
  assert(StackSliceDelimccOneshot_Park(
             slices[0],
             (uintptr_t)managedBase0,
             (uintptr_t)(managedBase0 + (size_t)FRAME_SIZE_BYTES * 3U),
             IP_LEAF_REC,
             (uint16_t)(1U << 3),
             csrSlots,
             0U,
             0U,
             NULL,
             NULL,
             NULL) == REFMAP_OK);
  uintptr_t tooSmall[2] = {0U, 0U};
  uint16_t outMask = 0xFFFFU;
  assert(StackSliceDelimccOneshot_Resume(slices[0], tooSmall, 2U, &outMask) ==
         REFMAP_ERR_BOUNDS);
  assert(outMask == 0U);
  assert((slices[0]->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
  assert(slices[0]->ip == IP_LEAF_REC);
  assert(slices[0]->topRegSaveSlots[3] == (uintptr_t)0x99887766U);

  uintptr_t fullOut[REFMAP_MAX_CSR_REGS];
  memset(fullOut, 0, sizeof(fullOut));
  assert(StackSliceDelimccOneshot_Resume(slices[0], fullOut, REFMAP_MAX_CSR_REGS,
                                    &outMask) == REFMAP_OK);
  assert(outMask == (uint16_t)(1U << 3));
  assert(fullOut[3] == (uintptr_t)0x99887766U);

  for (int i = 0; i < NUM_COROS; ++i) {
    StackSliceDelimccOneshot_Destroy(slices[i]);
    free(stacks[i]);
  }
}

/* ---- P1-3(1) Guard-page skip tests ---- */

typedef struct {
  uint32_t calls;
  uintptr_t starts[4];
  uint32_t sizes[4];
} GuardRecordCtx;

static int record_fallback_range(uintptr_t curSp,
                                 uint32_t remainingBytes,
                                 uintptr_t curIP,
                                 void *ctx) {
  (void)curIP;
  GuardRecordCtx *rc = (GuardRecordCtx *)ctx;
  if (rc->calls < 4U) {
    rc->starts[rc->calls] = curSp;
    rc->sizes[rc->calls] = remainingBytes;
  }
  rc->calls++;
  /* Touch first and last byte of every reported range to prove PROT_NONE was skipped. */
  const volatile uint8_t *p = (const volatile uint8_t *)curSp;
  if (remainingBytes > 0U) {
    (void)p[0];
    (void)p[remainingBytes - 1U];
  }
  return REFMAP_OK;
}

static void test_oneshot_guard_page_skip(void) {
  /* Pure interval geometry tests using a normal buffer. */
  uint8_t buf[512];
  memset(buf, 0x55, sizeof(buf));
  uintptr_t base = (uintptr_t)buf;
  GuardRecordCtx rec;
  StackSliceDelimccOneshotGuardCtx gctx;

  /* No guard page (0, 0): full range. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = 0U;
  gctx.guardPageSize = 0U;
  gctx.innerFallbackFn = record_fallback_range;
  gctx.innerFallbackCtx = &rec;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base && rec.sizes[0] == 512U);

  /* Guard in middle [base+128, base+256): splits into [base, 128) and [base+256, 256). */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base + 128U;
  gctx.guardPageSize = 128U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 2U);
  assert(rec.starts[0] == base && rec.sizes[0] == 128U);
  assert(rec.starts[1] == base + 256U && rec.sizes[1] == 256U);

  /* Guard at prefix [base, base+64): only suffix scanned. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base;
  gctx.guardPageSize = 64U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base + 64U && rec.sizes[0] == 448U);

  /* Guard at suffix [base+448, base+512): only prefix scanned. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base + 448U;
  gctx.guardPageSize = 64U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base && rec.sizes[0] == 448U);

  /* Guard covers entire range: 0 calls, REFMAP_OK. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base;
  gctx.guardPageSize = 512U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 0U);

  /* guardPageSize == 0 with non-zero guardPageAddr: forwards full range. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base + 128U;
  gctx.guardPageSize = 0U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base && rec.sizes[0] == 512U);

  /* guardPageSize != 0 with guardPageAddr == 0: REFMAP_ERR_ARG. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = 0U;
  gctx.guardPageSize = 64U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_ERR_ARG);
  assert(rec.calls == 0U);

  /* Disjoint guard before range: full range scanned. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base;
  gctx.guardPageSize = 64U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base + 128U, 256U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base + 128U && rec.sizes[0] == 256U);

  /* Disjoint guard after range: full range scanned. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base + 384U;
  gctx.guardPageSize = 64U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base + 128U, 256U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base + 128U && rec.sizes[0] == 256U);

  /* Guard extends past left edge: only suffix scanned. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base;
  gctx.guardPageSize = 192U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base + 128U, 256U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base + 192U && rec.sizes[0] == 192U);

  /* Guard extends past right edge: only prefix scanned. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base + 320U;
  gctx.guardPageSize = 192U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base + 128U, 256U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 1U && rec.starts[0] == base + 128U && rec.sizes[0] == 192U);

  /* Guard strictly encloses range: 0 calls, REFMAP_OK. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = base;
  gctx.guardPageSize = 512U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base + 128U, 256U, IP_UNKNOWN, &gctx) == REFMAP_OK);
  assert(rec.calls == 0U);

  /* curSp + remainingBytes overflow: REFMAP_ERR_BOUNDS. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = 0U;
  gctx.guardPageSize = 0U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(UINTPTR_MAX - 16U, 64U, IP_UNKNOWN, &gctx) == REFMAP_ERR_BOUNDS);
  assert(rec.calls == 0U);

  /* guardPageAddr + guardPageSize overflow: REFMAP_ERR_BOUNDS. */
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = UINTPTR_MAX - 16U;
  gctx.guardPageSize = 64U;
  assert(StackSliceDelimccOneshot_GuardSkippingFallback(base, 512U, IP_UNKNOWN, &gctx) == REFMAP_ERR_BOUNDS);
  assert(rec.calls == 0U);

#if defined(HAS_POSIX_MMAP)
  /* Real OS PROT_NONE guard page test: touching guard would SIGSEGV. */
  long pageSizeL = sysconf(_SC_PAGESIZE);
  assert(pageSizeL > 0);
  size_t pageSize = (size_t)pageSizeL;
  uint8_t *region = (uint8_t *)mmap(NULL, pageSize * 3U,
                                    PROT_READ | PROT_WRITE,
                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(region != MAP_FAILED);
  assert(mprotect(region + pageSize, pageSize, PROT_NONE) == 0);

  StackFrameSlice *s = StackSliceDelimccOneshot_Create();
  assert(s != NULL);
  assert(StackSliceDelimccOneshot_Park(s, (uintptr_t)region,
                                  (uintptr_t)(region + pageSize * 3U),
                                  IP_UNKNOWN, 0U, NULL,
                                  (uintptr_t)(region + pageSize), pageSize,
                                  NULL, NULL, NULL) == REFMAP_OK);
  memset(&rec, 0, sizeof(rec));
  gctx.guardPageAddr = (uintptr_t)(region + pageSize);
  gctx.guardPageSize = pageSize;
  gctx.innerFallbackFn = record_fallback_range;
  gctx.innerFallbackCtx = &rec;

  TestLookupCtx lc;
  memset(&lc, 0, sizeof(lc));
  uint32_t walked = 0U;
  assert(StackSliceDelimccOneshot_ScanSTW(
             s, NULL, 0U, test_lookup, &lc,
             StackSliceDelimccOneshot_GuardSkippingFallback, &gctx,
             test_slot_visitor, NULL, NULL, &walked) == REFMAP_OK);
  assert(walked == 1U);
  assert(rec.calls == 2U);
  assert(rec.starts[0] == (uintptr_t)region && rec.sizes[0] == (uint32_t)pageSize);
  assert(rec.starts[1] == (uintptr_t)(region + pageSize * 2U) &&
         rec.sizes[1] == (uint32_t)pageSize);

  assert(StackSliceDelimccOneshot_Resume(s, NULL, 0U, NULL) == REFMAP_OK);
  StackSliceDelimccOneshot_Destroy(s);
  assert(munmap(region, pageSize * 3U) == 0);
#endif
}

/* ---- Multishot Tests ---- */

static void test_multishot_size_helpers_and_errors(const uint8_t *table,
                                                   uint32_t tableSize,
                                                   TestLookupCtx *lc) {
#if UINTPTR_MAX == UINT64_MAX
  assert(sizeof(StackFrameSlice) == 176U);
  assert(sizeof(StackFrameSlice) % 16U == 0U);
  assert(StackSliceDelimccMultishot_PayloadOffset(0U) == 176U);
  assert(StackSliceDelimccMultishot_PayloadOffset(8U) == 176U);
  assert(StackSliceDelimccMultishot_PayloadOffset(16U) == 176U);
  assert(StackSliceDelimccMultishot_PayloadOffset(32U) == 192U);
  assert(StackSliceDelimccMultishot_PayloadOffset(64U) == 192U);
  assert(StackSliceDelimccMultishot_CalcBufferSize(192U, 0U) == 368U);
  assert(StackSliceDelimccMultishot_CalcBufferSize(192U, 32U) == 384U);
#endif
  assert(StackSliceDelimccMultishot_PayloadOffset(3U) == 0U);
  assert(StackSliceDelimccMultishot_PayloadOffset(12U) == 0U);
  assert(StackSliceDelimccMultishot_CalcBufferSize(128U, 5U) == 0U);

  uintptr_t payloadOut = 1234U;
  uint16_t maskOut = 0xFFFFU;
  assert(StackSliceDelimccMultishot_PrepareResume(NULL, &payloadOut, NULL, 0U,
                                             &maskOut) == REFMAP_OK);
  assert(payloadOut == 0U && maskOut == 0U);
  assert(StackSliceDelimccMultishot_PrepareResume(NULL, NULL, NULL, 2U, NULL) ==
         REFMAP_ERR_ARG);
  assert(StackSliceDelimccMultishot_BeginResumeCopy(NULL, &payloadOut, NULL, 0U,
                                               &maskOut) == REFMAP_OK);
  assert(StackSliceDelimccMultishot_EndResumeCopy(NULL) == REFMAP_OK);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             NULL, 0U, 0U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_OK);
  uint32_t walked = 99U;
  assert(StackSliceDelimccMultishot_ScanSTW(NULL, table, tableSize, test_lookup, lc,
                                       NULL, NULL, test_slot_visitor, NULL, NULL,
                                       &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(StackSliceDelimccMultishot_RelocateSTW(NULL, table, tableSize, test_lookup, lc,
                                           NULL, NULL, test_slot_visitor, NULL, NULL,
                                           &walked) == REFMAP_OK);
  assert(walked == 0U);
  walked = 99U;
  assert(StackSliceDelimccMultishot_WalkConcurrent(NULL, table, tableSize, test_lookup, lc,
                                              NULL, NULL, REFMAP_WALK_SCAN_ONLY,
                                              test_slot_visitor, NULL, NULL,
                                              &walked) == REFMAP_OK);
  assert(walked == 0U);
  StackSliceDelimccMultishot_VisitHeaderRefs(NULL, test_slot_visitor, NULL);

  uint8_t tmp[512];
  memset(tmp, 0, sizeof(tmp));
  StackFrameSlice *s = (StackFrameSlice *)tmp;
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + 16), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 0U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_BOUNDS);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, 0U, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 1U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  assert((s->flags & SFS_STATE_MASK) == SFS_STATE_UNPUBLISHED);

  SFS_STORE_RELEASE(&s->flags, SFS_STATE_PUBLISHED);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_GC_BUSY);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  assert(StackSliceDelimccMultishot_PrepareResume(s, &payloadOut, NULL, 0U, NULL) == SFS_ERR_BUSY);
  assert(StackSliceDelimccMultishot_BeginResumeCopy(s, &payloadOut, NULL, 0U, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_MODIFYING);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, (uintptr_t)(tmp + sizeof(StackFrameSlice)), 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == SFS_ERR_BUSY);
  assert(StackSliceDelimccMultishot_PrepareResume(s, &payloadOut, NULL, 0U, NULL) == SFS_ERR_BUSY);
  assert(StackSliceDelimccMultishot_BeginResumeCopy(s, &payloadOut, NULL, 0U, NULL) == SFS_ERR_BUSY);
  SFS_STORE_RELEASE(&s->flags, SFS_STATE_UNPUBLISHED);
  assert(StackSliceDelimccMultishot_PrepareResume(s, &payloadOut, NULL, 0U, NULL) == REFMAP_ERR_ARG);
  assert(StackSliceDelimccMultishot_EndResumeCopy(s) == REFMAP_ERR_ARG);

  uintptr_t immPayloadAddr = (uintptr_t)(tmp + sizeof(StackFrameSlice));
  StackFrameSlice_Init(s, immPayloadAddr, 64U, SFS_FLAG_INLINE_PAYLOAD, NULL);
  SFS_STORE_RELEASE(&s->ip, IP_LEAF_REC);
  SFS_STORE_RELEASE(&s->flags,
                    SFS_FLAG_INLINE_PAYLOAD | SFS_FLAG_IMMUTABLE | SFS_STATE_PUBLISHED);
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             s, immPayloadAddr, 64U, IP_LEAF_REC, 0U, NULL, NULL, NULL, NULL) == REFMAP_ERR_ARG);
  payloadOut = 0U;
  assert(StackSliceDelimccMultishot_PrepareResume(s, &payloadOut, NULL, 0U, NULL) == REFMAP_OK);
  assert(payloadOut == immPayloadAddr);
}

static void test_multishot_move_and_resume(const uint8_t *table,
                                           uint32_t tableSize,
                                           TestLookupCtx *lc) {
  const uint32_t payloadSize = FRAME_SIZE_BYTES * 3U;
  const size_t totalSize = StackSliceDelimccMultishot_CalcBufferSize(payloadSize, 0U);
  const size_t payloadOffset = StackSliceDelimccMultishot_PayloadOffset(0U);
  assert(totalSize == payloadOffset + payloadSize);

  uint8_t *blobA = (uint8_t *)malloc(totalSize);
  assert(blobA != NULL);
  memset(blobA, 0, totalSize);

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
  int rc = StackSliceDelimccMultishot_CaptureAfterMemcpy(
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

  /* Simulate Helix moving the entire BlobArray container to a new address B. */
  uint8_t *blobB = (uint8_t *)malloc(totalSize);
  assert(blobB != NULL && blobB != blobA);
  memcpy(blobB, blobA, totalSize);
  memset(blobA, 0xDD, totalSize);
  free(blobA);
  blobA = NULL;

  StackFrameSlice *sliceB = (StackFrameSlice *)blobB;
  uintptr_t livePayload = 0U;
  uintptr_t exportedCsr[REFMAP_MAX_CSR_REGS];
  memset(exportedCsr, 0, sizeof(exportedCsr));
  uint16_t exportedMask = 0U;
  assert(StackSliceDelimccMultishot_PrepareResume(sliceB, &livePayload, exportedCsr,
                                             REFMAP_MAX_CSR_REGS,
                                             &exportedMask) == REFMAP_OK);
  assert(livePayload == (uintptr_t)(blobB + payloadOffset));
  assert(exportedMask == 1U && exportedCsr[0] == baseTag + 0x050U);

  /* Relocate all object roots inside the moved BlobArray B. */
  const uintptr_t relocDelta = (uintptr_t)0x200000U;
  TestVisitCtx vc;
  memset(&vc, 0, sizeof(vc));
  vc.doRelocate = true;
  vc.relocateDelta = relocDelta;
  uint32_t walked = 0U;
  assert(StackSliceDelimccMultishot_RelocateSTW(sliceB, table, tableSize,
                                           test_lookup, lc, NULL, NULL,
                                           test_slot_visitor,
                                           test_derived_observer,
                                           &vc, &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(vc.count == 6U);
  assert(vc.derivedCount == 2U);
  assert(sliceB->topRegSaveSlots[0] == baseTag + 0x050U + relocDelta);

  /* P0-3a: PrepareResume exports relocated topRegSaveSlots[] across repeated shots. */
  for (int shot = 0; shot < 3; ++shot) {
    uintptr_t shotPayload = 0U;
    memset(exportedCsr, 0, sizeof(exportedCsr));
    exportedMask = 0U;
    assert(StackSliceDelimccMultishot_PrepareResume(sliceB, &shotPayload, exportedCsr,
                                               REFMAP_MAX_CSR_REGS,
                                               &exportedMask) == REFMAP_OK);
    assert(shotPayload == (uintptr_t)(blobB + payloadOffset));
    assert(exportedMask == 1U);
    assert(exportedCsr[0] == baseTag + 0x050U + relocDelta);
    assert(SFS_LoadPtrSlot((const void *)(shotPayload + 8)) ==
           baseTag + 0x100U + relocDelta);
    assert((sliceB->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
  }

  /* P0-3b: BeginResumeCopy blocks concurrent RELOCATE and RelocateSTW. */
  uintptr_t copyPayload = 0U;
  memset(exportedCsr, 0, sizeof(exportedCsr));
  assert(StackSliceDelimccMultishot_BeginResumeCopy(sliceB, &copyPayload, exportedCsr,
                                               REFMAP_MAX_CSR_REGS,
                                               &exportedMask) == REFMAP_OK);
  assert(copyPayload == (uintptr_t)(blobB + payloadOffset));
  assert(exportedCsr[0] == baseTag + 0x050U + relocDelta);
  assert((sliceB->flags & HELIX_MS_COPY_MASK) == HELIX_MS_COPY_ONE);

  /* Second concurrent reader succeeds (refcount == 2). */
  uintptr_t copyPayload2 = 0U;
  assert(StackSliceDelimccMultishot_BeginResumeCopy(sliceB, &copyPayload2, NULL, 0U,
                                               NULL) == REFMAP_OK);
  assert((sliceB->flags & HELIX_MS_COPY_MASK) == (HELIX_MS_COPY_ONE * 2U));

  /* Both concurrent RELOCATE and RelocateSTW must return SFS_ERR_BUSY. */
  memset(&vc, 0, sizeof(vc));
  vc.doRelocate = true;
  vc.relocateDelta = 0x10U;
  assert(StackSliceDelimccMultishot_WalkConcurrent(sliceB, table, tableSize,
                                              test_lookup, lc, NULL, NULL,
                                              REFMAP_WALK_RELOCATE,
                                              test_slot_visitor, NULL, &vc,
                                              &walked) == SFS_ERR_BUSY);
  assert(StackSliceDelimccMultishot_RelocateSTW(sliceB, table, tableSize,
                                           test_lookup, lc, NULL, NULL,
                                           test_slot_visitor, NULL, &vc,
                                           &walked) == SFS_ERR_BUSY);

  /* Releasing 1 reader still blocks RELOCATE (refcount == 1). */
  assert(StackSliceDelimccMultishot_EndResumeCopy(sliceB) == REFMAP_OK);
  assert(StackSliceDelimccMultishot_WalkConcurrent(sliceB, table, tableSize,
                                              test_lookup, lc, NULL, NULL,
                                              REFMAP_WALK_RELOCATE,
                                              test_slot_visitor, NULL, &vc,
                                              &walked) == SFS_ERR_BUSY);

  /* Releasing final reader unblocks concurrent RELOCATE. */
  assert(StackSliceDelimccMultishot_EndResumeCopy(sliceB) == REFMAP_OK);
  assert((sliceB->flags & HELIX_MS_COPY_MASK) == 0U);
  assert(StackSliceDelimccMultishot_EndResumeCopy(sliceB) == REFMAP_ERR_ARG);

  memset(&vc, 0, sizeof(vc));
  vc.doRelocate = true;
  vc.relocateDelta = 0x100U;
  walked = 0U;
  assert(StackSliceDelimccMultishot_WalkConcurrent(sliceB, table, tableSize,
                                              test_lookup, lc, NULL, NULL,
                                              REFMAP_WALK_RELOCATE,
                                              test_slot_visitor,
                                              test_derived_observer, &vc,
                                              &walked) == REFMAP_OK);
  assert(walked == 3U);
  assert(sliceB->topRegSaveSlots[0] == baseTag + 0x050U + relocDelta + 0x100U);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + 8) ==
         baseTag + 0x100U + relocDelta + 0x100U);
  assert(SFS_LoadPtrSlot(blobB + payloadOffset + 16) ==
         baseTag + 0x120U + relocDelta + 0x100U);
  assert((sliceB->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);

  /* Multishot REFMAP_ERR_BOUNDS rollback test (high CSR bit 1U << 3). */
  uint8_t *blobC = (uint8_t *)malloc(totalSize);
  assert(blobC != NULL);
  memset(blobC, 0, totalSize);
  memcpy(blobC + payloadOffset, srcStack, payloadSize);
  uintptr_t hiCsr[REFMAP_MAX_CSR_REGS];
  memset(hiCsr, 0, sizeof(hiCsr));
  hiCsr[3] = (uintptr_t)0xA1B2C3D4U;
  StackFrameSlice *sliceC = (StackFrameSlice *)blobC;
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             sliceC, (uintptr_t)(blobC + payloadOffset), payloadSize,
             IP_LEAF_REC, (uint16_t)(1U << 3), hiCsr, NULL, NULL, NULL) ==
         REFMAP_OK);
  uintptr_t tooSmall[2] = {0U, 0U};
  uintptr_t outP = 0U;
  uint16_t outM = 0xFFFFU;
  assert(StackSliceDelimccMultishot_PrepareResume(sliceC, &outP, tooSmall, 2U, &outM) ==
         REFMAP_ERR_BOUNDS);
  assert(outP == 0U && outM == 0U);
  assert((sliceC->flags & HELIX_MS_COPY_MASK) == 0U);
  assert(StackSliceDelimccMultishot_BeginResumeCopy(sliceC, &outP, tooSmall, 2U, &outM) ==
         REFMAP_ERR_BOUNDS);
  assert(outP == 0U && outM == 0U);
  assert((sliceC->flags & HELIX_MS_COPY_MASK) == 0U);
  assert(StackSliceDelimccMultishot_BeginResumeCopy(sliceC, &outP, exportedCsr,
                                               REFMAP_MAX_CSR_REGS, &outM) ==
         REFMAP_OK);
  assert(outM == (uint16_t)(1U << 3) && exportedCsr[3] == (uintptr_t)0xA1B2C3D4U);
  assert(StackSliceDelimccMultishot_EndResumeCopy(sliceC) == REFMAP_OK);
  assert((sliceC->flags & HELIX_MS_COPY_MASK) == 0U);
  free(blobC);

  free(blobB);
}

/* ---- P0-3b Multi-threaded contention stress test ---- */

typedef struct {
  StackFrameSlice *slice;
  const uint8_t *table;
  uint32_t tableSize;
  TestLookupCtx *lc;
  uint32_t payloadSize;
  int iterations;
  int ready;
  int stop;
  uint32_t copySuccesses;
  uint32_t relocateSuccesses;
  uint32_t busyRetries;
} StressCtx;

static void *stress_mutator_thread(void *arg) {
  StressCtx *ctx = (StressCtx *)arg;
  uint8_t localCopy[FRAME_SIZE_BYTES * 3U];
  uintptr_t exportedCsr[REFMAP_MAX_CSR_REGS];

  __atomic_fetch_add(&ctx->ready, 1, __ATOMIC_ACQ_REL);
  while (__atomic_load_n(&ctx->ready, __ATOMIC_ACQUIRE) < 2) {
    sched_yield();
  }
  for (int i = 0; i < ctx->iterations; ++i) {
    uintptr_t livePayload = 0U;
    uint16_t mask = 0U;
    int rc = StackSliceDelimccMultishot_BeginResumeCopy(
        ctx->slice, &livePayload, exportedCsr, REFMAP_MAX_CSR_REGS, &mask);
    if (rc == SFS_ERR_BUSY) {
      __atomic_fetch_add(&ctx->busyRetries, 1U, __ATOMIC_RELAXED);
      sched_yield();
      continue;
    }
    assert(rc == REFMAP_OK);
    assert(mask == 1U);
    memcpy(localCopy, (const void *)livePayload, ctx->payloadSize);

    /* Invariant: derived - base MUST NEVER be torn/unbiased during copy! */
    uintptr_t base0 = SFS_LoadPtrSlot(localCopy + 8);
    uintptr_t derived0 = SFS_LoadPtrSlot(localCopy + 16);
    uintptr_t base1 = SFS_LoadPtrSlot(localCopy + FRAME_SIZE_BYTES + 8);
    uintptr_t derived1 = SFS_LoadPtrSlot(localCopy + FRAME_SIZE_BYTES + 16);
    assert(derived0 - base0 == (uintptr_t)0x20U);
    assert(derived1 - base1 == (uintptr_t)0x30U);
    assert(exportedCsr[0] + (uintptr_t)0xB0U == base0);

    assert(StackSliceDelimccMultishot_EndResumeCopy(ctx->slice) == REFMAP_OK);
    __atomic_fetch_add(&ctx->copySuccesses, 1U, __ATOMIC_RELAXED);
  }
  __atomic_store_n(&ctx->stop, 1, __ATOMIC_RELEASE);
  return NULL;
}

static void *stress_gc_relocate_thread(void *arg) {
  StressCtx *ctx = (StressCtx *)arg;
  TestVisitCtx vc;
  __atomic_fetch_add(&ctx->ready, 1, __ATOMIC_ACQ_REL);
  while (__atomic_load_n(&ctx->ready, __ATOMIC_ACQUIRE) < 2) {
    sched_yield();
  }
  while (__atomic_load_n(&ctx->stop, __ATOMIC_ACQUIRE) == 0) {
    memset(&vc, 0, sizeof(vc));
    vc.doRelocate = true;
    vc.relocateDelta = (uintptr_t)0x10U;
    uint32_t walked = 0U;
    int rc = StackSliceDelimccMultishot_WalkConcurrent(
        ctx->slice, ctx->table, ctx->tableSize, test_lookup, ctx->lc,
        NULL, NULL, REFMAP_WALK_RELOCATE,
        test_slot_visitor, test_derived_observer, &vc, &walked);
    if (rc == SFS_ERR_BUSY) {
      __atomic_fetch_add(&ctx->busyRetries, 1U, __ATOMIC_RELAXED);
      sched_yield();
      continue;
    }
    assert(rc == REFMAP_OK);
    assert(walked == 3U);
    __atomic_fetch_add(&ctx->relocateSuccesses, 1U, __ATOMIC_RELAXED);
  }
  return NULL;
}

static void test_multishot_concurrent_copy_stress(const uint8_t *table,
                                                  uint32_t tableSize,
                                                  TestLookupCtx *lc) {
  const uint32_t payloadSize = FRAME_SIZE_BYTES * 3U;
  const size_t totalSize = StackSliceDelimccMultishot_CalcBufferSize(payloadSize, 0U);
  const size_t payloadOffset = StackSliceDelimccMultishot_PayloadOffset(0U);

  uint8_t *blob = (uint8_t *)malloc(totalSize);
  assert(blob != NULL);
  memset(blob, 0, totalSize);

  uintptr_t topCsr0 = 0U;
  populate_3frame_stack(blob + payloadOffset, (uintptr_t)0x70000000U, &topCsr0);
  uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
  memset(csrSlots, 0, sizeof(csrSlots));
  csrSlots[0] = topCsr0;

  StackFrameSlice *slice = (StackFrameSlice *)blob;
  assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
             slice, (uintptr_t)(blob + payloadOffset), payloadSize,
             IP_LEAF_REC, 1U, csrSlots, NULL, NULL, NULL) == REFMAP_OK);

  StressCtx ctx;
  memset(&ctx, 0, sizeof(ctx));
  ctx.slice = slice;
  ctx.table = table;
  ctx.tableSize = tableSize;
  ctx.lc = lc;
  ctx.payloadSize = payloadSize;
  ctx.iterations = 50000;

  pthread_t mutator, gc;
  assert(pthread_create(&mutator, NULL, stress_mutator_thread, &ctx) == 0);
  assert(pthread_create(&gc, NULL, stress_gc_relocate_thread, &ctx) == 0);
  assert(pthread_join(mutator, NULL) == 0);
  assert(pthread_join(gc, NULL) == 0);

  assert(ctx.copySuccesses > 0U);
  assert((slice->flags & HELIX_MS_COPY_MASK) == 0U);
  assert((slice->flags & SFS_STATE_MASK) == SFS_STATE_PUBLISHED);
  printf("  stress: copies=%u relocates=%u busyRetries=%u\n",
         ctx.copySuccesses, ctx.relocateSuccesses, ctx.busyRetries);

  free(blob);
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
  test_oneshot_guard_page_skip();
  test_multishot_size_helpers_and_errors(refMapTable, tableSize, &lc);
  test_multishot_move_and_resume(refMapTable, tableSize, &lc);
  test_multishot_concurrent_copy_stress(refMapTable, tableSize, &lc);

  printf("PASS: test_delimcc_shims\n");
  return 0;
}
