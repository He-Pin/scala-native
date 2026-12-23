/*
 * helix_stack_frame_v2_test.c - Unit & integration tests for Stage 1
 * HelixStackFrameV2 bridge (fail-closed behavior, SFS_LOOKUP_C_TRANSITION
 * .eh_frame pierce, active carrier stack immutability, and pin honoring).
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "gc/helix/HelixStackFrameV2.h"

/* Minimal byte-writer helpers for synthetic StackMap v3 and .eh_frame. */
typedef struct Buf {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buf;

static void bufReserve(Buf *b, size_t extra) {
    if (b->len + extra <= b->cap) {
        return;
    }
    size_t ncap = b->cap ? b->cap * 2u : 256u;
    while (ncap < b->len + extra) {
        ncap *= 2u;
    }
    b->data = (uint8_t *)realloc(b->data, ncap);
    assert(b->data != NULL);
    b->cap = ncap;
}

static void bufU8(Buf *b, uint8_t v) {
    bufReserve(b, 1);
    b->data[b->len++] = v;
}

static void bufU16(Buf *b, uint16_t v) {
    bufReserve(b, 2);
    memcpy(b->data + b->len, &v, 2);
    b->len += 2;
}

static void bufU32(Buf *b, uint32_t v) {
    bufReserve(b, 4);
    memcpy(b->data + b->len, &v, 4);
    b->len += 4;
}

static void bufU64(Buf *b, uint64_t v) {
    bufReserve(b, 8);
    memcpy(b->data + b->len, &v, 8);
    b->len += 8;
}

static void bufAlign8(Buf *b) {
    while ((b->len & 7u) != 0u) {
        bufU8(b, 0);
    }
}

static void bufAlign4(Buf *b) {
    while ((b->len & 3u) != 0u) {
        bufU8(b, 0);
    }
}

static void bufPatchU32(Buf *b, size_t off, uint32_t v) {
    memcpy(b->data + off, &v, 4);
}

static void bufWriteLoc(Buf *b, uint8_t type, uint16_t reg, int32_t off) {
    bufU8(b, type);
    bufU8(b, 0); /* reserved */
    bufU16(b, 8); /* size */
    bufU16(b, reg);
    bufU16(b, 0); /* reserved */
    bufU32(b, (uint32_t)off);
}

/* Build an x86_64 .eh_frame with one CIE and one FDE for a C transition frame
 * spanning [cPcBegin, cPcBegin + cPcRange):
 *   CFA = rsp + 64, RA at [CFA - 8] (rsp + 56), rbx (dwarf 3) at [CFA - 16] (rsp + 48).
 */
static void buildCTransitionEhFrame(Buf *b, uint64_t cPcBegin, uint64_t cPcRange) {
    /* CIE */
    size_t cieLenOff = b->len;
    bufU32(b, 0);
    size_t cieBody = b->len;
    bufU32(b, 0); /* CIE_id = 0 */
    bufU8(b, 1);  /* version 1 */
    bufU8(b, 'z');
    bufU8(b, 'R');
    bufU8(b, 0);
    bufU8(b, 1);    /* code_align = 1 */
    bufU8(b, 0x78); /* data_align = -8 (SLEB128) */
    bufU8(b, 16);   /* RA = reg 16 (x86_64 rip) */
    bufU8(b, 1);    /* aug len = 1 */
    bufU8(b, 0x00); /* DW_EH_PE_absptr */
    /* DW_CFA_def_cfa rsp(7), 8 */
    bufU8(b, 0x0c);
    bufU8(b, 7);
    bufU8(b, 8);
    /* DW_CFA_offset rip(16), 1 (factored * -8 = -8) */
    bufU8(b, 0x90);
    bufU8(b, 1);
    bufAlign4(b);
    bufPatchU32(b, cieLenOff, (uint32_t)(b->len - cieBody));

    /* FDE */
    size_t fdeLenOff = b->len;
    bufU32(b, 0);
    size_t fdeBody = b->len;
    uint32_t ciePtr = (uint32_t)(fdeBody - cieLenOff);
    bufU32(b, ciePtr);
    bufU64(b, cPcBegin);
    bufU64(b, cPcRange);
    bufU8(b, 0); /* aug len = 0 */
    /* DW_CFA_def_cfa_offset 64 */
    bufU8(b, 0x0e);
    bufU8(b, 64);
    /* DW_CFA_offset rbx(3), 2 (factored * -8 = -16 => rsp + 48) */
    bufU8(b, 0x83);
    bufU8(b, 2);
    bufAlign4(b);
    bufPatchU32(b, fdeLenOff, (uint32_t)(b->len - fdeBody));

    /* Terminator */
    bufU32(b, 0);
}

typedef struct TestWalkCtx {
    void *directSlots[16];
    size_t directCount;
    void *derivedSlots[16];
    void *derivedBases[16];
    size_t derivedCount;
    uintptr_t fbSps[8];
    uint32_t fbBytes[8];
    uintptr_t fbIps[8];
    size_t fbCount;
} TestWalkCtx;

static void testSlotFn(void **slot, bool isDerived, void **baseSlot, void *raw) {
    TestWalkCtx *c = (TestWalkCtx *)raw;
    if (isDerived) {
        assert(c->derivedCount < 16);
        c->derivedSlots[c->derivedCount] = slot;
        c->derivedBases[c->derivedCount] = baseSlot;
        c->derivedCount++;
    } else {
        assert(c->directCount < 16);
        c->directSlots[c->directCount++] = slot;
    }
}

static int testFallbackFn(uintptr_t curSp, uint32_t remainingBytes,
                          uintptr_t curIP, void *raw) {
    TestWalkCtx *c = (TestWalkCtx *)raw;
    assert(c->fbCount < 8);
    c->fbSps[c->fbCount] = curSp;
    c->fbBytes[c->fbCount] = remainingBytes;
    c->fbIps[c->fbCount] = curIP;
    c->fbCount++;
    return 0;
}

static void test_fail_closed_missing_inputs(void) {
    HelixStackFrameV2State st;
    assert(!HelixStackFrameV2_InitFromBuffers(&st, NULL, 0, NULL, 0, 0, 0,
                                              CFI_ARCH_X86_64));
    uint8_t garbage[8] = {99, 0, 0, 0, 0, 0, 0, 0};
    assert(!HelixStackFrameV2_InitFromBuffers(&st, garbage, sizeof(garbage),
                                              NULL, 0, 0, 0, CFI_ARCH_X86_64));
    SafepointFrameInfo info;
    assert(HelixStackFrameV2_Lookup(&st, 0x1000, &info) == SFS_LOOKUP_UNKNOWN);
    HelixSfv2WalkResult res;
    assert(!HelixStackFrameV2_WalkCarrierStackSTW(&st, 0x1000, 0x2000, 0x3000,
                                                  testSlotFn, testFallbackFn,
                                                  NULL, &res));
    HelixStackFrameV2_Destroy(&st);
    printf("[PASS] test_fail_closed_missing_inputs\n");
}

static void test_missing_eh_frame_falls_back(void) {
    /* One managed frame at 0x1000 + 0x10, frameSize = 32, 1 indirect root at sp+8 */
    Buf sm = {0};
    bufU8(&sm, 3);
    bufU8(&sm, 0);
    bufU16(&sm, 0);
    bufU32(&sm, 1); /* numFunctions */
    bufU32(&sm, 0); /* numConstants */
    bufU32(&sm, 1); /* numRecords */
    bufU64(&sm, 0x1000);
    bufU64(&sm, 32); /* stackSize */
    bufU64(&sm, 1);  /* recordCount */

    bufU64(&sm, 1);    /* patchPointID */
    bufU32(&sm, 0x10); /* instOffset */
    bufU16(&sm, 0);    /* reserved */
    bufU16(&sm, 5);    /* 3 CC + 1 base + 1 derived */
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_INDIRECT, 7, 8);
    bufWriteLoc(&sm, SMV2_LOC_INDIRECT, 7, 8);
    bufAlign8(&sm);
    bufU16(&sm, 0); /* numLiveOuts */
    bufAlign8(&sm);

    HelixStackFrameV2State st;
    assert(HelixStackFrameV2_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0,
                                             0, CFI_ARCH_X86_64));
    assert(st.smReady);
    assert(!st.cfiReady);

    SafepointFrameInfo info;
    assert(HelixStackFrameV2_Lookup(&st, 0x1010, &info) == SFS_LOOKUP_EXACT);
    assert(HelixStackFrameV2_Lookup(&st, 0x2010, &info) == SFS_LOOKUP_UNKNOWN);

    /* Fake stack: frame0 (40B = 32 + 8 ret slot) + unknown tail (64B) */
    uint8_t stack[128] __attribute__((aligned(16)));
    uint8_t stackCopy[128];
    memset(stack, 0, sizeof(stack));
    uintptr_t dummyObj = 0xDEADBEEF00001000ULL;
    uintptr_t cRetAddr = 0x2010ULL; /* not in stackmaps, no .eh_frame */
    memcpy(stack + 8, &dummyObj, 8);
    memcpy(stack + 32, &cRetAddr, 8);
    memcpy(stackCopy, stack, sizeof(stack));

    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfv2WalkResult res;
    assert(HelixStackFrameV2_WalkCarrierStackSTW(&st, 0x1010, (uintptr_t)stack,
                                                 (uintptr_t)(stack + sizeof(stack)),
                                                 testSlotFn, testFallbackFn,
                                                 &wctx, &res));
    assert(res.framesWalked == 2); /* 1 managed + 1 unknown tail */
    assert(wctx.directCount == 1);
    assert(wctx.directSlots[0] == (void *)(stack + 8));
    assert(res.fellBack);
    assert(wctx.fbCount == 1);
    assert(wctx.fbIps[0] == 0x2010ULL);
    assert(memcmp(stack, stackCopy, sizeof(stack)) == 0);

    HelixStackFrameV2_Destroy(&st);
    free(sm.data);
    printf("[PASS] test_missing_eh_frame_falls_back\n");
}

static void test_c_transition_bridge_e2e(void) {
    /* Two managed functions:
     *   func0 @ 0x1000, size=32, rec @ +0x10 (1 direct root at rsp+8)
     *   func1 @ 0x3000, size=48, rec @ +0x20 (1 direct root at rsp+16, 1 CSR root in rbx(3))
     * One C transition frame:
     *   cfunc @ 0x2000..0x2080, CFA=rsp+64, RA at rsp+56, rbx saved at rsp+48.
     */
    Buf sm = {0};
    bufU8(&sm, 3);
    bufU8(&sm, 0);
    bufU16(&sm, 0);
    bufU32(&sm, 2); /* numFunctions */
    bufU32(&sm, 0); /* numConstants */
    bufU32(&sm, 2); /* numRecords */

    bufU64(&sm, 0x1000);
    bufU64(&sm, 32);
    bufU64(&sm, 1);

    bufU64(&sm, 0x3000);
    bufU64(&sm, 48);
    bufU64(&sm, 1);

    /* rec0: func0 + 0x10 (base at rsp+8, derived at rsp+16) */
    bufU64(&sm, 1);
    bufU32(&sm, 0x10);
    bufU16(&sm, 0);
    bufU16(&sm, 5);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_INDIRECT, 7, 8);
    bufWriteLoc(&sm, SMV2_LOC_INDIRECT, 7, 16);
    bufAlign8(&sm);
    bufU16(&sm, 0);
    bufAlign8(&sm);

    /* rec1: func1 + 0x20 (stack root at rsp+16 + CSR root in rbx(3)) */
    bufU64(&sm, 2);
    bufU32(&sm, 0x20);
    bufU16(&sm, 0);
    bufU16(&sm, 7);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SMV2_LOC_INDIRECT, 7, 16);
    bufWriteLoc(&sm, SMV2_LOC_INDIRECT, 7, 16);
    bufWriteLoc(&sm, SMV2_LOC_REGISTER, 3, 0);
    bufWriteLoc(&sm, SMV2_LOC_REGISTER, 3, 0);
    bufAlign8(&sm);
    bufU16(&sm, 0);
    bufAlign8(&sm);

    Buf eh = {0};
    buildCTransitionEhFrame(&eh, 0x2000, 0x80);

    const uintptr_t pieSlide = 0x555500000000ULL;
    HelixStackFrameV2State st;
    assert(HelixStackFrameV2_InitFromBuffers(&st, sm.data, sm.len, eh.data,
                                             eh.len, 0x0, pieSlide,
                                             CFI_ARCH_X86_64));
    assert(st.smReady);
    assert(st.cfiReady);

    SafepointFrameInfo info;
    assert(HelixStackFrameV2_Lookup(&st, pieSlide + 0x2010, &info) ==
           SFS_LOOKUP_C_TRANSITION);
    assert(info.callerSpDeltaBytes == 64);
    assert(info.returnAddrOffset == 56);

    /* Layout:
     *   [0..39]    frame0 (sp0=0, frameSize=32, callerSpDelta=40, ret @ 32 = pieSlide + 0x2010)
     *   [40..103]  C frame (sp1=40, callerSpDelta=64, rbx @ 40+48=88, ret @ 40+56=96 = pieSlide + 0x3020)
     *   [104..159] frame2 (sp2=104, frameSize=48, stack root @ 104+16=120, ret @ 104+48=152 = 0)
     */
    uint8_t stack[160] __attribute__((aligned(16)));
    uint8_t stackCopy[160];
    memset(stack, 0, sizeof(stack));

    uintptr_t obj0 = 0xAAAA000000001000ULL;
    uintptr_t obj1 = 0xAAAA000000002000ULL;
    uintptr_t obj2 = 0xAAAA000000003000ULL;
    uintptr_t retToC = pieSlide + 0x2010ULL;
    uintptr_t retToF1 = pieSlide + 0x3020ULL;
    uintptr_t retEnd = 0ULL;

    memcpy(stack + 8, &obj0, 8);
    memcpy(stack + 32, &retToC, 8);
    memcpy(stack + 88, &obj2, 8);     /* saved rbx inside C transition frame */
    memcpy(stack + 96, &retToF1, 8);
    memcpy(stack + 120, &obj1, 8);
    memcpy(stack + 152, &retEnd, 8);
    memcpy(stackCopy, stack, sizeof(stack));

    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfv2WalkResult res;
    assert(HelixStackFrameV2_WalkCarrierStackSTW(&st, pieSlide + 0x1010,
                                                 (uintptr_t)stack,
                                                 (uintptr_t)(stack + sizeof(stack)),
                                                 testSlotFn, testFallbackFn,
                                                 &wctx, &res));
    /* C transition frame pierced: fallback scanned ONLY the 64B C frame! */
    assert(res.framesWalked == 3); /* 2 managed + 1 C transition */
    assert(res.fallbackFrames == 1);
    assert(wctx.fbCount == 1);
    assert(wctx.fbSps[0] == (uintptr_t)(stack + 40));
    assert(wctx.fbBytes[0] == 64);

    /* Direct slots visited: frame0 [stack+8], frame2 [stack+120], and frame2 CSR rbx [stack+88]. */
    assert(wctx.directCount == 3);
    assert(wctx.directSlots[0] == (void *)(stack + 8));
    bool sawStack120 = false, sawCsr88 = false;
    for (size_t i = 0; i < wctx.directCount; i++) {
        if (wctx.directSlots[i] == (void *)(stack + 120)) sawStack120 = true;
        if (wctx.directSlots[i] == (void *)(stack + 88)) sawCsr88 = true;
    }
    assert(sawStack120);
    assert(sawCsr88);

    /* Derived slot in frame0 (rsp+16) paired with base slot (rsp+8). */
    assert(wctx.derivedCount == 1);
    assert(wctx.derivedSlots[0] == (void *)(stack + 16));
    assert(wctx.derivedBases[0] == (void *)(stack + 8));

    /* Active carrier stack was strictly read-only (zero writes). */
    assert(memcmp(stack, stackCopy, sizeof(stack)) == 0);

    HelixStackFrameV2_Destroy(&st);
    free(sm.data);
    free(eh.data);
    printf("[PASS] test_c_transition_bridge_e2e\n");
}

static void test_narrow_slot_rejected_fail_closed(void) {
    /* Encode a ReferenceMap entry with REFMAP_FLAG_NARROW_SLOTS (1 slot at +8). */
    int32_t slotOffs[1] = {8};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.flags = REFMAP_FLAG_NARROW_SLOTS;
    raw.directStackCount = 1;
    raw.directStackOffsetsBytes = slotOffs;

    uint8_t scratch[256];
    uint8_t pool[64];
    uint32_t poolBytes = 0;
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           pool, sizeof(pool),
                                           &poolBytes) == REFMAP_OK);

    /* Build a minimal StackFrameV2State with one frame pointing to the narrow map. */
    HelixStackFrameV2State st;
    memset(&st, 0, sizeof(st));
    st.initialized = true;
    st.smReady = true;
    st.smIndex.pool = (uint8_t *)malloc(poolBytes);
    assert(st.smIndex.pool != NULL);
    memcpy(st.smIndex.pool, pool, poolBytes);
    st.smIndex.poolSize = poolBytes;
    st.smIndex.count = 1;
    st.smIndex.pcs = (uintptr_t *)malloc(sizeof(uintptr_t));
    st.smIndex.frames = (SafepointFrameInfo *)calloc(1, sizeof(SafepointFrameInfo));
    assert(st.smIndex.pcs != NULL && st.smIndex.frames != NULL);
    st.smIndex.pcs[0] = 0x4010ULL;
    st.smIndex.frames[0].mapOffset = 0U;
    st.smIndex.frames[0].frameSizeBytes = 32U;
    st.smIndex.frames[0].callerSpDeltaBytes = 40U;
    st.smIndex.frames[0].returnAddrOffset = 32;

    uint8_t stack[64] __attribute__((aligned(16)));
    memset(stack, 0, sizeof(stack));
    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfv2WalkResult res;
    assert(!HelixStackFrameV2_WalkCarrierStackSTW(&st, 0x4010ULL,
                                                  (uintptr_t)stack,
                                                  (uintptr_t)(stack + sizeof(stack)),
                                                  testSlotFn, testFallbackFn,
                                                  &wctx, &res));
    assert(res.status == REFMAP_ERR_FORMAT);
    assert(res.fellBack);
    assert(wctx.directCount == 0);
    assert(wctx.derivedCount == 0);

    HelixStackFrameV2_Destroy(&st);
    printf("[PASS] test_narrow_slot_rejected_fail_closed\n");
}

static void test_load_self_fail_closed_smoke(void) {
    HelixStackFrameV2State st;
    /* Test binary has no .llvm_stackmaps section; must fail closed cleanly. */
    assert(!HelixStackFrameV2_LoadSelf(&st));
    assert(!st.smReady);
    HelixStackFrameV2_Destroy(&st);
    printf("[PASS] test_load_self_fail_closed_smoke\n");
}

int main(void) {
    test_fail_closed_missing_inputs();
    test_missing_eh_frame_falls_back();
    test_c_transition_bridge_e2e();
    test_narrow_slot_rejected_fail_closed();
    test_load_self_fail_closed_smoke();
    printf("ALL HelixStackFrameV2 Stage 1 tests PASSED\n");
    return 0;
}
