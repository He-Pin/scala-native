#define _DEFAULT_SOURCE
/*
 * helix_stack_frame_test.c - Unit & integration tests for Stage 1
 * HelixStackFrame bridge (fail-closed behavior, SFS_LOOKUP_C_TRANSITION
 * .eh_frame pierce, active carrier stack immutability, and pin honoring).
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#include "gc/helix/HelixStackFrame.h"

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
    bufU8(b, 0);  /* reserved */
    bufU16(b, 8); /* size */
    bufU16(b, reg);
    bufU16(b, 0); /* reserved */
    bufU32(b, (uint32_t)off);
}

static uint16_t hostSpDwarfReg(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 31u;
#else
    return 7u;
#endif
}

static uint16_t hostCsr0DwarfReg(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 19u; /* x19 -> CSR idx 0 */
#else
    return 3u;  /* rbx -> CSR idx 0 */
#endif
}

static uint8_t hostRaDwarfReg(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 30u; /* x30 (lr) */
#else
    return 16u; /* rip */
#endif
}

static uint64_t hostStackSizeForCallerDelta(uint64_t callerDelta) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return callerDelta;
#else
    return callerDelta - 8u;
#endif
}

/* Build a host-ABI .eh_frame with one CIE and one FDE for a C transition frame
 * spanning [cPcBegin, cPcBegin + cPcRange):
 *   CFA = sp + 64, RA at [CFA - 8] (sp + 56), CSR0 at [CFA - 16] (sp + 48).
 */
static void buildCTransitionEhFrame(Buf *b, uint64_t cPcBegin,
                                    uint64_t cPcRange) {
    uint8_t spReg = (uint8_t)hostSpDwarfReg();
    uint8_t raReg = hostRaDwarfReg();
    uint8_t csr0Reg = (uint8_t)hostCsr0DwarfReg();
    /* CIE */
    size_t cieLenOff = b->len;
    bufU32(b, 0);
    size_t cieBody = b->len;
    bufU32(b, 0); /* CIE_id = 0 */
    bufU8(b, 1);  /* version 1 */
    bufU8(b, 'z');
    bufU8(b, 'R');
    bufU8(b, 0);
    bufU8(b, 1);     /* code_align = 1 */
    bufU8(b, 0x78);  /* data_align = -8 (SLEB128) */
    bufU8(b, raReg); /* RA register */
    bufU8(b, 1);     /* aug len = 1 */
    bufU8(b, 0x00);  /* DW_EH_PE_absptr */
    /* DW_CFA_def_cfa spReg, 8 */
    bufU8(b, 0x0c);
    bufU8(b, spReg);
    bufU8(b, 8);
    /* DW_CFA_offset raReg, 1 (factored * -8 = -8) */
    bufU8(b, (uint8_t)(0x80u | raReg));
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
    /* DW_CFA_offset csr0Reg, 2 (factored * -8 = -16 => sp + 48) */
    bufU8(b, (uint8_t)(0x80u | csr0Reg));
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

static void testSlotFn(void **slot, bool isDerived, void **baseSlot,
                       void *raw) {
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
    HelixStackFrameState st;
    assert(!HelixStackFrame_InitFromBuffers(&st, NULL, 0, NULL, 0, 0, 0,
                                            CFI_ARCH_HOST));
    uint8_t garbage[8] = {99, 0, 0, 0, 0, 0, 0, 0};
    assert(!HelixStackFrame_InitFromBuffers(&st, garbage, sizeof(garbage), NULL,
                                            0, 0, 0, CFI_ARCH_HOST));
    SafepointFrameInfo info;
    assert(HelixStackFrame_Lookup(&st, 0x1000, &info) == SFS_LOOKUP_UNKNOWN);
    HelixSfWalkResult res;
    assert(!HelixStackFrame_WalkCarrierStackSTW(
        &st, 0x1000, 0x2000, 0x3000, testSlotFn, testFallbackFn, NULL, &res));
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_fail_closed_missing_inputs\n");
}

static void test_missing_eh_frame_falls_back(void) {
    /* One managed frame at 0x1000 + 0x10, callerSpDelta = 40, 1 indirect root
     * at sp+8 */
    uint16_t spReg = hostSpDwarfReg();
    Buf sm = {0};
    bufU8(&sm, 3);
    bufU8(&sm, 0);
    bufU16(&sm, 0);
    bufU32(&sm, 1); /* numFunctions */
    bufU32(&sm, 0); /* numConstants */
    bufU32(&sm, 1); /* numRecords */
    bufU64(&sm, 0x1000);
    bufU64(&sm, hostStackSizeForCallerDelta(40u)); /* stackSize */
    bufU64(&sm, 1);                                /* recordCount */

    bufU64(&sm, 1);    /* patchPointID */
    bufU32(&sm, 0x10); /* instOffset */
    bufU16(&sm, 0);    /* reserved */
    bufU16(&sm, 5);    /* 3 CC + 1 base + 1 derived */
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, spReg, 8);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, spReg, 8);
    bufAlign8(&sm);
    bufU16(&sm, 0); /* numLiveOuts */
    bufAlign8(&sm);

    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0, 0,
                                           CFI_ARCH_HOST));
    assert(st.smReady);
    assert(!st.cfiReady);

    SafepointFrameInfo info;
    assert(HelixStackFrame_Lookup(&st, 0x1010, &info) == SFS_LOOKUP_EXACT);
    assert(HelixStackFrame_Lookup(&st, 0x2010, &info) == SFS_LOOKUP_UNKNOWN);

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
    HelixSfWalkResult res;
    assert(HelixStackFrame_WalkCarrierStackSTW(
        &st, 0x1010, (uintptr_t)stack, (uintptr_t)(stack + sizeof(stack)),
        testSlotFn, testFallbackFn, &wctx, &res));
    assert(res.framesWalked == 2); /* 1 managed + 1 unknown tail */
    assert(wctx.directCount == 1);
    assert(wctx.directSlots[0] == (void *)(stack + 8));
    assert(res.fellBack);
    assert(wctx.fbCount == 1);
    assert(wctx.fbIps[0] == 0x2010ULL);
    assert(memcmp(stack, stackCopy, sizeof(stack)) == 0);

    HelixStackFrame_Destroy(&st);
    free(sm.data);
    printf("[PASS] test_missing_eh_frame_falls_back\n");
}

static void test_c_transition_bridge_e2e(void) {
    /* Two managed functions:
     *   func0 @ 0x1000, size=32, rec @ +0x10 (1 direct root at rsp+8)
     *   func1 @ 0x3000, size=48, rec @ +0x20 (1 direct root at rsp+16, 1 CSR
     * root in rbx(3)) One C transition frame: cfunc @ 0x2000..0x2080,
     * CFA=rsp+64, RA at rsp+56, rbx saved at rsp+48.
     */
    uint16_t spReg = hostSpDwarfReg();
    uint16_t csr0Reg = hostCsr0DwarfReg();
    Buf sm = {0};
    bufU8(&sm, 3);
    bufU8(&sm, 0);
    bufU16(&sm, 0);
    bufU32(&sm, 2); /* numFunctions */
    bufU32(&sm, 0); /* numConstants */
    bufU32(&sm, 2); /* numRecords */

    bufU64(&sm, 0x1000);
    bufU64(&sm, hostStackSizeForCallerDelta(40u));
    bufU64(&sm, 1);

    bufU64(&sm, 0x3000);
    bufU64(&sm, hostStackSizeForCallerDelta(56u));
    bufU64(&sm, 1);

    /* rec0: func0 + 0x10 (base at sp+8, derived at sp+16) */
    bufU64(&sm, 1);
    bufU32(&sm, 0x10);
    bufU16(&sm, 0);
    bufU16(&sm, 5);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, spReg, 8);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, spReg, 16);
    bufAlign8(&sm);
    bufU16(&sm, 0);
    bufAlign8(&sm);

    /* rec1: func1 + 0x20 (stack root at sp+16 + CSR0 root) */
    bufU64(&sm, 2);
    bufU32(&sm, 0x20);
    bufU16(&sm, 0);
    bufU16(&sm, 7);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, spReg, 16);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, spReg, 16);
    bufWriteLoc(&sm, SM_LOC_REGISTER, csr0Reg, 0);
    bufWriteLoc(&sm, SM_LOC_REGISTER, csr0Reg, 0);
    bufAlign8(&sm);
    bufU16(&sm, 0);
    bufAlign8(&sm);

    Buf eh = {0};
    buildCTransitionEhFrame(&eh, 0x2000, 0x80);

    const uintptr_t pieSlide = 0x555500000000ULL;
    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(
        &st, sm.data, sm.len, eh.data, eh.len, 0x0, pieSlide, CFI_ARCH_HOST));
    assert(st.smReady);
    assert(st.cfiReady);

    SafepointFrameInfo info;
    assert(HelixStackFrame_Lookup(&st, pieSlide + 0x2010, &info) ==
           SFS_LOOKUP_C_TRANSITION);
    assert(info.callerSpDeltaBytes == 64);
    assert(info.returnAddrOffset == 56);

    /* Layout:
     *   [0..39]    frame0 (sp0=0, frameSize=32, callerSpDelta=40, ret @ 32 =
     * pieSlide + 0x2010) [40..103]  C frame (sp1=40, callerSpDelta=64, rbx @
     * 40+48=88, ret @ 40+56=96 = pieSlide + 0x3020) [104..159] frame2 (sp2=104,
     * frameSize=48, stack root @ 104+16=120, ret @ 104+48=152 = 0)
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
    memcpy(stack + 88, &obj2, 8); /* saved rbx inside C transition frame */
    memcpy(stack + 96, &retToF1, 8);
    memcpy(stack + 120, &obj1, 8);
    memcpy(stack + 152, &retEnd, 8);
    memcpy(stackCopy, stack, sizeof(stack));

    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfWalkResult res;
    assert(HelixStackFrame_WalkCarrierStackSTW(
        &st, pieSlide + 0x1010, (uintptr_t)stack,
        (uintptr_t)(stack + sizeof(stack)), testSlotFn, testFallbackFn, &wctx,
        &res));
    /* C transition frame pierced: fallback scanned ONLY the 64B C frame! */
    assert(res.framesWalked == 3); /* 2 managed + 1 C transition */
    assert(res.fallbackFrames == 1);
    assert(wctx.fbCount == 1);
    assert(wctx.fbSps[0] == (uintptr_t)(stack + 40));
    assert(wctx.fbBytes[0] == 64);

    /* Direct slots visited: frame0 [stack+8], frame2 [stack+120], and frame2
     * CSR rbx [stack+88]. */
    assert(wctx.directCount == 3);
    assert(wctx.directSlots[0] == (void *)(stack + 8));
    bool sawStack120 = false, sawCsr88 = false;
    for (size_t i = 0; i < wctx.directCount; i++) {
        if (wctx.directSlots[i] == (void *)(stack + 120))
            sawStack120 = true;
        if (wctx.directSlots[i] == (void *)(stack + 88))
            sawCsr88 = true;
    }
    assert(sawStack120);
    assert(sawCsr88);

    /* Derived slot in frame0 (rsp+16) paired with base slot (rsp+8). */
    assert(wctx.derivedCount == 1);
    assert(wctx.derivedSlots[0] == (void *)(stack + 16));
    assert(wctx.derivedBases[0] == (void *)(stack + 8));

    /* Active carrier stack was strictly read-only (zero writes). */
    assert(memcmp(stack, stackCopy, sizeof(stack)) == 0);

    HelixStackFrame_Destroy(&st);
    free(sm.data);
    free(eh.data);
    printf("[PASS] test_c_transition_bridge_e2e\n");
}

static void test_narrow_slot_rejected_fail_closed(void) {
    /* Encode a ReferenceMap entry with REFMAP_FLAG_NARROW_SLOTS (1 slot at +8).
     */
    int32_t slotOffs[1] = {8};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.flags = REFMAP_FLAG_NARROW_SLOTS;
    raw.directStackCount = 1;
    raw.directStackOffsetsBytes = slotOffs;

    uint8_t scratch[256];
    uint8_t pool[64];
    uint32_t poolBytes = 0;
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolBytes) == REFMAP_OK);

    /* Build a minimal StackFrameState with one frame pointing to the narrow
     * map. */
    HelixStackFrameState st;
    memset(&st, 0, sizeof(st));
    st.initialized = true;
    st.smReady = true;
    st.smIndex.pool = (uint8_t *)malloc(poolBytes);
    assert(st.smIndex.pool != NULL);
    memcpy(st.smIndex.pool, pool, poolBytes);
    st.smIndex.poolSize = poolBytes;
    st.smIndex.count = 1;
    st.smIndex.pcs = (uintptr_t *)malloc(sizeof(uintptr_t));
    st.smIndex.frames =
        (SafepointFrameInfo *)calloc(1, sizeof(SafepointFrameInfo));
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
    HelixSfWalkResult res;
    assert(!HelixStackFrame_WalkCarrierStackSTW(
        &st, 0x4010ULL, (uintptr_t)stack, (uintptr_t)(stack + sizeof(stack)),
        testSlotFn, testFallbackFn, &wctx, &res));
    assert(res.status == REFMAP_ERR_FORMAT);
    assert(res.fellBack);
    assert(wctx.directCount == 0);
    assert(wctx.derivedCount == 0);

    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_narrow_slot_rejected_fail_closed\n");
}

static void test_load_self_fail_closed_smoke(void) {
    HelixStackFrameState st;
    /* Test binary has no .llvm_stackmaps section; must fail closed cleanly. */
    assert(!HelixStackFrame_LoadSelf(&st));
    assert(!st.smReady);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_load_self_fail_closed_smoke\n");
}

static void buildOneshotStackMap(Buf *sm, uint64_t fnAddr, uint64_t stackSize,
                                 uint32_t offsetDelta, int32_t rootSlotOff,
                                 bool includeRoot) {
    memset(sm, 0, sizeof(*sm));
    bufU8(sm, 3); /* version 3 */
    bufU8(sm, 0);
    bufU16(sm, 0);
    bufU32(sm, 1); /* numFunctions */
    bufU32(sm, 0); /* numConstants */
    bufU32(sm, 1); /* numRecords */
    bufU64(sm, fnAddr);
    bufU64(sm, stackSize);
    bufU64(sm, 1); /* recordCount */
    bufU64(sm, 1); /* patchpoint ID */
    bufU32(sm, offsetDelta);
    bufU16(sm, 0);
    bufU16(sm, includeRoot ? 5 : 3);
    /* Header locations: callingConv, numDeopt, numMeta */
    bufWriteLoc(sm, 4, 0, 0);
    bufWriteLoc(sm, 4, 0, 0);
    bufWriteLoc(sm, 4, 0, 0);
    if (includeRoot) {
        uint16_t spReg = hostSpDwarfReg();
        bufWriteLoc(sm, 3, spReg, rootSlotOff);
        bufWriteLoc(sm, 3, spReg, rootSlotOff);
    }
    bufAlign8(sm);
    bufU16(sm, 0); /* numLiveOuts */
    bufAlign8(sm);
}

typedef struct TestMockHandle {
    void *sfs;
    struct TestMockHandle *next;
    void *youngCleanHandle;
    void *oldMarkScannedHandle;
} TestMockHandle;

static bool testMockChainVisitor(void *handle, HelixSfVisitSliceFn visitFn,
                                 void *ctx) {
    TestMockHandle *mh = (TestMockHandle *)handle;
    if (mh == NULL || visitFn == NULL) {
        return false;
    }
    bool anyDirty = false;
    for (TestMockHandle *it = mh; it != NULL; it = it->next) {
        if (it->sfs == NULL) {
            anyDirty = true;
        } else if (visitFn(it->sfs, ctx)) {
            anyDirty = true;
        }
    }
    return anyDirty;
}

typedef struct TestFallbackRangeCtx {
    uint32_t calls;
    uintptr_t guardStart;
    uintptr_t guardEnd;
    uint32_t totalBytes;
} TestFallbackRangeCtx;

static int testGuardAwareFallbackFn(uintptr_t curSp, uint32_t remainingBytes,
                                    uintptr_t curIP, void *rawCtx) {
    (void)curIP;
    TestFallbackRangeCtx *fctx = (TestFallbackRangeCtx *)rawCtx;
    fctx->calls++;
    fctx->totalBytes += remainingBytes;
    if (fctx->guardEnd > fctx->guardStart) {
        uintptr_t end = curSp + remainingBytes;
        /* Ensure we never touch the PROT_NONE guard page interval. */
        assert(end <= fctx->guardStart || curSp >= fctx->guardEnd);
    }
    /* Read first and last byte to prove the range is mapped and readable. */
    if (remainingBytes > 0) {
        volatile uint8_t b0 = *(const volatile uint8_t *)curSp;
        volatile uint8_t b1 =
            *(const volatile uint8_t *)(curSp + remainingBytes - 1U);
        (void)b0;
        (void)b1;
    }
    return 0;
}

static void test_stage2_oneshot_dirty_clean_o1_skip(void) {
    Buf sm;
    buildOneshotStackMap(&sm, 0x1000, 64, 0x10, 16, true);

    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0, 0,
                                           CFI_ARCH_HOST));
    free(sm.data);

    uint8_t coroStack[512] __attribute__((aligned(16)));
    memset(coroStack, 0, sizeof(coroStack));
    const size_t switchFrameBytes = 152;
    uintptr_t adjustedTop = StackSliceDelimccOneshot_AdjustedTopSp(
        (uintptr_t)coroStack, switchFrameBytes,
        (uintptr_t)(coroStack + sizeof(coroStack)));
    assert(adjustedTop == (uintptr_t)coroStack + switchFrameBytes);
    uint64_t expectedObj = 0xCAFEBABE00112233ULL;
    memcpy((void *)(adjustedTop + 16), &expectedObj, sizeof(expectedObj));

    void *sfs = scalanative_helix_oneshot_sfs_create();
    assert(sfs != NULL);
    TestMockHandle handle = {sfs, NULL, NULL, NULL};
    scalanative_helix_oneshot_register_chain_visitor(testMockChainVisitor);

    /* Park coroutine via thin hook (sets both DIRTY_YOUNG and DIRTY_OLD). */
    assert(scalanative_helix_oneshot_sfs_park(sfs, coroStack, switchFrameBytes,
                                              coroStack + sizeof(coroStack),
                                              (void *)0x1010ULL, NULL, 0U));

    /* Young GC #1: dirty -> must scan precisely and cache youngCleanHandle. */
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfWalkResult res;
    assert(HelixStackFrame_WalkOneshotSliceSTW(
        &st, (const StackFrameSlice *)sfs, 0U, 0U, testSlotFn, testFallbackFn,
        &wctx, &res));
    assert(res.framesWalked == 1);
    assert(wctx.directCount == 1);
    uint64_t gotVal = 0;
    memcpy(&gotVal, wctx.directSlots[0], sizeof(gotVal));
    assert(gotVal == expectedObj);
    assert(wctx.fbCount == 0);
    handle.youngCleanHandle = &handle;

    /* Young GC #2: clean -> O(1) skip (zero bytes scanned). */
    assert(
        !HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    assert(handle.youngCleanHandle == &handle);

    /* Old Init-Mark still sees DIRTY_OLD (independent from Young!). */
    assert(HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));
    handle.oldMarkScannedHandle = &handle;
    assert(!HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));
    assert(handle.oldMarkScannedHandle == &handle);

    /* Resume + re-park at same handle -> both phases dirty again. */
    scalanative_helix_oneshot_sfs_resume(sfs);
    assert(scalanative_helix_oneshot_sfs_park(sfs, coroStack, switchFrameBytes,
                                              coroStack + sizeof(coroStack),
                                              (void *)0x1010ULL, NULL, 0U));
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    assert(
        !HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    assert(HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));
    assert(!HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));

    scalanative_helix_oneshot_sfs_destroy(sfs);
    HelixStackFrame_RegisterOneshotChainVisitor(NULL);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage2_oneshot_dirty_clean_o1_skip\n");
}

static void test_stage2_cross_phase_dirty_isolation(void) {
    uint8_t coroStack[512] __attribute__((aligned(16)));
    memset(coroStack, 0, sizeof(coroStack));
    void *sfs = scalanative_helix_oneshot_sfs_create();
    assert(sfs != NULL);
    TestMockHandle handle = {sfs, NULL, &handle, &handle};
    scalanative_helix_oneshot_register_chain_visitor(testMockChainVisitor);

    /* Case A: Young runs first -> must NOT hide dirty state from Old. */
    assert(scalanative_helix_oneshot_sfs_park(sfs, coroStack, 152,
                                              coroStack + sizeof(coroStack),
                                              (void *)0x1010ULL, NULL, 0U));
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    assert(
        !HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    assert(HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));
    assert(!HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));

    /* Case B: Re-park at exact same handle; Old runs first -> must NOT hide
     * dirty state from Young. */
    scalanative_helix_oneshot_sfs_resume(sfs);
    assert(scalanative_helix_oneshot_sfs_park(sfs, coroStack, 152,
                                              coroStack + sizeof(coroStack),
                                              (void *)0x1010ULL, NULL, 0U));
    assert(HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));
    assert(!HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_OLD));
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));
    assert(
        !HelixStackFrame_ConsumeDirtyForHandle(&handle, HELIX_SF_DIRTY_YOUNG));

    scalanative_helix_oneshot_sfs_destroy(sfs);
    HelixStackFrame_RegisterOneshotChainVisitor(NULL);
    printf("[PASS] test_stage2_cross_phase_dirty_isolation\n");
}

static void test_stage2_multinode_chain_dirty(void) {
    uint8_t stackA[512] __attribute__((aligned(16)));
    uint8_t stackB[512] __attribute__((aligned(16)));
    memset(stackA, 0, sizeof(stackA));
    memset(stackB, 0, sizeof(stackB));

    void *sfsHead = scalanative_helix_oneshot_sfs_create();
    void *sfsTail = scalanative_helix_oneshot_sfs_create();
    assert(sfsHead != NULL && sfsTail != NULL);
    scalanative_helix_oneshot_register_chain_visitor(testMockChainVisitor);

    assert(scalanative_helix_oneshot_sfs_park(sfsHead, stackA, 152,
                                              stackA + sizeof(stackA),
                                              (void *)0x1010ULL, NULL, 0U));
    TestMockHandle headNode = {sfsHead, NULL, NULL, NULL};
    /* Clean head node alone for Young. */
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&headNode, HELIX_SF_DIRTY_YOUNG));
    assert(!HelixStackFrame_ConsumeDirtyForHandle(&headNode,
                                                  HELIX_SF_DIRTY_YOUNG));

    /* Attach dirty tail node: chain MUST report dirty for Young and then clean
     * after consumption, while leaving Old dirty on both nodes. */
    assert(scalanative_helix_oneshot_sfs_park(sfsTail, stackB, 152,
                                              stackB + sizeof(stackB),
                                              (void *)0x1010ULL, NULL, 0U));
    TestMockHandle tailNode = {sfsTail, NULL, NULL, NULL};
    headNode.next = &tailNode;
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&headNode, HELIX_SF_DIRTY_YOUNG));
    assert(!HelixStackFrame_ConsumeDirtyForHandle(&headNode,
                                                  HELIX_SF_DIRTY_YOUNG));
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&headNode, HELIX_SF_DIRTY_OLD));

    /* A node with sfs == NULL in the chain must fail closed as dirty. */
    TestMockHandle missingSliceNode = {NULL, NULL, NULL, NULL};
    tailNode.next = &missingSliceNode;
    assert(
        HelixStackFrame_ConsumeDirtyForHandle(&headNode, HELIX_SF_DIRTY_YOUNG));

    scalanative_helix_oneshot_sfs_destroy(sfsHead);
    scalanative_helix_oneshot_sfs_destroy(sfsTail);
    HelixStackFrame_RegisterOneshotChainVisitor(NULL);
    printf("[PASS] test_stage2_multinode_chain_dirty\n");
}

static void test_stage2_capture_resume_repark_lifecycle(void) {
    uint8_t coroStack[512] __attribute__((aligned(16)));
    memset(coroStack, 0, sizeof(coroStack));
    void *sfs = scalanative_helix_oneshot_sfs_create();
    assert(sfs != NULL);
    StackFrameSlice *slice = (StackFrameSlice *)sfs;

    /* Initial park succeeds and publishes IP 0x1010. */
    assert(scalanative_helix_oneshot_sfs_park(sfs, coroStack, 152,
                                              coroStack + sizeof(coroStack),
                                              (void *)0x1010ULL, NULL, 0U));
    assert(slice->ip == (uintptr_t)0x1010ULL);

    /* Attempting to re-park while still PUBLISHED must fail (no silent
     * SFS_ERR_BUSY drop) and leave published state intact. */
    assert(!scalanative_helix_oneshot_sfs_park(sfs, coroStack, 152,
                                               coroStack + sizeof(coroStack),
                                               (void *)0x2020ULL, NULL, 0U));
    assert(slice->ip == (uintptr_t)0x1010ULL);

    /* Resume (as scalanative_continuation_oneshot_resume now does before
     * addRoots) transitions cleanly to UNPUBLISHED so re-park succeeds and
     * updates IP and both dirty bits. */
    scalanative_helix_oneshot_sfs_resume(sfs);
    assert(scalanative_helix_oneshot_sfs_park(sfs, coroStack, 152,
                                              coroStack + sizeof(coroStack),
                                              (void *)0x2020ULL, NULL, 0U));
    assert(slice->ip == (uintptr_t)0x2020ULL);
    assert((slice->flags & HELIX_SFS_FLAG_DIRTY_YOUNG) != 0U);
    assert((slice->flags & HELIX_SFS_FLAG_DIRTY_OLD) != 0U);

    scalanative_helix_oneshot_sfs_destroy(sfs);
    printf("[PASS] test_stage2_capture_resume_repark_lifecycle\n");
}

static void test_stage2_oneshot_guard_page_skip(void) {
    /* Minimal valid stackmap containing an unrelated PC so WalkOneshotSliceSTW
     * falls back via GuardSkippingFallback for IP 0x9999. */
    Buf sm;
    buildOneshotStackMap(&sm, 0x1000, 16, 0x10, 0, false);

    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0, 0,
                                           CFI_ARCH_HOST));
    free(sm.data);

    long pageSz = sysconf(_SC_PAGESIZE);
    assert(pageSz > 0);
    size_t pg = (size_t)pageSz;
    uint8_t *region = (uint8_t *)mmap(NULL, 3U * pg, PROT_READ | PROT_WRITE,
                                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(region != MAP_FAILED);
    uint8_t *guardPage = region + pg;
    assert(mprotect(guardPage, pg, PROT_NONE) == 0);

    StackFrameSlice *sfs = StackSliceDelimccOneshot_Create();
    assert(sfs != NULL);
    assert(StackSliceDelimccOneshot_Park(
               sfs, (uintptr_t)region, (uintptr_t)(region + 3U * pg), 0x9999ULL,
               0U, NULL, (uintptr_t)guardPage, pg, NULL, NULL,
               NULL) == REFMAP_OK);

    TestFallbackRangeCtx fctx;
    memset(&fctx, 0, sizeof(fctx));
    fctx.guardStart = (uintptr_t)guardPage;
    fctx.guardEnd = (uintptr_t)(guardPage + pg);
    HelixSfWalkResult res;
    assert(HelixStackFrame_WalkOneshotSliceSTW(
        &st, sfs, (uintptr_t)guardPage, pg, testSlotFn,
        testGuardAwareFallbackFn, &fctx, &res));
    assert(res.fellBack);
    assert(fctx.calls == 2U);
    assert(fctx.totalBytes == (uint32_t)(2U * pg));

    assert(StackSliceDelimccOneshot_Resume(sfs, NULL, 0U, NULL) == REFMAP_OK);
    StackSliceDelimccOneshot_Destroy(sfs);
    munmap(region, 3U * pg);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage2_oneshot_guard_page_skip\n");
}

static void test_stage2_oneshot_unpublished_and_narrow_fail_closed(void) {
    int32_t slotOffs[1] = {8};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.flags = REFMAP_FLAG_NARROW_SLOTS;
    raw.directStackCount = 1;
    raw.directStackOffsetsBytes = slotOffs;

    uint8_t scratch[256];
    uint8_t pool[64];
    uint32_t poolBytes = 0;
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolBytes) == REFMAP_OK);

    HelixStackFrameState st;
    memset(&st, 0, sizeof(st));
    st.initialized = true;
    st.smReady = true;
    st.smIndex.pool = (uint8_t *)malloc(poolBytes);
    assert(st.smIndex.pool != NULL);
    memcpy(st.smIndex.pool, pool, poolBytes);
    st.smIndex.poolSize = poolBytes;
    st.smIndex.count = 1;
    st.smIndex.pcs = (uintptr_t *)malloc(sizeof(uintptr_t));
    st.smIndex.frames =
        (SafepointFrameInfo *)calloc(1, sizeof(SafepointFrameInfo));
    assert(st.smIndex.pcs != NULL && st.smIndex.frames != NULL);
    st.smIndex.pcs[0] = 0x4010ULL;
    st.smIndex.frames[0].mapOffset = 0U;
    st.smIndex.frames[0].frameSizeBytes = 32U;
    st.smIndex.frames[0].callerSpDeltaBytes = 40U;
    st.smIndex.frames[0].returnAddrOffset = 32;

    uint8_t stack[64] __attribute__((aligned(16)));
    memset(stack, 0, sizeof(stack));
    StackFrameSlice *sfs = StackSliceDelimccOneshot_Create();
    assert(sfs != NULL);

    /* Unpublished slice must fail closed. */
    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfWalkResult res;
    assert(!HelixStackFrame_WalkOneshotSliceSTW(&st, sfs, 0U, 0U, testSlotFn,
                                                testFallbackFn, &wctx, &res));

    /* Published narrow-slot slice must fail closed. */
    assert(StackSliceDelimccOneshot_Park(
               sfs, (uintptr_t)stack, (uintptr_t)(stack + sizeof(stack)),
               0x4010ULL, 0U, NULL, 0U, 0U, NULL, NULL, NULL) == REFMAP_OK);
    assert(!HelixStackFrame_WalkOneshotSliceSTW(&st, sfs, 0U, 0U, testSlotFn,
                                                testFallbackFn, &wctx, &res));
    assert(res.status == REFMAP_ERR_FORMAT);
    assert(res.fellBack);
    assert(wctx.directCount == 0);
    assert(wctx.derivedCount == 0);

    assert(StackSliceDelimccOneshot_Resume(sfs, NULL, 0U, NULL) == REFMAP_OK);
    StackSliceDelimccOneshot_Destroy(sfs);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage2_oneshot_unpublished_and_narrow_fail_closed\n");
}

static void test_stage2_oneshot_10k_parked_vts_stress(void) {
    enum { NUM_VTS = 10000, STACK_BYTES = 256, SWITCH_BYTES = 152 };
    Buf sm;
    buildOneshotStackMap(&sm, 0x1000, 64, 0x10, 16, true);

    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0, 0,
                                           CFI_ARCH_HOST));
    free(sm.data);

    uint8_t *stacks = (uint8_t *)calloc(NUM_VTS, STACK_BYTES);
    TestMockHandle *handles =
        (TestMockHandle *)calloc(NUM_VTS, sizeof(TestMockHandle));
    assert(stacks != NULL && handles != NULL);
    scalanative_helix_oneshot_register_chain_visitor(testMockChainVisitor);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (int i = 0; i < NUM_VTS; i++) {
        uint8_t *sp = stacks + (size_t)i * STACK_BYTES;
        uint64_t objTag = 0x10000000ULL + (uint64_t)i;
        memcpy(sp + SWITCH_BYTES + 16, &objTag, sizeof(objTag));
        void *sfs = scalanative_helix_oneshot_sfs_create();
        assert(sfs != NULL);
        handles[i].sfs = sfs;
        assert(scalanative_helix_oneshot_sfs_park(sfs, sp, SWITCH_BYTES,
                                                  sp + STACK_BYTES,
                                                  (void *)0x1010ULL, NULL, 0U));
    }

    /* Young Cycle #1: all 10,000 dirty -> walked precisely, pinned == 0. */
    int y1Walked = 0, y1Skipped = 0;
    size_t pinned = 0;
    for (int i = 0; i < NUM_VTS; i++) {
        bool dirty = HelixStackFrame_ConsumeDirtyForHandle(
            &handles[i], HELIX_SF_DIRTY_YOUNG);
        if (!dirty && handles[i].youngCleanHandle == &handles[i]) {
            y1Skipped++;
            continue;
        }
        TestWalkCtx wctx;
        memset(&wctx, 0, sizeof(wctx));
        HelixSfWalkResult res;
        assert(HelixStackFrame_WalkOneshotSliceSTW(
            &st, (const StackFrameSlice *)handles[i].sfs, 0U, 0U, testSlotFn,
            testFallbackFn, &wctx, &res));
        assert(wctx.directCount == 1);
        uint64_t gotVal = 0;
        memcpy(&gotVal, wctx.directSlots[0], sizeof(gotVal));
        assert(gotVal == (0x10000000ULL + (uint64_t)i));
        pinned += wctx.fbCount;
        handles[i].youngCleanHandle = &handles[i];
        /* Init-Old-Mark consumes Old dirty independently and stamps handle. */
        assert(HelixStackFrame_ConsumeDirtyForHandle(&handles[i],
                                                     HELIX_SF_DIRTY_OLD));
        handles[i].oldMarkScannedHandle = &handles[i];
        y1Walked++;
    }
    assert(y1Walked == NUM_VTS && y1Skipped == 0 && pinned == 0);

    /* Young Cycle #2: all 10,000 clean -> O(1) zero-byte skip. */
    int y2Walked = 0, y2Skipped = 0;
    for (int i = 0; i < NUM_VTS; i++) {
        bool dirty = HelixStackFrame_ConsumeDirtyForHandle(
            &handles[i], HELIX_SF_DIRTY_YOUNG);
        if (!dirty && handles[i].youngCleanHandle == &handles[i]) {
            y2Skipped++;
            continue;
        }
        y2Walked++;
    }
    assert(y2Walked == 0 && y2Skipped == NUM_VTS);

    /* Old Final-Mark Cycle: all 10,000 clean -> O(1) mark stamp. */
    int oldWalked = 0, oldSkipped = 0;
    for (int i = 0; i < NUM_VTS; i++) {
        bool dirty = HelixStackFrame_ConsumeDirtyForHandle(&handles[i],
                                                           HELIX_SF_DIRTY_OLD);
        if (!dirty && handles[i].oldMarkScannedHandle == &handles[i]) {
            oldSkipped++;
            continue;
        }
        oldWalked++;
    }
    assert(oldWalked == 0 && oldSkipped == NUM_VTS);

    /* Resume + re-park 10% (1,000 VTs) with updated objTag -> Young #3 walks
     * 1,000 (verifying exact recovered objTag), skips 9,000. */
    for (int i = 0; i < NUM_VTS; i += 10) {
        uint8_t *sp = stacks + (size_t)i * STACK_BYTES;
        uint64_t newTag = 0x20000000ULL + (uint64_t)i;
        memcpy(sp + SWITCH_BYTES + 16, &newTag, sizeof(newTag));
        scalanative_helix_oneshot_sfs_resume(handles[i].sfs);
        assert(scalanative_helix_oneshot_sfs_park(
            handles[i].sfs, sp, SWITCH_BYTES, sp + STACK_BYTES,
            (void *)0x1010ULL, NULL, 0U));
    }
    int y3Walked = 0, y3Skipped = 0;
    for (int i = 0; i < NUM_VTS; i++) {
        bool dirty = HelixStackFrame_ConsumeDirtyForHandle(
            &handles[i], HELIX_SF_DIRTY_YOUNG);
        if (!dirty && handles[i].youngCleanHandle == &handles[i]) {
            y3Skipped++;
            continue;
        }
        TestWalkCtx wctx;
        memset(&wctx, 0, sizeof(wctx));
        HelixSfWalkResult res;
        assert(HelixStackFrame_WalkOneshotSliceSTW(
            &st, (const StackFrameSlice *)handles[i].sfs, 0U, 0U, testSlotFn,
            testFallbackFn, &wctx, &res));
        assert(wctx.directCount == 1);
        uint64_t gotVal = 0;
        memcpy(&gotVal, wctx.directSlots[0], sizeof(gotVal));
        assert(gotVal == (0x20000000ULL + (uint64_t)i));
        pinned += wctx.fbCount;
        y3Walked++;
    }
    assert(y3Walked == (NUM_VTS / 10) &&
           y3Skipped == (NUM_VTS - NUM_VTS / 10) && pinned == 0);

    for (int i = 0; i < NUM_VTS; i++) {
        scalanative_helix_oneshot_sfs_destroy(handles[i].sfs);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsedMs = (double)(t1.tv_sec - t0.tv_sec) * 1e3 +
                       (double)(t1.tv_nsec - t0.tv_nsec) * 1e-6;

    free(handles);
    free(stacks);
    HelixStackFrame_RegisterOneshotChainVisitor(NULL);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage2_oneshot_10k_parked_vts_stress (n=%d, pinned=0, "
           "elapsed=%.2fms)\n",
           NUM_VTS, elapsedMs);
}

/* ============================================================================
 * Stage 3: Multi-shot continuation inline-payload & mutual exclusion tests
 * ============================================================================
 */

#if !defined(_WIN32) && (UINTPTR_MAX == UINT64_MAX) &&                         \
    (defined(__x86_64__) || defined(__aarch64__))

#if defined(__x86_64__)
#define TEST_MS_JMPBUF_SIZE 72U
#define TEST_MS_PC_OFF 0U
#define TEST_MS_CSR0_OFF 8U  /* rbx */
#define TEST_MS_CSR1_OFF 24U /* rbp */
#else
#define TEST_MS_JMPBUF_SIZE 192U
#define TEST_MS_PC_OFF 96U
#define TEST_MS_CSR0_OFF 8U  /* x19 */
#define TEST_MS_CSR1_OFF 16U /* x20 */
#endif

static void test_stage3_multishot_inline_reloc_and_csr_writeback(void) {
    /* Synthetic stackmap with a single managed frame at 0x401000 (frameSize=64,
     * one direct heap slot at SP+16). */
    Buf sm;
    memset(&sm, 0, sizeof(sm));
    bufU8(&sm, 3);
    bufU8(&sm, 0);
    bufU16(&sm, 0);
    bufU32(&sm, 1); /* numFunctions */
    bufU32(&sm, 0); /* numConstants */
    bufU32(&sm, 1); /* numRecords */
    bufU64(&sm, 0x400F00ULL);
    bufU64(&sm, 64ULL);
    bufU64(&sm, 1ULL);
    bufU64(&sm, 100ULL);
    bufU32(&sm, 0x100U); /* runtimeIP = 0x401000 */
    bufU16(&sm, 0);
    bufU16(&sm, 5); /* 3 CC + 1 base + 1 derived */
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, hostSpDwarfReg(), 16);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, hostSpDwarfReg(), 16);
    bufAlign8(&sm);
    bufU16(&sm, 0); /* numLiveOuts */
    bufAlign8(&sm);

    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0, 0,
                                           CFI_ARCH_HOST));
    free(sm.data);

    size_t payOff = scalanative_helix_multishot_sfs_payload_offset();
    assert(payOff >= sizeof(StackFrameSlice) && (payOff % 16U) == 0U);
    size_t bufSize = scalanative_helix_multishot_sfs_buffer_size(64U);
    assert(bufSize == payOff + 64U);

    uint8_t *blob1 = (uint8_t *)calloc(1, bufSize);
    uint8_t *blob2 = (uint8_t *)calloc(1, bufSize);
    assert(blob1 != NULL && blob2 != NULL);

    uintptr_t origRoot = 0xCAFE00001000ULL;
    uintptr_t relocatedRoot = 0xBEEF00002000ULL;
    memcpy(blob1 + payOff + 16U, &origRoot, sizeof(origRoot));

    uint8_t origJmpbuf[TEST_MS_JMPBUF_SIZE];
    memset(origJmpbuf, 0, sizeof(origJmpbuf));
    uintptr_t resumeIP = 0x401000ULL;
    uintptr_t csr0Heap = 0xCAFE00003000ULL;
    uintptr_t csr1Stack = 0x00007FFF00001111ULL;
    memcpy(origJmpbuf + TEST_MS_PC_OFF, &resumeIP, sizeof(resumeIP));
    memcpy(origJmpbuf + TEST_MS_CSR0_OFF, &csr0Heap, sizeof(csr0Heap));
    memcpy(origJmpbuf + TEST_MS_CSR1_OFF, &csr1Stack, sizeof(csr1Stack));

    assert(scalanative_helix_multishot_sfs_capture(
        blob1, blob1 + payOff, 64U, origJmpbuf, sizeof(origJmpbuf)));

    /* Simulate Helix moving the entire contiguous BlobArray to blob2 with
     * zero internal pointer fixup. */
    memcpy(blob2, blob1, bufSize);
    memset(blob1, 0xDD, bufSize);
    free(blob1);

    StackFrameSlice *moved = (StackFrameSlice *)blob2;
    assert((moved->flags & SFS_FLAG_INLINE_PAYLOAD) != 0U);
    assert(StackFrameSlice_PayloadBase(moved) == (uintptr_t)(blob2 + payOff));

    /* Walk relocated BlobArray via Stage 3 bridge. */
    TestWalkCtx wctx;
    memset(&wctx, 0, sizeof(wctx));
    HelixSfWalkResult res;
    assert(HelixStackFrame_WalkMultishotSliceSTW(&st, moved, true, testSlotFn,
                                                 testFallbackFn, &wctx, &res));
    assert(res.status == REFMAP_OK && res.framesWalked == 1U);
    assert(wctx.directCount == 1 && wctx.fbCount == 0);
    assert(wctx.directSlots[0] == (void **)(blob2 + payOff + 16U));

    /* Update stack slot and topRegSaveSlots[0] (simulating GC relocation). */
    memcpy(blob2 + payOff + 16U, &relocatedRoot, sizeof(relocatedRoot));
    uintptr_t movedCsr0 = 0xBEEF00004000ULL;
    moved->topRegSaveSlots[0] = movedCsr0;

    /* Second walk on moved BlobArray must stay intact and observe
     * relocatedRoot. */
    memset(&wctx, 0, sizeof(wctx));
    assert(HelixStackFrame_WalkMultishotSliceSTW(&st, moved, false, testSlotFn,
                                                 testFallbackFn, &wctx, &res));
    assert(res.status == REFMAP_OK && res.framesWalked == 1U);
    uintptr_t gotSlot = 0;
    memcpy(&gotSlot, wctx.directSlots[0], sizeof(gotSlot));
    assert(gotSlot == relocatedRoot);

    /* BeginResumeCopy must write back relocated CSR0 while preserving the
     * jmpbuf_fix()-rebased stack pointer in CSR1 (untouched by GC). */
    uint8_t returnBuf[TEST_MS_JMPBUF_SIZE];
    memcpy(returnBuf, origJmpbuf, sizeof(returnBuf));
    uintptr_t rebasedCsr1 = 0x00007FFF00009999ULL;
    memcpy(returnBuf + TEST_MS_CSR1_OFF, &rebasedCsr1, sizeof(rebasedCsr1));

    const void *livePayload = NULL;
    assert(scalanative_helix_multishot_sfs_begin_resume_copy(
        moved, &livePayload, origJmpbuf, returnBuf, sizeof(returnBuf)));
    assert(livePayload == (const void *)(blob2 + payOff));
    uintptr_t gotCsr0 = 0, gotCsr1 = 0;
    memcpy(&gotCsr0, returnBuf + TEST_MS_CSR0_OFF, sizeof(gotCsr0));
    memcpy(&gotCsr1, returnBuf + TEST_MS_CSR1_OFF, sizeof(gotCsr1));
    assert(gotCsr0 == movedCsr0);
    assert(gotCsr1 == rebasedCsr1);
    scalanative_helix_multishot_sfs_end_resume_copy(moved);
    assert((moved->flags & HELIX_MS_COPY_MASK) == 0U);

    free(blob2);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage3_multishot_inline_reloc_and_csr_writeback\n");
}

typedef struct MsRaceCtx {
    HelixStackFrameState *st;
    StackFrameSlice *slice;
    size_t payOff;
    _Atomic(int) ready;
    _Atomic(int) stop;
    _Atomic(uint64_t) readerOk;
    _Atomic(uint64_t) gcOk;
    _Atomic(uint64_t) gcBusy;
    _Atomic(uint64_t) tears;
} MsRaceCtx;

static void *msRaceReaderThread(void *arg) {
    MsRaceCtx *rc = (MsRaceCtx *)arg;
    atomic_fetch_add_explicit(&rc->ready, 1, memory_order_acq_rel);
    while (atomic_load_explicit(&rc->ready, memory_order_acquire) < 2) {
        sched_yield();
    }
    uint8_t dst[64];
    for (int i = 0; i < 4000; ++i) {
        const void *livePayload = NULL;
        if (scalanative_helix_multishot_sfs_begin_resume_copy(
                rc->slice, &livePayload, NULL, NULL, 0U)) {
            memcpy(dst, livePayload, sizeof(dst));
            uint64_t w0 = 0, w1 = 0;
            memcpy(&w0, dst + 16U, sizeof(w0));
            memcpy(&w1, dst + 24U, sizeof(w1));
            if (w0 != w1) {
                atomic_fetch_add_explicit(&rc->tears, 1, memory_order_relaxed);
            }
            scalanative_helix_multishot_sfs_end_resume_copy(rc->slice);
            atomic_fetch_add_explicit(&rc->readerOk, 1, memory_order_relaxed);
        }
    }
    atomic_store_explicit(&rc->stop, 1, memory_order_release);
    return NULL;
}

static void msRaceMutateSlot(void *slotPtr, int32_t location, bool isNarrow,
                             bool isReg, void *rawCtx) {
    (void)location;
    (void)isNarrow;
    (void)isReg;
    (void)rawCtx;
    if (slotPtr != NULL) {
        assert(!isReg);
        uintptr_t v = 0;
        memcpy(&v, slotPtr, sizeof(v));
        v += 1U;
        memcpy(slotPtr, &v, sizeof(v));
        uintptr_t *nextWord = (uintptr_t *)((uint8_t *)slotPtr + 8U);
        memcpy(nextWord, &v, sizeof(v));
    }
}

static void *msRaceGcThread(void *arg) {
    MsRaceCtx *rc = (MsRaceCtx *)arg;
    atomic_fetch_add_explicit(&rc->ready, 1, memory_order_acq_rel);
    while (atomic_load_explicit(&rc->ready, memory_order_acquire) < 2) {
        sched_yield();
    }
    do {
        uint32_t walked = 0U;
        int status = StackSliceDelimccMultishot_WalkConcurrent(
            rc->slice, rc->st->smIndex.pool, rc->st->smIndex.poolSize,
            StackMap_Lookup, (void *)&rc->st->smIndex, NULL, NULL,
            REFMAP_WALK_RELOCATE, msRaceMutateSlot, NULL, NULL, &walked);
        if (status == REFMAP_OK) {
            atomic_fetch_add_explicit(&rc->gcOk, 1, memory_order_relaxed);
        } else if (status == SFS_ERR_BUSY) {
            atomic_fetch_add_explicit(&rc->gcBusy, 1, memory_order_relaxed);
        } else {
            assert(0 && "unexpected status in WalkConcurrent");
        }
    } while (!atomic_load_explicit(&rc->stop, memory_order_acquire));
    return NULL;
}

static void test_stage3_multishot_concurrent_copy_guard(void) {
    Buf sm;
    memset(&sm, 0, sizeof(sm));
    bufU8(&sm, 3);
    bufU8(&sm, 0);
    bufU16(&sm, 0);
    bufU32(&sm, 1);
    bufU32(&sm, 0);
    bufU32(&sm, 1);
    bufU64(&sm, 0x500F00ULL);
    bufU64(&sm, 64ULL);
    bufU64(&sm, 1ULL);
    bufU64(&sm, 200ULL);
    bufU32(&sm, 0x100U); /* 0x501000 */
    bufU16(&sm, 0);
    bufU16(&sm, 5); /* 3 CC + 1 base + 1 derived */
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, hostSpDwarfReg(), 16);
    bufWriteLoc(&sm, SM_LOC_INDIRECT, hostSpDwarfReg(), 16);
    bufAlign8(&sm);
    bufU16(&sm, 0); /* numLiveOuts */
    bufAlign8(&sm);

    HelixStackFrameState st;
    assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0, 0,
                                           CFI_ARCH_HOST));
    free(sm.data);

    size_t payOff = scalanative_helix_multishot_sfs_payload_offset();
    size_t bufSize = scalanative_helix_multishot_sfs_buffer_size(64U);
    uint8_t *blob = (uint8_t *)calloc(1, bufSize);
    assert(blob != NULL);

    uint64_t initVal = 0x1000ULL;
    memcpy(blob + payOff + 16U, &initVal, sizeof(initVal));
    memcpy(blob + payOff + 24U, &initVal, sizeof(initVal));

    uint8_t jb[TEST_MS_JMPBUF_SIZE];
    memset(jb, 0, sizeof(jb));
    uintptr_t ip = 0x501000ULL;
    memcpy(jb + TEST_MS_PC_OFF, &ip, sizeof(ip));
    assert(scalanative_helix_multishot_sfs_capture(blob, blob + payOff, 64U, jb,
                                                   sizeof(jb)));

    StackFrameSlice *slice = (StackFrameSlice *)blob;

    /* Deterministic check: active resume-copy guard blocks RelocateSTW and
     * WalkConcurrent(REFMAP_WALK_RELOCATE) with SFS_ERR_BUSY. */
    const void *lp = NULL;
    assert(scalanative_helix_multishot_sfs_begin_resume_copy(slice, &lp, NULL,
                                                             NULL, 0U));
    assert((slice->flags & HELIX_MS_COPY_MASK) == HELIX_MS_COPY_ONE);
    uint32_t walked = 0U;
    assert(StackSliceDelimccMultishot_RelocateSTW(
               slice, st.smIndex.pool, st.smIndex.poolSize, StackMap_Lookup,
               (void *)&st.smIndex, NULL, NULL, msRaceMutateSlot, NULL, NULL,
               &walked) == SFS_ERR_BUSY);
    assert(StackSliceDelimccMultishot_WalkConcurrent(
               slice, st.smIndex.pool, st.smIndex.poolSize, StackMap_Lookup,
               (void *)&st.smIndex, NULL, NULL, REFMAP_WALK_RELOCATE,
               msRaceMutateSlot, NULL, NULL, &walked) == SFS_ERR_BUSY);
    scalanative_helix_multishot_sfs_end_resume_copy(slice);
    assert((slice->flags & HELIX_MS_COPY_MASK) == 0U);

    /* Concurrent pthread stress under ASan/UBSan. */
    MsRaceCtx rc;
    memset(&rc, 0, sizeof(rc));
    rc.st = &st;
    rc.slice = slice;
    rc.payOff = payOff;
    pthread_t tReader, tGc;
    assert(pthread_create(&tGc, NULL, msRaceGcThread, &rc) == 0);
    assert(pthread_create(&tReader, NULL, msRaceReaderThread, &rc) == 0);
    assert(pthread_join(tReader, NULL) == 0);
    assert(pthread_join(tGc, NULL) == 0);

    assert(atomic_load(&rc.tears) == 0U);
    assert(atomic_load(&rc.readerOk) == 4000U);
    assert(atomic_load(&rc.gcOk) > 0U || atomic_load(&rc.gcBusy) > 0U);

    free(blob);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage3_multishot_concurrent_copy_guard "
           "(readers=%llu gcOk=%llu gcBusy=%llu tears=0)\n",
           (unsigned long long)atomic_load(&rc.readerOk),
           (unsigned long long)atomic_load(&rc.gcOk),
           (unsigned long long)atomic_load(&rc.gcBusy));
}

static void test_stage3_multishot_fail_closed(void) {
    /* Encode a ReferenceMap entry with REFMAP_FLAG_NARROW_SLOTS (1 slot at
     * +16). */
    int32_t slotOffs[1] = {16};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.flags = REFMAP_FLAG_NARROW_SLOTS;
    raw.directStackCount = 1;
    raw.directStackOffsetsBytes = slotOffs;

    uint8_t scratch[256];
    uint8_t pool[64];
    uint32_t poolBytes = 0;
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolBytes) == REFMAP_OK);

    HelixStackFrameState st;
    memset(&st, 0, sizeof(st));
    st.initialized = true;
    st.smReady = true;
    st.smIndex.pool = (uint8_t *)malloc(poolBytes);
    assert(st.smIndex.pool != NULL);
    memcpy(st.smIndex.pool, pool, poolBytes);
    st.smIndex.poolSize = poolBytes;
    st.smIndex.count = 1;
    st.smIndex.pcs = (uintptr_t *)malloc(sizeof(uintptr_t));
    st.smIndex.frames =
        (SafepointFrameInfo *)calloc(1, sizeof(SafepointFrameInfo));
    assert(st.smIndex.pcs != NULL && st.smIndex.frames != NULL);
    st.smIndex.pcs[0] = 0x601000ULL;
    st.smIndex.frames[0].mapOffset = 0U;
    st.smIndex.frames[0].frameSizeBytes = 64U;
    st.smIndex.frames[0].callerSpDeltaBytes = 72U;
    st.smIndex.frames[0].returnAddrOffset = 64;

    size_t payOff = scalanative_helix_multishot_sfs_payload_offset();
    size_t bufSize = scalanative_helix_multishot_sfs_buffer_size(64U);
    uint8_t *blob = (uint8_t *)calloc(1, bufSize);
    assert(blob != NULL);

    /* Unpublished slice fails closed. */
    TestWalkCtx wctx;
    HelixSfWalkResult res;
    memset(&wctx, 0, sizeof(wctx));
    assert(!HelixStackFrame_WalkMultishotSliceSTW(&st, (StackFrameSlice *)blob,
                                                  false, testSlotFn,
                                                  testFallbackFn, &wctx, &res));

    /* Capture with narrow slot IP -> WalkMultishotSliceSTW fails closed with
     * REFMAP_ERR_FORMAT. */
    uint8_t jb[TEST_MS_JMPBUF_SIZE];
    memset(jb, 0, sizeof(jb));
    uintptr_t narrowIP = 0x601000ULL;
    memcpy(jb + TEST_MS_PC_OFF, &narrowIP, sizeof(narrowIP));
    assert(scalanative_helix_multishot_sfs_capture(blob, blob + payOff, 64U, jb,
                                                   sizeof(jb)));
    memset(&wctx, 0, sizeof(wctx));
    assert(!HelixStackFrame_WalkMultishotSliceSTW(&st, (StackFrameSlice *)blob,
                                                  false, testSlotFn,
                                                  testFallbackFn, &wctx, &res));
    assert(res.status == REFMAP_ERR_FORMAT && res.fellBack);
    assert(wctx.directCount == 0);

    /* Non-inline slice header (flag cleared) fails closed. */
    StackFrameSlice *slice = (StackFrameSlice *)blob;
    slice->flags &= ~SFS_FLAG_INLINE_PAYLOAD;
    memset(&wctx, 0, sizeof(wctx));
    assert(!HelixStackFrame_WalkMultishotSliceSTW(&st, slice, false, testSlotFn,
                                                  testFallbackFn, &wctx, &res));
    slice->flags |= SFS_FLAG_INLINE_PAYLOAD;

    /* Missing stackmap IP (SFS_LOOKUP_UNKNOWN) fails closed. */
    slice->ip = 0x77770000ULL;
    memset(&wctx, 0, sizeof(wctx));
    assert(!HelixStackFrame_WalkMultishotSliceSTW(&st, slice, false, testSlotFn,
                                                  testFallbackFn, &wctx, &res));
    assert(res.status == REFMAP_ERR_UNKNOWN_IP && res.fellBack);

    /* Missing / unready state fails closed. */
    HelixStackFrameState emptySt;
    memset(&emptySt, 0, sizeof(emptySt));
    memset(&wctx, 0, sizeof(wctx));
    assert(!HelixStackFrame_WalkMultishotSliceSTW(
        &emptySt, slice, false, testSlotFn, testFallbackFn, &wctx, &res));

    free(blob);
    HelixStackFrame_Destroy(&st);
    printf("[PASS] test_stage3_multishot_fail_closed\n");
}
#endif

static uint8_t g_stage4FakeSlice[256];
static const void *g_stage4ExpectedPayload = NULL;
static size_t g_stage4ExpectedLen = 0U;

static void *stage4TestBlobResolver(const void *blobPayload,
                                    size_t byteLength) {
    if (blobPayload == g_stage4ExpectedPayload &&
        byteLength == g_stage4ExpectedLen) {
        return g_stage4FakeSlice;
    }
    return NULL;
}

static void test_stage4_multishot_blob_resolver(void) {
    uint8_t dummyBlob[64];
    memset(dummyBlob, 0, sizeof(dummyBlob));
    memset(g_stage4FakeSlice, 0, sizeof(g_stage4FakeSlice));

    /* Unregistered resolver returns NULL cleanly. */
    HelixStackFrame_RegisterMultishotBlobResolver(NULL);
    assert(HelixStackFrame_ResolveMultishotSliceForBlob(
               dummyBlob, sizeof(dummyBlob)) == NULL);

    /* Registered resolver matches only valid payload/length pairs. */
    g_stage4ExpectedPayload = dummyBlob;
    g_stage4ExpectedLen = sizeof(dummyBlob);
    scalanative_helix_multishot_register_blob_resolver(stage4TestBlobResolver);
    assert(HelixStackFrame_ResolveMultishotSliceForBlob(NULL, 64U) == NULL);
    assert(HelixStackFrame_ResolveMultishotSliceForBlob(dummyBlob, 0U) == NULL);
    assert(HelixStackFrame_ResolveMultishotSliceForBlob(dummyBlob, 32U) ==
           NULL);
    assert(HelixStackFrame_ResolveMultishotSliceForBlob(
               dummyBlob, sizeof(dummyBlob)) == g_stage4FakeSlice);

    HelixStackFrame_RegisterMultishotBlobResolver(NULL);
    assert(HelixStackFrame_ResolveMultishotSliceForBlob(
               dummyBlob, sizeof(dummyBlob)) == NULL);
    g_stage4ExpectedPayload = NULL;
    g_stage4ExpectedLen = 0U;

    /* Validate inline slice header checks directly. */
    size_t payRel = scalanative_helix_multishot_sfs_payload_offset();
    assert(payRel != 0U);
    const uint32_t expectedSize = 128U;
    StackFrameSlice sfs;
    memset(&sfs, 0, sizeof(sfs));
    sfs.flags = SFS_STATE_PUBLISHED | SFS_FLAG_INLINE_PAYLOAD;
    sfs.payloadRef = (intptr_t)payRel;
    sfs.payloadSizeBytes = expectedSize;
    assert(scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                           expectedSize));
    assert(!scalanative_helix_multishot_sfs_validate_inline(NULL, payRel,
                                                            expectedSize));
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, 0U,
                                                            expectedSize));
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel, 0U));

    /* Wrong flags: unpublished, immutable, non-inline. */
    sfs.flags = SFS_STATE_UNPUBLISHED | SFS_FLAG_INLINE_PAYLOAD;
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                            expectedSize));
    sfs.flags =
        SFS_STATE_PUBLISHED | SFS_FLAG_INLINE_PAYLOAD | SFS_FLAG_IMMUTABLE;
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                            expectedSize));
    sfs.flags = SFS_STATE_PUBLISHED;
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                            expectedSize));

    /* Restore valid flags, test bogus payloadRef (positive and negative). */
    sfs.flags = SFS_STATE_PUBLISHED | SFS_FLAG_INLINE_PAYLOAD;
    sfs.payloadRef = (intptr_t)0xDEADBEEFU;
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                            expectedSize));
    sfs.payloadRef = (intptr_t)-16;
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                            expectedSize));

    /* Restore valid payloadRef, test mismatched payloadSizeBytes. */
    sfs.payloadRef = (intptr_t)payRel;
    sfs.payloadSizeBytes = expectedSize + 1U;
    assert(!scalanative_helix_multishot_sfs_validate_inline(&sfs, payRel,
                                                            expectedSize));

    printf("[PASS] test_stage4_multishot_blob_resolver\n");
}

/* ============================================================================
 * Stage 13: REFMAP_WALK_RELOCATE with fail-closed auto-pinning tests
 * ============================================================================
 */

typedef struct Stage13FwdCtx {
    uintptr_t oldBase;
    uintptr_t delta;
    uint32_t fwdCalls;
} Stage13FwdCtx;

static void *stage13ForwardFn(void *obj, void *rawCtx) {
    Stage13FwdCtx *fctx = (Stage13FwdCtx *)rawCtx;
    fctx->fwdCalls++;
    uintptr_t p = (uintptr_t)obj;
    if (p >= fctx->oldBase && p < fctx->oldBase + 0x10000ULL) {
        return (void *)(p + fctx->delta);
    }
    return obj;
}

typedef struct Stage13DerivedFixture {
    uint8_t pool[128];
    uint32_t poolSize;
    uintptr_t ip0;
    uint32_t frameSize;
} Stage13DerivedFixture;

static StackFrameLookupStatus stage13DerivedLookup(uintptr_t strippedIP,
                                                   SafepointFrameInfo *outInfo,
                                                   void *rawCtx) {
    Stage13DerivedFixture *fx = (Stage13DerivedFixture *)rawCtx;
    if (strippedIP == fx->ip0) {
        memset(outInfo, 0, sizeof(*outInfo));
        outInfo->mapOffset = 0u;
        outInfo->frameSizeBytes = fx->frameSize;
        outInfo->callerSpDeltaBytes = fx->frameSize;
        return SFS_LOOKUP_EXACT;
    }
    return SFS_LOOKUP_UNKNOWN;
}

static void initHelixMockIndex(HelixStackFrameState *st, uint8_t *pool,
                               uint32_t poolSize, uintptr_t *pcs,
                               SafepointFrameInfo *frames, uint32_t count) {
    memset(st, 0, sizeof(*st));
    st->smIndex.pool = pool;
    st->smIndex.poolSize = poolSize;
    st->smIndex.pcs = pcs;
    st->smIndex.frames = frames;
    st->smIndex.count = count;
    uint32_t mask = 1u;
    while (mask < count * 2u) {
        mask = (mask << 1u) | 1u;
    }
    st->smIndex.hashMask = mask;
    st->smIndex.hashSlots = (uint32_t *)malloc((mask + 1u) * sizeof(uint32_t));
    assert(st->smIndex.hashSlots != NULL);
    for (uint32_t i = 0; i <= mask; ++i) {
        st->smIndex.hashSlots[i] = UINT32_MAX;
    }
    for (uint32_t i = 0; i < count; ++i) {
        uint64_t h = (uint64_t)pcs[i];
        h ^= h >> 17U;
        h *= UINT64_C(0xbf58476d1ce4e5b9);
        h ^= h >> 31U;
        uint32_t slot = (uint32_t)(h ^ (h >> 16U)) & mask;
        while (st->smIndex.hashSlots[slot] != UINT32_MAX) {
            slot = (slot + 1u) & mask;
        }
        st->smIndex.hashSlots[slot] = i;
    }
    st->smReady = true;
    st->initialized = true;
}

static void test_stage13_relocate_exact_and_dirty_invariants(void) {
    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0, 16};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 2u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[512];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    uintptr_t pcs[2] = {0x90010ULL, 0x90020ULL};
    SafepointFrameInfo frames[2];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 32u;
    frames[0].callerSpDeltaBytes = 40u;
    frames[0].returnAddrOffset = 32;
    frames[1].mapOffset = 0u;
    frames[1].frameSizeBytes = 32u;
    frames[1].callerSpDeltaBytes = 32u;

    HelixStackFrameState st;
    initHelixMockIndex(&st, pool, poolLen, pcs, frames, 2u);

    _Alignas(16) uintptr_t payload[9];
    memset(payload, 0, sizeof(payload));
    const uintptr_t oldBase = 0x10000000ULL;
    const uintptr_t delta = 0x00800000ULL;
    payload[0] = oldBase + 0x100ULL;
    payload[1] = 0xCAFEBABEULL; /* non-ref scalar */
    payload[2] = oldBase + 0x200ULL;
    payload[4] = pcs[1]; /* return IP to frame 1 */
    payload[5] = oldBase + 0x300ULL;
    payload[6] = 0xDEAD1234ULL; /* non-ref scalar */
    payload[7] = oldBase + 0x400ULL;

    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD,
                         NULL);
    StackFrameSlice_Publish(&sfs, pcs[0], true, NULL, NULL);

    uint32_t flagsBefore = SFS_LOAD_ACQUIRE(&sfs.flags);
    Stage13FwdCtx fctx = {oldBase, delta, 0u};
    HelixSfWalkResult res;
    assert(HelixStackFrame_RelocateSliceSTW(&st, &sfs, stage13ForwardFn, &fctx,
                                            &res));
    assert(res.status == REFMAP_OK);
    assert(res.framesWalked == 2u);
    assert(res.slotsVisited == 4u);
    assert(!res.fellBack);
    assert(fctx.fwdCalls == 4u);
    assert(!StackFrameSlice_IsPinned(&sfs));

    assert(payload[0] == oldBase + 0x100ULL + delta);
    assert(payload[1] == 0xCAFEBABEULL);
    assert(payload[2] == oldBase + 0x200ULL + delta);
    assert(payload[5] == oldBase + 0x300ULL + delta);
    assert(payload[6] == 0xDEAD1234ULL);
    assert(payload[7] == oldBase + 0x400ULL + delta);

    /* Dirty bits & cold-skip state strictly preserved. */
    uint32_t flagsAfter = SFS_LOAD_ACQUIRE(&sfs.flags);
    assert((flagsAfter & (HELIX_SFS_FLAG_DIRTY_YOUNG |
                          HELIX_SFS_FLAG_DIRTY_OLD | SFS_FLAG_DIRTY)) ==
           (flagsBefore & (HELIX_SFS_FLAG_DIRTY_YOUNG |
                           HELIX_SFS_FLAG_DIRTY_OLD | SFS_FLAG_DIRTY)));

    free(st.smIndex.hashSlots);
    printf("[PASS] test_stage13_relocate_exact_and_dirty_invariants\n");
}

static void test_stage13_relocate_derived_base_plus_offset(void) {
    Stage13DerivedFixture fx;
    memset(&fx, 0, sizeof(fx));
    fx.ip0 = 0x91000ULL;
    fx.frameSize = 32u;

    int32_t directOffs[] = {0};
    ReferenceMapRawDerived der;
    memset(&der, 0, sizeof(der));
    der.derivedIsReg = false;
    der.slotOffsetBytes = 16;
    der.baseIsReg = false;
    der.baseOffsetBytes = 0;

    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    raw.derivedCount = 1u;
    raw.derived = &der;

    uint8_t scratch[512];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           fx.pool, sizeof(fx.pool),
                                           &fx.poolSize) == REFMAP_OK);

    uintptr_t pcs[1] = {fx.ip0};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = fx.frameSize;
    frames[0].callerSpDeltaBytes = fx.frameSize;

    HelixStackFrameState st;
    initHelixMockIndex(&st, fx.pool, fx.poolSize, pcs, frames, 1u);

    _Alignas(16) uintptr_t payload[4];
    memset(payload, 0, sizeof(payload));
    const uintptr_t oldBase = 0x20000000ULL;
    const uintptr_t innerOff = 0x28ULL;
    const uintptr_t delta = 0x00400000ULL;
    payload[0] = oldBase;
    payload[2] = oldBase + innerOff;

    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0u, NULL);
    StackFrameSlice_Publish(&sfs, fx.ip0, false, NULL, NULL);

    Stage13FwdCtx fctx = {oldBase, delta, 0u};
    HelixSfWalkResult res;
    assert(HelixStackFrame_RelocateSliceSTW(&st, &sfs, stage13ForwardFn, &fctx,
                                            &res));
    assert(res.status == REFMAP_OK);
    assert(res.framesWalked == 1u);
    assert(res.slotsVisited == 1u);
    assert(payload[0] == oldBase + delta);
    assert(payload[2] == oldBase + delta + innerOff);
    assert(!StackFrameSlice_IsPinned(&sfs));

    /* Clean slice stays clean after relocate walk (no spurious dirty bit). */
    assert((SFS_LOAD_ACQUIRE(&sfs.flags) & SFS_FLAG_DIRTY) == 0U);

    /* Direct validate gate rejecting derived pointers must fail closed. */
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &sfs, fx.pool, fx.poolSize, stage13DerivedLookup, &fx, false,
               NULL) == SFS_ERR_PINNED);

    free(st.smIndex.hashSlots);
    printf("[PASS] test_stage13_relocate_derived_base_plus_offset\n");
}

static void test_stage13_relocate_autopin_hazards_and_multiframe(void) {
    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[512];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    /* 1. Multi-frame chain: frame 0 exact, frame 1 unknown -> entire chain
     *    auto-pins, zero slots rewritten in frame 0 (no partial relocation). */
    uintptr_t pcs[1] = {0x92000ULL};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 16u;
    frames[0].callerSpDeltaBytes = 24u;
    frames[0].returnAddrOffset = 16;

    HelixStackFrameState st;
    initHelixMockIndex(&st, pool, poolLen, pcs, frames, 1u);

    _Alignas(16) uintptr_t payload[6];
    memset(payload, 0, sizeof(payload));
    const uintptr_t oldBase = 0x30000000ULL;
    const uintptr_t delta = 0x00100000ULL;
    payload[0] = oldBase + 0x40ULL;
    payload[2] = 0x99999ULL; /* unknown return IP */

    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0u, NULL);
    StackFrameSlice_Publish(&sfs, pcs[0], false, NULL, NULL);

    Stage13FwdCtx fctx = {oldBase, delta, 0u};
    HelixSfWalkResult res;
    assert(!HelixStackFrame_RelocateSliceSTW(&st, &sfs, stage13ForwardFn, &fctx,
                                             &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(res.fellBack);
    assert(res.slotsVisited == 0u);
    assert(fctx.fwdCalls == 0u);
    assert(payload[0] == oldBase + 0x40ULL); /* NOT rewritten */
    assert(StackFrameSlice_IsPinned(&sfs));

    /* 2. Narrow-only map -> auto-pins, 0 slots rewritten. */
    uint8_t narrowPool[64];
    uint32_t narrowLen = 0u;
    int32_t narrowOffs[] = {0};
    ReferenceMapRawDesc nraw;
    memset(&nraw, 0, sizeof(nraw));
    nraw.flags = REFMAP_FLAG_NARROW_SLOTS;
    nraw.directStackCount = 1u;
    nraw.directStackOffsetsBytes = narrowOffs;
    assert(ReferenceMap_NormalizeAndEncode(&nraw, scratch, sizeof(scratch),
                                           narrowPool, sizeof(narrowPool),
                                           &narrowLen) == REFMAP_OK);
    SafepointFrameInfo nframes[1];
    memset(nframes, 0, sizeof(nframes));
    nframes[0].mapOffset = 0u;
    nframes[0].frameSizeBytes = 16u;
    nframes[0].callerSpDeltaBytes = 16u;
    HelixStackFrameState nst;
    initHelixMockIndex(&nst, narrowPool, narrowLen, pcs, nframes, 1u);

    StackFrameSlice nsfs;
    StackFrameSlice_Init(&nsfs, (uintptr_t)payload, 16u, 0u, NULL);
    StackFrameSlice_Publish(&nsfs, pcs[0], false, NULL, NULL);
    assert(!HelixStackFrame_RelocateSliceSTW(&nst, &nsfs, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(fctx.fwdCalls == 0u);
    assert(payload[0] == oldBase + 0x40ULL);
    assert(StackFrameSlice_IsPinned(&nsfs));
    free(nst.smIndex.hashSlots);

    /* 3. Unparked (UNPUBLISHED) slice -> transient SFS_ERR_BUSY, NOT pinned. */
    StackFrameSlice usfs;
    StackFrameSlice_Init(&usfs, (uintptr_t)payload, 16u, 0u, NULL);
    assert(!HelixStackFrame_RelocateSliceSTW(&st, &usfs, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == SFS_ERR_BUSY);
    assert(fctx.fwdCalls == 0u);
    assert(!StackFrameSlice_IsPinned(&usfs));

    /* 4. Active/modifying slice -> SFS_ERR_BUSY, NOT pinned; succeeds once
     * idle. */
    _Alignas(16) uintptr_t idlePay[2] = {oldBase + 0x80ULL, 0u};
    StackFrameSlice msfs;
    StackFrameSlice_Init(&msfs, (uintptr_t)idlePay, (uint32_t)sizeof(idlePay),
                         0u, NULL);
    StackFrameSlice_BeginModify(&msfs);
    assert(!HelixStackFrame_RelocateSliceSTW(&st, &msfs, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == SFS_ERR_BUSY);
    assert(fctx.fwdCalls == 0u);
    assert(!StackFrameSlice_IsPinned(&msfs));
    StackFrameSlice_CommitModified(&msfs, pcs[0], false, NULL, NULL);
    assert(HelixStackFrame_RelocateSliceSTW(&st, &msfs, stage13ForwardFn, &fctx,
                                            &res));
    assert(res.status == REFMAP_OK);
    assert(idlePay[0] == oldBase + 0x80ULL + delta);
    fctx.fwdCalls = 0u;

    /* 4b. SFS_FLAG_IMMUTABLE -> SFS_ERR_PINNED, NOT mutated/pinned. */
    _Alignas(16) uintptr_t immPay[2] = {oldBase + 0xC0ULL, 0u};
    StackFrameSlice isfs;
    StackFrameSlice_Init(&isfs, (uintptr_t)immPay, (uint32_t)sizeof(immPay),
                         SFS_FLAG_IMMUTABLE, NULL);
    StackFrameSlice_Publish(&isfs, pcs[0], false, NULL, NULL);
    assert(!HelixStackFrame_RelocateSliceSTW(&st, &isfs, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(fctx.fwdCalls == 0u);
    assert(immPay[0] == oldBase + 0xC0ULL);
    assert(!StackFrameSlice_IsPinned(&isfs));

    /* 4c. HELIX_MS_COPY_MASK busy guard on inline slice -> SFS_ERR_BUSY, NOT
     * pinned. */
    _Alignas(16) uint8_t inlineBuf[sizeof(StackFrameSlice) + 16u];
    memset(inlineBuf, 0, sizeof(inlineBuf));
    StackFrameSlice *gsfs = (StackFrameSlice *)inlineBuf;
    gsfs->payloadRef = (intptr_t)sizeof(StackFrameSlice);
    gsfs->payloadSizeBytes = 16u;
    gsfs->ip = pcs[0];
    gsfs->flags = SFS_STATE_PUBLISHED | SFS_FLAG_INLINE_PAYLOAD |
                  (1U << HELIX_MS_COPY_SHIFT);
    assert(!HelixStackFrame_RelocateSliceSTW(&st, gsfs, stage13ForwardFn, &fctx,
                                             &res));
    assert(res.status == SFS_ERR_BUSY);
    assert(fctx.fwdCalls == 0u);
    assert(!StackFrameSlice_IsPinned(gsfs));

    /* 4d. Caller-arg error (NULL forwardFn) must NOT pin slice. */
    assert(!HelixStackFrame_RelocateSliceSTW(&st, &usfs, NULL, &fctx, &res));
    assert(res.status == REFMAP_ERR_ARG);
    assert(!StackFrameSlice_IsPinned(&usfs));

    /* 4e. Aliased & duplicate csrSaveOffsets rejected with REFMAP_ERR_DISJOINT.
     */
    SafepointFrameInfo badCsrFrames[2];
    memset(badCsrFrames, 0, sizeof(badCsrFrames));
    badCsrFrames[0].mapOffset = 0u;
    badCsrFrames[0].frameSizeBytes = 16u;
    badCsrFrames[0].callerSpDeltaBytes = 32u;
    badCsrFrames[0].returnAddrOffset = 16;
    badCsrFrames[0].csrPresentMask = 1U;
    badCsrFrames[0].csrSaveOffsets[0] = 16u; /* aliases returnAddrOffset */
    badCsrFrames[1].mapOffset = 0u;
    badCsrFrames[1].frameSizeBytes = 16u;
    badCsrFrames[1].callerSpDeltaBytes = 16u;
    uintptr_t badPcs[2] = {0x93010ULL, 0x93020ULL};
    HelixStackFrameState bst;
    initHelixMockIndex(&bst, pool, poolLen, badPcs, badCsrFrames, 2u);
    _Alignas(16)
        uintptr_t csrPay[6] = {oldBase + 0x20ULL, 0u, badPcs[1], 0u, 0u, 0u};
    StackFrameSlice bsfs;
    StackFrameSlice_Init(&bsfs, (uintptr_t)csrPay, (uint32_t)sizeof(csrPay), 0u,
                         NULL);
    StackFrameSlice_Publish(&bsfs, badPcs[0], false, NULL, NULL);
    assert(!HelixStackFrame_RelocateSliceSTW(&bst, &bsfs, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == REFMAP_ERR_DISJOINT);
    assert(fctx.fwdCalls == 0u);
    assert(StackFrameSlice_IsPinned(&bsfs));

    badCsrFrames[0].csrPresentMask = 3U;
    badCsrFrames[0].csrSaveOffsets[0] = 24u;
    badCsrFrames[0].csrSaveOffsets[1] = 24u; /* duplicate CSR offset */
    StackFrameSlice bsfs2;
    StackFrameSlice_Init(&bsfs2, (uintptr_t)csrPay, (uint32_t)sizeof(csrPay),
                         0u, NULL);
    StackFrameSlice_Publish(&bsfs2, badPcs[0], false, NULL, NULL);
    assert(!HelixStackFrame_RelocateSliceSTW(&bst, &bsfs2, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == REFMAP_ERR_DISJOINT);
    assert(fctx.fwdCalls == 0u);
    assert(StackFrameSlice_IsPinned(&bsfs2));
    free(bst.smIndex.hashSlots);

    /* 5. C-transition frame via .eh_frame pierce -> auto-pins, 0 slots. */
    Buf smBuf = {0}, ehBuf = {0};
    const uint64_t cPc = 0x5010ULL;
    buildCTransitionEhFrame(&ehBuf, 0x5000ULL, 0x80ULL);
    /* Minimal valid stackmap v3 with 0 records so cPc resolves as
     * SFS_LOOKUP_C_TRANSITION via CFI hook. */
    bufU8(&smBuf, 3);
    bufU8(&smBuf, 0);
    bufU16(&smBuf, 0);
    bufU32(&smBuf, 0);
    bufU32(&smBuf, 0);
    bufU32(&smBuf, 0);
    HelixStackFrameState cst;
    assert(HelixStackFrame_InitFromBuffers(&cst, smBuf.data, smBuf.len,
                                           ehBuf.data, ehBuf.len, 0x5000ULL, 0u,
                                           CFI_ARCH_HOST));
    _Alignas(16) uint8_t cStack[128];
    memset(cStack, 0, sizeof(cStack));
    StackFrameSlice csfs;
    StackFrameSlice_Init(&csfs, (uintptr_t)cStack, (uint32_t)sizeof(cStack), 0u,
                         NULL);
    StackFrameSlice_Publish(&csfs, (uintptr_t)cPc, false, NULL, NULL);
    assert(!HelixStackFrame_RelocateSliceSTW(&cst, &csfs, stage13ForwardFn,
                                             &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(fctx.fwdCalls == 0u);
    assert(StackFrameSlice_IsPinned(&csfs));

    HelixStackFrame_Destroy(&cst);
    free(smBuf.data);
    free(ehBuf.data);
    free(st.smIndex.hashSlots);
    printf("[PASS] test_stage13_relocate_autopin_hazards_and_multiframe\n");
}

/* ============================================================================
 * Step 2 tests: P1-1 C-shim frame stripping & P1-2 pre-CSet validation /
 * waitingStacks visitor registration.
 * ============================================================================
 */

typedef struct Step2StripFrame {
    uintptr_t pc;
    StackFrameLookupStatus kind;
    uint32_t frameSizeBytes;
    uint32_t callerSpDeltaBytes;
    int32_t returnAddrOffset;
    uint32_t csrPresentMask;
    uint32_t csrSaveOffsets[REFMAP_MAX_CSR_REGS];
    uint32_t mapOffset;
} Step2StripFrame;

typedef struct Step2StripCtx {
    const Step2StripFrame *frames;
    size_t count;
    const uint8_t *pool;
    uint32_t poolLen;
} Step2StripCtx;

static StackFrameLookupStatus step2StripLookup(uintptr_t strippedIP,
                                               SafepointFrameInfo *outInfo,
                                               void *lookupCtx) {
    const Step2StripCtx *c = (const Step2StripCtx *)lookupCtx;
    for (size_t i = 0; i < c->count; ++i) {
        if (c->frames[i].pc == strippedIP) {
            if (outInfo != NULL) {
                memset(outInfo, 0, sizeof(*outInfo));
                outInfo->mapOffset = c->frames[i].mapOffset;
                outInfo->frameSizeBytes = c->frames[i].frameSizeBytes;
                outInfo->callerSpDeltaBytes = c->frames[i].callerSpDeltaBytes;
                outInfo->returnAddrOffset = c->frames[i].returnAddrOffset;
                outInfo->csrPresentMask = c->frames[i].csrPresentMask;
                for (uint32_t r = 0; r < REFMAP_MAX_CSR_REGS; ++r) {
                    outInfo->csrSaveOffsets[r] = c->frames[i].csrSaveOffsets[r];
                }
            }
            return c->frames[i].kind;
        }
    }
    return SFS_LOOKUP_UNKNOWN;
}

static void test_step2_oneshot_strip_c_shim_frames(void) {
    const uintptr_t cInnerPc = 0xA1010ULL;
    const uintptr_t cOuterPc = 0xA1020ULL;
    const uintptr_t managedPc = 0xA1030ULL;
    const uintptr_t oldBase = 0x40000000ULL;
    const uintptr_t delta = 0x00200000ULL;

    /* Encode one direct stack slot at offset 0 for the managed frame. */
    uint8_t pool[64];
    uint32_t poolLen = 0u;
    uint8_t scratch[128];
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    raw.directRegMask = 0x3U;
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    /* Stack layout (low addr -> high addr):
     * [0x00..0x1F] inner C frame (32B): csr[0] at +0x08, returnIP=cOuterPc at
     * +0x18 [0x20..0x3F] outer C frame (32B): csr[0] at +0x00 (overrides
     * inner), csr[1] at +0x08, returnIP=managedPc at +0x18 [0x40..0x5F] managed
     * frame (32B): direct ptr slot at +0x00, returnIP=0 at +0x18
     */
    _Alignas(16) uint8_t stack[96];
    memset(stack, 0, sizeof(stack));
    uintptr_t *w = (uintptr_t *)stack;
    w[1] = oldBase + 0x1110ULL; /* inner csr[0] (should be overridden) */
    w[3] = cOuterPc;            /* inner RA */
    w[4] = oldBase + 0x2220ULL; /* outer csr[0] (winning value) */
    w[5] = oldBase + 0x3330ULL; /* outer csr[1] */
    w[7] = managedPc;           /* outer RA */
    w[8] = oldBase + 0x4440ULL; /* managed direct slot */
    w[11] = 0u;                 /* managed RA = end */

    Step2StripFrame lframes[3];
    memset(lframes, 0, sizeof(lframes));
    lframes[0].pc = cInnerPc;
    lframes[0].kind = SFS_LOOKUP_C_TRANSITION;
    lframes[0].frameSizeBytes = 32u;
    lframes[0].callerSpDeltaBytes = 32u;
    lframes[0].returnAddrOffset = 24;
    lframes[0].csrPresentMask = 0x1U;
    lframes[0].csrSaveOffsets[0] = 8u;

    lframes[1].pc = cOuterPc;
    lframes[1].kind = SFS_LOOKUP_C_TRANSITION;
    lframes[1].frameSizeBytes = 32u;
    lframes[1].callerSpDeltaBytes = 32u;
    lframes[1].returnAddrOffset = 24;
    lframes[1].csrPresentMask = 0x3U;
    lframes[1].csrSaveOffsets[0] = 0u;
    lframes[1].csrSaveOffsets[1] = 8u;

    lframes[2].pc = managedPc;
    lframes[2].kind = SFS_LOOKUP_EXACT;
    lframes[2].frameSizeBytes = 32u;
    lframes[2].callerSpDeltaBytes = 32u;
    lframes[2].returnAddrOffset = 24;
    lframes[2].mapOffset = 0u;

    Step2StripCtx lctx = {lframes, 3u, pool, poolLen};

    uintptr_t outSp = 0u, outIp = 0u;
    uint16_t outMask = 0u;
    uintptr_t outRegs[REFMAP_MAX_CSR_REGS];
    uintptr_t outAddrs[REFMAP_MAX_CSR_REGS];
    memset(outRegs, 0, sizeof(outRegs));
    memset(outAddrs, 0, sizeof(outAddrs));

    assert(StackSliceDelimccOneshot_StripCShimFrames(
        (uintptr_t)stack, (uintptr_t)(stack + sizeof(stack)), cInnerPc, 0u,
        NULL, step2StripLookup, &lctx, SFS_C_SHIM_MAX_FRAMES, &outSp, &outIp,
        &outMask, outRegs, outAddrs));
    assert(outSp == (uintptr_t)(stack + 64u));
    assert(outIp == managedPc);
    assert(outMask == 0x3U);
    assert(outRegs[0] == oldBase + 0x2220ULL); /* outer overrides inner */
    assert(outRegs[1] == oldBase + 0x3330ULL);
    assert(outAddrs[0] == (uintptr_t)&w[4]);
    assert(outAddrs[1] == (uintptr_t)&w[5]);

    /* Fail-closed checks:
     * (a) already SFS_LOOKUP_EXACT returns false */
    uintptr_t dummySp = 0xDEADu;
    assert(!StackSliceDelimccOneshot_StripCShimFrames(
        (uintptr_t)(stack + 64u), (uintptr_t)(stack + sizeof(stack)), managedPc,
        0u, NULL, step2StripLookup, &lctx, SFS_C_SHIM_MAX_FRAMES, &dummySp,
        &outIp, &outMask, outRegs, outAddrs));
    assert(dummySp == 0xDEADu);

    /* (b) maxCFrames exceeded (only 1 allowed, 2 C frames exist) */
    assert(!StackSliceDelimccOneshot_StripCShimFrames(
        (uintptr_t)stack, (uintptr_t)(stack + sizeof(stack)), cInnerPc, 0u,
        NULL, step2StripLookup, &lctx, 1u, &dummySp, &outIp, &outMask, outRegs,
        outAddrs));
    assert(dummySp == 0xDEADu);

    /* (c) unknown IP returns false */
    assert(!StackSliceDelimccOneshot_StripCShimFrames(
        (uintptr_t)stack, (uintptr_t)(stack + sizeof(stack)), 0xBAD0CULL, 0u,
        NULL, step2StripLookup, &lctx, SFS_C_SHIM_MAX_FRAMES, &dummySp, &outIp,
        &outMask, outRegs, outAddrs));

    /* Publish the stripped slice and verify RelocateSliceSTW succeeds WITHOUT
     * auto-pinning, rewriting both managed direct slot and saved CSRs. */
    SafepointFrameInfo sfi[1];
    memset(sfi, 0, sizeof(sfi));
    sfi[0].mapOffset = 0u;
    sfi[0].frameSizeBytes = 32u;
    sfi[0].callerSpDeltaBytes = 32u;
    sfi[0].returnAddrOffset = 24;
    uintptr_t pcs[1] = {managedPc};
    HelixStackFrameState st;
    initHelixMockIndex(&st, pool, poolLen, pcs, sfi, 1u);

    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, outSp, 32u, 0u, NULL);
    sfs.topCsrValidMask = outMask;
    if (outMask != 0u) {
        memcpy(sfs.topRegSaveSlots, outRegs, sizeof(outRegs));
    }
    StackFrameSlice_Publish(&sfs, outIp, false, NULL, NULL);

    Stage13FwdCtx fctx = {oldBase, delta, 0u};
    HelixSfWalkResult wres;
    assert(HelixStackFrame_RelocateSliceSTW(&st, &sfs, stage13ForwardFn, &fctx,
                                            &wres));
    assert(wres.status == REFMAP_OK);
    assert(!wres.fellBack);
    assert(!StackFrameSlice_IsPinned(&sfs));
    assert(w[8] == oldBase + 0x4440ULL + delta);
    assert(sfs.topRegSaveSlots[0] == oldBase + 0x2220ULL + delta);
    assert(sfs.topRegSaveSlots[1] == oldBase + 0x3330ULL + delta);

    /* Full scalanative_helix_oneshot_sfs_park_ex -> RelocateSliceSTW ->
     * scalanative_helix_oneshot_sfs_resume_ex round-trip check (using
     * unstripped managed frame + explicit saved CSR addrs to verify writeback
     * for relocated CSRs and skip for unchanged CSRs). */
    _Alignas(16) uint8_t rtStack[128];
    memset(rtStack, 0, sizeof(rtStack));
    uintptr_t *rw = (uintptr_t *)rtStack;
    rw[4] = oldBase + 0x6000ULL; /* simulated saved CSR 0 */
    rw[5] = oldBase + 0x7000ULL; /* simulated saved CSR 1 */
    rw[8] = oldBase + 0x8000ULL; /* managed frame direct slot */
    StackFrameSlice rtSfs;
    memset(&rtSfs, 0, sizeof(rtSfs));
    uint16_t rtMask = 0U;
    uintptr_t rtAddrs[REFMAP_MAX_CSR_REGS];
    uintptr_t rtOrig[REFMAP_MAX_CSR_REGS];
    memset(rtAddrs, 0, sizeof(rtAddrs));
    memset(rtOrig, 0, sizeof(rtOrig));
    HelixStackFrame_SetActiveState(&st);
    assert(scalanative_helix_oneshot_sfs_park_ex(
        &rtSfs, rtStack + 48u, 16u, rtStack + sizeof(rtStack),
        (void *)managedPc, NULL, 0u, &rtMask, rtAddrs, rtOrig));
    HelixStackFrame_SetActiveState(NULL);
    /* Seed top CSRs directly to exercise resume_ex writeback & unchanged-skip.
     */
    rtMask = 0x7U;
    rtAddrs[0] = (uintptr_t)&rw[4];
    rtAddrs[1] = (uintptr_t)&rw[5];
    rtAddrs[2] = (uintptr_t)&rw[6];
    rtOrig[0] = oldBase + 0x6000ULL;
    rtOrig[1] = oldBase + 0x7000ULL;
    rtOrig[2] = 0x12345678ULL;
    rw[6] = 0x99999999ULL; /* sentinel: must stay untouched because orig ==
                              relocated */
    rtSfs.topCsrValidMask = 0x7U;
    rtSfs.topRegSaveSlots[0] = oldBase + 0x6000ULL;
    rtSfs.topRegSaveSlots[1] = oldBase + 0x7000ULL;
    rtSfs.topRegSaveSlots[2] = 0x12345678ULL;
    assert(HelixStackFrame_RelocateSliceSTW(&st, &rtSfs, stage13ForwardFn,
                                            &fctx, &wres));
    assert(wres.status == REFMAP_OK);
    scalanative_helix_oneshot_sfs_resume_ex(&rtSfs, rtMask, rtAddrs, rtOrig);
    assert(rw[4] == oldBase + 0x6000ULL + delta);
    assert(rw[5] == oldBase + 0x7000ULL + delta);
    assert(rw[6] == 0x99999999ULL); /* unchanged CSR skipped */

    free(st.smIndex.hashSlots);
    printf("[PASS] test_step2_oneshot_strip_c_shim_frames\n");
}

static void test_step2_multishot_strip_c_shim_and_resume_rewind(void) {
    const uintptr_t cPc = 0xB1010ULL;
    const uintptr_t managedPc = 0xB1020ULL;
    const uintptr_t oldBase = 0x50000000ULL;

    Step2StripFrame lframes[2];
    memset(lframes, 0, sizeof(lframes));
    lframes[0].pc = cPc;
    lframes[0].kind = SFS_LOOKUP_C_TRANSITION;
    lframes[0].frameSizeBytes = 32u;
    lframes[0].callerSpDeltaBytes = 32u;
    lframes[0].returnAddrOffset = 24;
    lframes[0].csrPresentMask = 0x1U;
    lframes[0].csrSaveOffsets[0] = 8u;

    lframes[1].pc = managedPc;
    lframes[1].kind = SFS_LOOKUP_EXACT;
    lframes[1].frameSizeBytes = 32u;
    lframes[1].callerSpDeltaBytes = 32u;
    lframes[1].returnAddrOffset = 24;

    Step2StripCtx lctx = {lframes, 2u, NULL, 0u};

    const uint32_t totalPayloadSize = 64u;
    const size_t bufSize =
        StackSliceDelimccMultishot_CalcBufferSize(totalPayloadSize, 0u);
    uint8_t *buf = (uint8_t *)calloc(1u, bufSize);
    assert(buf != NULL);

    StackFrameSlice *sfs = (StackFrameSlice *)buf;
    uint8_t *fullPayload = buf + sizeof(StackFrameSlice);
    uintptr_t *pw = (uintptr_t *)fullPayload;
    pw[1] = oldBase + 0x1230ULL; /* C frame csr[0] */
    pw[3] = managedPc;           /* C frame RA */
    pw[4] = oldBase + 0x5670ULL; /* managed frame direct slot */

    uintptr_t strippedBase = 0u, strippedIp = 0u;
    uint32_t strippedSize = 0u;
    uint16_t strippedMask = 0u;
    uintptr_t strippedRegs[REFMAP_MAX_CSR_REGS];
    uint16_t strippedAddrMask = 0u;
    uint32_t strippedRelOffsets[REFMAP_MAX_CSR_REGS];
    memset(strippedRegs, 0, sizeof(strippedRegs));
    memset(strippedRelOffsets, 0, sizeof(strippedRelOffsets));

    /* Fail-closed negative bounds checks. */
    assert(!StackSliceDelimccMultishot_StripCShimFrames(
        (uintptr_t)fullPayload, 0u, cPc, 0u, NULL, step2StripLookup, &lctx,
        SFS_C_SHIM_MAX_FRAMES, &strippedBase, &strippedSize, &strippedIp,
        &strippedMask, strippedRegs, &strippedAddrMask, strippedRelOffsets));
    assert(!StackSliceDelimccMultishot_StripCShimFrames(
        UINTPTR_MAX - 15u, 32u, cPc, 0u, NULL, step2StripLookup, &lctx,
        SFS_C_SHIM_MAX_FRAMES, &strippedBase, &strippedSize, &strippedIp,
        &strippedMask, strippedRegs, &strippedAddrMask, strippedRelOffsets));
    /* strippedSp >= payloadEnd rejected */
    lframes[0].callerSpDeltaBytes = totalPayloadSize;
    assert(!StackSliceDelimccMultishot_StripCShimFrames(
        (uintptr_t)fullPayload, totalPayloadSize, cPc, 0u, NULL,
        step2StripLookup, &lctx, SFS_C_SHIM_MAX_FRAMES, &strippedBase,
        &strippedSize, &strippedIp, &strippedMask, strippedRegs,
        &strippedAddrMask, strippedRelOffsets));
    lframes[0].callerSpDeltaBytes = 32u;

    assert(StackSliceDelimccMultishot_StripCShimFrames(
        (uintptr_t)fullPayload, totalPayloadSize, cPc, 0u, NULL,
        step2StripLookup, &lctx, SFS_C_SHIM_MAX_FRAMES, &strippedBase,
        &strippedSize, &strippedIp, &strippedMask, strippedRegs,
        &strippedAddrMask, strippedRelOffsets));
    assert(strippedBase == (uintptr_t)(fullPayload + 32u));
    assert(strippedSize == 32u);
    assert(strippedIp == managedPc);
    assert(strippedMask == 0x1U);
    assert(strippedRegs[0] == oldBase + 0x1230ULL);
    assert((strippedAddrMask & 0x1U) != 0U);
    assert(strippedRelOffsets[0] == 8u);

    sfs->strippedCsrAddrMask = strippedAddrMask;
    memcpy(sfs->strippedCsrRelOffsets, strippedRelOffsets,
           sizeof(sfs->strippedCsrRelOffsets));
    assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
               sfs, strippedBase, strippedSize, strippedIp, strippedMask,
               strippedRegs, NULL, NULL, NULL) == REFMAP_OK);

    assert(scalanative_helix_multishot_sfs_validate_inline(
        sfs, totalPayloadSize, sizeof(StackFrameSlice)));
    /* Invalid validate_inline inputs must fail closed. */
    assert(!scalanative_helix_multishot_sfs_validate_inline(
        NULL, totalPayloadSize, sizeof(StackFrameSlice)));
    assert(!scalanative_helix_multishot_sfs_validate_inline(
        sfs, 16u, sizeof(StackFrameSlice)));
    assert(!scalanative_helix_multishot_sfs_validate_inline(
        sfs, totalPayloadSize, sizeof(StackFrameSlice) + 16u));

    /* Relocate via HelixStackFrame_RelocateSliceSTW under STW so the stripped
     * C-shim CSR save slot pw[1] is patched before concurrent resume readers,
     * keeping begin_resume_copy strictly read-only on livePayload. */
    uint8_t msPool[64];
    uint32_t msPoolLen = 0u;
    uint8_t msScratch[128];
    int32_t msDirectOffs[] = {0};
    ReferenceMapRawDesc msRaw;
    memset(&msRaw, 0, sizeof(msRaw));
    msRaw.directRegMask = 0x1U;
    msRaw.directStackCount = 1u;
    msRaw.directStackOffsetsBytes = msDirectOffs;
    assert(ReferenceMap_NormalizeAndEncode(&msRaw, msScratch, sizeof(msScratch),
                                           msPool, sizeof(msPool),
                                           &msPoolLen) == REFMAP_OK);
    SafepointFrameInfo msSfi[1];
    memset(msSfi, 0, sizeof(msSfi));
    msSfi[0].mapOffset = 0u;
    msSfi[0].frameSizeBytes = 32u;
    msSfi[0].callerSpDeltaBytes = 32u;
    msSfi[0].returnAddrOffset = 24;
    uintptr_t msPcs[1] = {managedPc};
    HelixStackFrameState msSt;
    initHelixMockIndex(&msSt, msPool, msPoolLen, msPcs, msSfi, 1u);

    const uintptr_t delta = 0x10000000ULL;
    Stage13FwdCtx msFctx = {oldBase, delta, 0u};
    HelixSfWalkResult msWres;
    assert(HelixStackFrame_RelocateSliceSTW(&msSt, sfs, stage13ForwardFn,
                                            &msFctx, &msWres));
    assert(msWres.status == REFMAP_OK);
    assert(pw[1] == oldBase + 0x1230ULL + delta);
    assert(pw[4] == oldBase + 0x5670ULL + delta);
    free(msSt.smIndex.hashSlots);

    const void *resumePayload = NULL;
    assert(scalanative_helix_multishot_sfs_begin_resume_copy(
        sfs, &resumePayload, NULL, NULL, 0u));
    /* Must rewind back to fullPayload so memcpy(target, src,
     * continuation->size) never reads past the BlobArray, with pw[1] already
     * relocated in STW. */
    assert(resumePayload == (const void *)fullPayload);
    assert(pw[1] == oldBase + 0x1230ULL + delta);

    scalanative_helix_multishot_sfs_end_resume_copy(sfs);
    free(buf);
    printf("[PASS] test_step2_multishot_strip_c_shim_and_resume_rewind\n");
}

static void test_step2_pre_cset_validate_relocatable(void) {
    const uintptr_t exactPc = 0xC1010ULL;
    const uintptr_t cPc = 0xC1020ULL;
    const uintptr_t unkPc = 0xC1030ULL;

    uint8_t pool[64];
    uint32_t poolLen = 0u;
    uint8_t scratch[128];
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch), pool,
                                           sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    Step2StripFrame lframes[2];
    memset(lframes, 0, sizeof(lframes));
    lframes[0].pc = exactPc;
    lframes[0].kind = SFS_LOOKUP_EXACT;
    lframes[0].frameSizeBytes = 16u;
    lframes[0].callerSpDeltaBytes = 16u;
    lframes[0].returnAddrOffset = 8;
    lframes[0].mapOffset = 0u;

    lframes[1].pc = cPc;
    lframes[1].kind = SFS_LOOKUP_C_TRANSITION;
    lframes[1].frameSizeBytes = 16u;
    lframes[1].callerSpDeltaBytes = 16u;
    lframes[1].returnAddrOffset = 8;

    Step2StripCtx lctx = {lframes, 2u, pool, poolLen};
    _Alignas(16) uintptr_t payload[2] = {0u, 0u};

    uint32_t framesValidated = 99u;

    /* 1. Pure exact published slice -> relocatable. */
    StackFrameSlice exactSfs;
    StackFrameSlice_Init(&exactSfs, (uintptr_t)payload,
                         (uint32_t)sizeof(payload), 0u, NULL);
    StackFrameSlice_Publish(&exactSfs, exactPc, false, NULL, NULL);
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &exactSfs, pool, poolLen, step2StripLookup, &lctx, true,
               &framesValidated) == REFMAP_OK);
    assert(framesValidated == 1u);

    /* 2. C-transition slice -> SFS_ERR_PINNED. */
    StackFrameSlice cSfs;
    StackFrameSlice_Init(&cSfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0u, NULL);
    StackFrameSlice_Publish(&cSfs, cPc, false, NULL, NULL);
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &cSfs, pool, poolLen, step2StripLookup, &lctx, true,
               &framesValidated) == SFS_ERR_PINNED);

    /* 3. Unknown IP -> SFS_ERR_PINNED. */
    StackFrameSlice uSfs;
    StackFrameSlice_Init(&uSfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0u, NULL);
    StackFrameSlice_Publish(&uSfs, unkPc, false, NULL, NULL);
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &uSfs, pool, poolLen, step2StripLookup, &lctx, true,
               &framesValidated) == SFS_ERR_PINNED);

    /* 3b. 2-frame failing chain: exact frame 0 -> C-transition frame 1. */
    _Alignas(16) uintptr_t payload2[4] = {0u, cPc, 0u, 0u};
    StackFrameSlice chainSfs;
    StackFrameSlice_Init(&chainSfs, (uintptr_t)payload2,
                         (uint32_t)sizeof(payload2), 0u, NULL);
    StackFrameSlice_Publish(&chainSfs, exactPc, false, NULL, NULL);
    framesValidated = 99u;
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &chainSfs, pool, poolLen, step2StripLookup, &lctx, true,
               &framesValidated) == SFS_ERR_PINNED);
    assert(framesValidated == 0u);

    /* 4. Immutable exact slice -> SFS_ERR_PINNED. */
    StackFrameSlice immSfs;
    StackFrameSlice_Init(&immSfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         SFS_FLAG_IMMUTABLE, NULL);
    StackFrameSlice_Publish(&immSfs, exactPc, false, NULL, NULL);
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &immSfs, pool, poolLen, step2StripLookup, &lctx, true, NULL) ==
           SFS_ERR_PINNED);

    /* 5. Unpublished slice -> SFS_ERR_BUSY. */
    StackFrameSlice busySfs;
    StackFrameSlice_Init(&busySfs, (uintptr_t)payload,
                         (uint32_t)sizeof(payload), 0u, NULL);
    assert(StackFrameSlice_ValidateChainRelocatableSTW(
               &busySfs, pool, poolLen, step2StripLookup, &lctx, true, NULL) ==
           SFS_ERR_BUSY);

    printf("[PASS] test_step2_pre_cset_validate_relocatable\n");
}

static StackFrameSlice *g_step2WaitingSlices[2];
static size_t g_step2WaitingCount = 0u;

static bool step2WaitingVisitor(HelixSfVisitSliceFn visitFn, void *ctx) {
    for (size_t i = 0; i < g_step2WaitingCount; ++i) {
        if (!visitFn(g_step2WaitingSlices[i], ctx)) {
            return false;
        }
    }
    return true;
}

typedef struct Step2VisitTrack {
    size_t seen;
    size_t stopAfter;
} Step2VisitTrack;

static bool step2VisitCb(void *sfs, void *ctx) {
    Step2VisitTrack *t = (Step2VisitTrack *)ctx;
    t->seen++;
    return (t->stopAfter == 0u) || (t->seen < t->stopAfter);
}

static void test_step2_waiting_stacks_visitor_registration(void) {
    StackFrameSlice s1, s2;
    memset(&s1, 0, sizeof(s1));
    memset(&s2, 0, sizeof(s2));
    g_step2WaitingSlices[0] = &s1;
    g_step2WaitingSlices[1] = &s2;
    g_step2WaitingCount = 2u;

    HelixStackFrame_RegisterOneshotWaitingVisitor(step2WaitingVisitor);

    Step2VisitTrack t1 = {0u, 0u};
    assert(HelixStackFrame_VisitWaitingStacks(step2VisitCb, &t1));
    assert(t1.seen == 2u);

    Step2VisitTrack t2 = {0u, 1u};
    assert(!HelixStackFrame_VisitWaitingStacks(step2VisitCb, &t2));
    assert(t2.seen == 1u);

    HelixStackFrame_RegisterOneshotWaitingVisitor(NULL);
    Step2VisitTrack t3 = {0u, 0u};
    assert(!HelixStackFrame_VisitWaitingStacks(step2VisitCb, &t3));
    assert(t3.seen == 0u);

    /* Active state getter/setter roundtrip. */
    HelixStackFrameState dummy;
    memset(&dummy, 0, sizeof(dummy));
    HelixStackFrame_SetActiveState(&dummy);
    assert(HelixStackFrame_GetActiveState() == &dummy);
    HelixStackFrame_SetActiveState(NULL);
    assert(HelixStackFrame_GetActiveState() == NULL);

    printf("[PASS] test_step2_waiting_stacks_visitor_registration\n");
}

typedef struct CacheTestTransCtx {
    uintptr_t targetPc;
    uint32_t calls;
} CacheTestTransCtx;

static bool cacheTestTransitionHook(uintptr_t strippedPC,
                                    SafepointFrameInfo *outInfo, void *rawCtx) {
    CacheTestTransCtx *ctx = (CacheTestTransCtx *)rawCtx;
    ctx->calls++;
    if (strippedPC != ctx->targetPc) {
        return false;
    }
    memset(outInfo, 0, sizeof(*outInfo));
    outInfo->mapOffset = REFMAP_EMPTY_OFFSET;
    outInfo->frameSizeBytes = 64u;
    outInfo->callerSpDeltaBytes = 64u;
    outInfo->returnAddrOffset = 56;
    return true;
}

static void test_stackmap_lookup_cache_and_aba(void) {
    const uint64_t fnAddr = 0x70000ULL;
    const uint32_t offDelta = 0x20U;
    const uintptr_t exactPc = (uintptr_t)(fnAddr + offDelta);
    const uintptr_t transPc = 0x80040ULL;
    const uintptr_t missPc = 0x90040ULL;

    Buf sm1 = {0}, sm2 = {0};
    buildOneshotStackMap(&sm1, fnAddr, 64ULL, offDelta, 16, true);
    buildOneshotStackMap(&sm2, fnAddr, 128ULL, offDelta, 16, true);

    CacheTestTransCtx tctx = {.targetPc = transPc, .calls = 0u};
    StackMapOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.allowNonPointerLocations = true;
    opts.transitionHook = cacheTestTransitionHook;
    opts.transitionHookCtx = &tctx;

    StackMapIndex idx;
    assert(StackMap_Parse(&idx, sm1.data, sm1.len, &opts) == SM_OK);
    uint64_t gen1 = idx.gen;
    assert(gen1 != 0ULL);

    SafepointFrameInfo info;
    /* EXACT lookup hit twice returns identical frameSizeBytes. */
    assert(StackMap_Lookup(exactPc, &info, &idx) == SFS_LOOKUP_EXACT);
    assert(info.frameSizeBytes == 64u);
    assert(StackMap_Lookup(exactPc, &info, &idx) == SFS_LOOKUP_EXACT);
    assert(info.frameSizeBytes == 64u);

    /* C_TRANSITION lookup caches hook result so hook runs only once. */
    tctx.calls = 0u;
    assert(StackMap_Lookup(transPc, &info, &idx) == SFS_LOOKUP_C_TRANSITION);
    assert(info.frameSizeBytes == 64u);
    assert(tctx.calls == 1u);
    for (int i = 0; i < 8; i++) {
        assert(StackMap_Lookup(transPc, &info, &idx) ==
               SFS_LOOKUP_C_TRANSITION);
        assert(info.frameSizeBytes == 64u);
    }
    assert(tctx.calls == 1u);

    /* UNKNOWN negative cache avoids repeated transitionHook invocations. */
    tctx.calls = 0u;
    assert(StackMap_Lookup(missPc, &info, &idx) == SFS_LOOKUP_UNKNOWN);
    assert(tctx.calls == 1u);
    for (int i = 0; i < 8; i++) {
        assert(StackMap_Lookup(missPc, &info, &idx) == SFS_LOOKUP_UNKNOWN);
    }
    assert(tctx.calls == 1u);

    /* ABA: destroy and re-parse at the exact same StackMapIndex address. */
    StackMap_Destroy(&idx);
    assert(idx.gen == 0ULL);
    assert(StackMap_Parse(&idx, sm2.data, sm2.len, &opts) == SM_OK);
    assert(idx.gen != 0ULL && idx.gen != gen1);
    assert(StackMap_Lookup(exactPc, &info, &idx) == SFS_LOOKUP_EXACT);
    assert(info.frameSizeBytes == 128u);

    /* Eviction across 128 (> 64) distinct PCs still returns exact results. */
    for (uint32_t i = 0; i < 128u; i++) {
        uintptr_t pc = missPc + (uintptr_t)(i * 16u);
        assert(StackMap_Lookup(pc, &info, &idx) == SFS_LOOKUP_UNKNOWN);
    }
    assert(StackMap_Lookup(exactPc, &info, &idx) == SFS_LOOKUP_EXACT);
    assert(info.frameSizeBytes == 128u);

    StackMap_Destroy(&idx);
    free(sm1.data);
    free(sm2.data);
    printf("[PASS] test_stackmap_lookup_cache_and_aba\n");
}

/* The deopt operands name raw stack slots that can hold a reference. The frame
 * has to be scanned word by word, whatever its reference map lists. */
static void test_raw_stack_slots_fall_back(void) {
    for (int withSlot = 0; withSlot <= 1; withSlot++) {
        Buf sm;
        memset(&sm, 0, sizeof(sm));
        bufU8(&sm, 3); /* version 3 */
        bufU8(&sm, 0);
        bufU16(&sm, 0);
        bufU32(&sm, 1); /* numFunctions */
        bufU32(&sm, 0); /* numConstants */
        bufU32(&sm, 1); /* numRecords */
        bufU64(&sm, 0x1000);
        bufU64(&sm, 64);
        bufU64(&sm, 1); /* recordCount */
        bufU64(&sm, 1); /* patchpoint ID */
        bufU32(&sm, 0x10);
        bufU16(&sm, 0);
        bufU16(&sm, 3 + 3 + 2);
        bufWriteLoc(&sm, 4, 0, 0);
        bufWriteLoc(&sm, 4, 0, 0);
        bufWriteLoc(&sm, 4, 0, 3); /* numDeopt */
        const uint16_t spReg = hostSpDwarfReg();
        if (withSlot) {
            bufWriteLoc(&sm, 2, spReg, 32); /* Direct: the slot at sp+32 */
        } else {
            bufWriteLoc(&sm, 4, 0, 0);
        }
        bufWriteLoc(&sm, 4, 0, 0);
        bufWriteLoc(&sm, 4, 0, 1);
        bufWriteLoc(&sm, 3, spReg, 16);
        bufWriteLoc(&sm, 3, spReg, 16);
        bufAlign8(&sm);
        bufU16(&sm, 0); /* numLiveOuts */
        bufAlign8(&sm);

        HelixStackFrameState st;
        assert(HelixStackFrame_InitFromBuffers(&st, sm.data, sm.len, NULL, 0, 0,
                                               0, CFI_ARCH_HOST));
        free(sm.data);
        uint8_t stack[128] __attribute__((aligned(16)));
        memset(stack, 0, sizeof(stack));
        TestWalkCtx wctx;
        memset(&wctx, 0, sizeof(wctx));
        HelixSfWalkResult res;
        (void)HelixStackFrame_WalkCarrierStackSTW(
            &st, 0x1010ULL, (uintptr_t)stack,
            (uintptr_t)(stack + sizeof(stack)), testSlotFn, testFallbackFn,
            &wctx, &res);
        assert(res.fellBack == (withSlot == 1));
        assert(wctx.directCount == (withSlot ? 0U : 1U));
        HelixStackFrame_Destroy(&st);
    }
    printf("[PASS] test_raw_stack_slots_fall_back\n");
}

int main(void) {
    test_fail_closed_missing_inputs();
    test_missing_eh_frame_falls_back();
    test_c_transition_bridge_e2e();
    test_narrow_slot_rejected_fail_closed();
    test_load_self_fail_closed_smoke();
    test_raw_stack_slots_fall_back();
    test_stage2_oneshot_dirty_clean_o1_skip();
    test_stage2_cross_phase_dirty_isolation();
    test_stage2_multinode_chain_dirty();
    test_stage2_capture_resume_repark_lifecycle();
    test_stage2_oneshot_guard_page_skip();
    test_stage2_oneshot_unpublished_and_narrow_fail_closed();
    test_stage2_oneshot_10k_parked_vts_stress();
#if !defined(_WIN32) && (UINTPTR_MAX == UINT64_MAX) &&                         \
    (defined(__x86_64__) || defined(__aarch64__))
    test_stage3_multishot_inline_reloc_and_csr_writeback();
    test_stage3_multishot_concurrent_copy_guard();
    test_stage3_multishot_fail_closed();
#endif
    test_stage4_multishot_blob_resolver();
    test_stage13_relocate_exact_and_dirty_invariants();
    test_stage13_relocate_derived_base_plus_offset();
    test_stage13_relocate_autopin_hazards_and_multiframe();
    test_step2_oneshot_strip_c_shim_frames();
    test_step2_multishot_strip_c_shim_and_resume_rewind();
    test_step2_pre_cset_validate_relocatable();
    test_step2_waiting_stacks_visitor_registration();
    test_stackmap_lookup_cache_and_aba();
    printf("ALL HelixStackFrame Stage 1+2+3+4+13+Step2 tests PASSED\n");
    return 0;
}
