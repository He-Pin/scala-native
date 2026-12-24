/*
 * immix_precise_stack_test.c - Standalone unit tests for Stage 8 Immix
 * exact stack scanning bridge (ImmixPreciseStack.{h,c}).
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#define _DEFAULT_SOURCE

#include <stdio.h>

#include "gc/immix/ImmixPreciseStack.h"

#if IMMIX_PRECISE_STACK_ENABLED

#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* Minimal byte-writer helpers for synthetic LLVM StackMap v3 and .eh_frame. */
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
    bufU8(b, 0);
    bufU16(b, 8);
    bufU16(b, reg);
    bufU16(b, 0);
    bufU32(b, (uint32_t)off);
}

static uint16_t hostSpDwarfReg(void) {
#if defined(__aarch64__)
    return 31u;
#else
    return 7u;
#endif
}

static void buildTwoFrameStackMap(Buf *b, uint64_t calleeAddr,
                                  uint64_t callerAddr) {
    uint16_t spReg = hostSpDwarfReg();
    uint64_t stackSize = 56u; /* 56 + 8 return slot = 64-byte frame on x86_64 */
#if defined(__aarch64__)
    stackSize = 64u;
#endif

    bufU8(b, 3); /* version 3 */
    bufU8(b, 0);
    bufU16(b, 0);
    bufU32(b, 2); /* NumFunctions */
    bufU32(b, 0); /* NumConstants */
    bufU32(b, 2); /* NumRecords */

    bufU64(b, calleeAddr);
    bufU64(b, stackSize);
    bufU64(b, 1);

    bufU64(b, callerAddr);
    bufU64(b, stackSize);
    bufU64(b, 1);

    /* Record 0: callee safepoint at calleeAddr + 0x10 */
    bufU64(b, 1);
    bufU32(b, 0x10);
    bufU16(b, 0);
    bufU16(b, 5);
    bufWriteLoc(b, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(b, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(b, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(b, SM_LOC_INDIRECT, spReg, 8);
    bufWriteLoc(b, SM_LOC_INDIRECT, spReg, 8);
    bufAlign8(b);
    bufU16(b, 0);
    bufU16(b, 0);
    bufAlign8(b);

    /* Record 1: caller safepoint at callerAddr + 0x20 */
    bufU64(b, 2);
    bufU32(b, 0x20);
    bufU16(b, 0);
    bufU16(b, 5);
    bufWriteLoc(b, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(b, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(b, SM_LOC_CONSTANT, 0, 0);
    bufWriteLoc(b, SM_LOC_INDIRECT, spReg, 16);
    bufWriteLoc(b, SM_LOC_INDIRECT, spReg, 16);
    bufAlign8(b);
    bufU16(b, 0);
    bufU16(b, 0);
    bufAlign8(b);
}

static void buildCTransitionEhFrame(Buf *b, uint64_t cPcBegin) {
    uint8_t spReg = (uint8_t)hostSpDwarfReg();
    uint8_t raReg =
#if defined(__aarch64__)
        30u;
#else
        16u;
#endif
    size_t cieLenOff = b->len;
    bufU32(b, 0);
    size_t cieBody = b->len;
    bufU32(b, 0);
    bufU8(b, 1);
    bufU8(b, 'z');
    bufU8(b, 'R');
    bufU8(b, 0);
    bufU8(b, 1);
    bufU8(b, 0x78);
    bufU8(b, raReg);
    bufU8(b, 1);
    bufU8(b, 0x00);
    bufU8(b, 0x0c);
    bufU8(b, spReg);
    bufU8(b, 8);
    bufU8(b, (uint8_t)(0x80u | raReg));
    bufU8(b, 1);
    bufAlign4(b);
    bufPatchU32(b, cieLenOff, (uint32_t)(b->len - cieBody));

    size_t fdeLenOff = b->len;
    bufU32(b, 0);
    size_t fdeBody = b->len;
    bufU32(b, (uint32_t)(fdeBody));
    bufU64(b, cPcBegin);
    bufU64(b, 0x40);
    bufU8(b, 0);
    bufU8(b, 0x0e);
    bufU8(b, 64);
    bufAlign4(b);
    bufPatchU32(b, fdeLenOff, (uint32_t)(b->len - fdeBody));

    bufU32(b, 0);
}

typedef struct TestMarkCtx {
    void *markedPtrs[64];
    size_t markedCount;
    uintptr_t fallbackRanges[16][2];
    size_t fallbackCount;
    bool sawFallbackWord;
    bool sawFallbackWordInRange[16];
    uintptr_t targetFakeHeapAddr;
    uintptr_t guardPageAddr;
    size_t guardPageSize;
    bool guardViolation;
    int fallbackReturnCode;
} TestMarkCtx;

static void testMarkSlot(void **slot, void *rawCtx) {
    TestMarkCtx *ctx = (TestMarkCtx *)rawCtx;
    assert(ctx->markedCount < 64);
    ctx->markedPtrs[ctx->markedCount++] = *slot;
}

static int testFallback(uintptr_t curSp, uint32_t remainingBytes,
                        uintptr_t curIP, void *rawCtx) {
    (void)curIP;
    TestMarkCtx *ctx = (TestMarkCtx *)rawCtx;
    uintptr_t end = curSp + (uintptr_t)remainingBytes;
    if (ctx->guardPageSize > 0) {
        uintptr_t gStart = ctx->guardPageAddr;
        uintptr_t gEnd = gStart + ctx->guardPageSize;
        if (curSp < gEnd && end > gStart) {
            ctx->guardViolation = true;
            return -1;
        }
    }
    size_t rangeIdx = ctx->fallbackCount;
    if (rangeIdx < 16) {
        ctx->fallbackRanges[rangeIdx][0] = curSp;
        ctx->fallbackRanges[rangeIdx][1] = end;
        ctx->sawFallbackWordInRange[rangeIdx] = false;
        ctx->fallbackCount++;
    }
    if (ctx->fallbackReturnCode != 0) {
        return ctx->fallbackReturnCode;
    }
    const uintptr_t *words = (const uintptr_t *)curSp;
    size_t count = (size_t)remainingBytes / sizeof(uintptr_t);
    for (size_t i = 0; i < count; i++) {
        if (words[i] == ctx->targetFakeHeapAddr) {
            ctx->sawFallbackWord = true;
            if (rangeIdx < 16) {
                ctx->sawFallbackWordInRange[rangeIdx] = true;
            }
        }
    }
    return 0;
}

static bool wasMarked(const TestMarkCtx *ctx, const void *ptr) {
    for (size_t i = 0; i < ctx->markedCount; i++) {
        if (ctx->markedPtrs[i] == ptr) {
            return true;
        }
    }
    return false;
}

static void *testBlobResolver(const void *blobPayload, size_t byteLength) {
    (void)byteLength;
    return (void *)blobPayload;
}

static void test_exact_chain_and_no_conservative_leaks(void) {
    Buf sm = {0};
    buildTwoFrameStackMap(&sm, 0x10000u, 0x20000u);

    ImmixPreciseStackState st;
    assert(ImmixPreciseStack_InitFromBuffers(
        &st, sm.data, sm.len, NULL, 0, 0, 0, CFI_ARCH_HOST));

    uintptr_t liveCalleeObj = 0xDEADBEE0ULL;
    uintptr_t liveCallerObj = 0xCAFEBAB0ULL;
    uintptr_t staleIntWord = 0xBAD0F000ULL;
    uintptr_t staleDeadObj = 0xDEAD0000ULL;

    _Alignas(16) uintptr_t stack[16];
    memset(stack, 0, sizeof(stack));
    stack[1] = liveCalleeObj;
    stack[2] = staleIntWord;
    stack[3] = staleDeadObj;
    stack[7] = 0x20020u;
    stack[9] = staleDeadObj;
    stack[10] = liveCallerObj;
    stack[15] = 0u;

    TestMarkCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ImmixPreciseWalkResult res;
    bool ok = ImmixPreciseStack_ScanChainSTW(
        &st, 0x10010u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res);

    assert(ok);
    assert(res.status == REFMAP_OK);
    assert(res.framesWalked == 2u);
    assert(res.slotsVisited == 2u);
    assert(ctx.fallbackCount == 0u);
    assert(!res.fellBack);

    assert(wasMarked(&ctx, (const void *)liveCalleeObj));
    assert(wasMarked(&ctx, (const void *)liveCallerObj));
    assert(!wasMarked(&ctx, (const void *)staleIntWord));
    assert(!wasMarked(&ctx, (const void *)staleDeadObj));

    assert(stack[1] == liveCalleeObj);
    assert(stack[10] == liveCallerObj);

    ImmixPreciseStack_Destroy(&st);
    free(sm.data);
    printf("PASS: test_exact_chain_and_no_conservative_leaks\n");
}

static void test_oneshot_slice_with_guard_page(void) {
    Buf sm = {0};
    buildTwoFrameStackMap(&sm, 0x10000u, 0x20000u);

    ImmixPreciseStackState st;
    assert(ImmixPreciseStack_InitFromBuffers(
        &st, sm.data, sm.len, NULL, 0, 0, 0, CFI_ARCH_HOST));

    size_t pageSize = (size_t)sysconf(_SC_PAGESIZE);
    /* 3-page region: [accessible page 0][PROT_NONE guard page 1][accessible page 2] */
    uint8_t *region = (uint8_t *)mmap(NULL, pageSize * 3,
                                      PROT_READ | PROT_WRITE,
                                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(region != MAP_FAILED);
    uintptr_t guardAddr = (uintptr_t)(region + pageSize);
    assert(mprotect(region + pageSize, pageSize, PROT_NONE) == 0);

    uintptr_t liveObj = 0x11223340ULL;
    uintptr_t staleObj = 0x99887760ULL;
    uintptr_t fallbackMarker = 0x77770000ULL;

    /* Part A: exact root scan with guard page configured */
    uintptr_t *frame = (uintptr_t *)region;
    frame[1] = liveObj;
    frame[2] = staleObj;
    frame[7] = 0u;

    StackFrameSlice *slice = StackSliceDelimccOneshot_Create();
    assert(slice != NULL);
    assert(StackSliceDelimccOneshot_Park(
               slice, (uintptr_t)region, (uintptr_t)(region + pageSize * 3),
               0x10010u, 0u, NULL, guardAddr, pageSize, NULL, NULL,
               NULL) == REFMAP_OK);

    TestMarkCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.guardPageAddr = guardAddr;
    ctx.guardPageSize = pageSize;
    ImmixPreciseWalkResult res;
    assert(ImmixPreciseStack_ScanOneshotSliceSTW(
        &st, slice, guardAddr, pageSize, testMarkSlot, testFallback, &ctx,
        &res));
    assert(res.slotsVisited == 1u);
    assert(wasMarked(&ctx, (const void *)liveObj));
    assert(!wasMarked(&ctx, (const void *)staleObj));
    assert(!ctx.guardViolation);
    assert(StackSliceDelimccOneshot_Resume(slice, NULL, 0, NULL) == REFMAP_OK);

    /* Part B: unknown-IP fallback overlapping the PROT_NONE guard page MUST
     * split around [guardAddr, guardAddr + pageSize) and never touch it. */
    uintptr_t *afterGuard = (uintptr_t *)(region + pageSize * 2);
    frame[0] = fallbackMarker;
    afterGuard[0] = fallbackMarker;

    assert(StackSliceDelimccOneshot_Park(
               slice, (uintptr_t)region, (uintptr_t)(region + pageSize * 3),
               0x99999u, 0u, NULL, guardAddr, pageSize, NULL, NULL,
               NULL) == REFMAP_OK);

    memset(&ctx, 0, sizeof(ctx));
    ctx.guardPageAddr = guardAddr;
    ctx.guardPageSize = pageSize;
    ctx.targetFakeHeapAddr = fallbackMarker;
    assert(ImmixPreciseStack_ScanOneshotSliceSTW(
        &st, slice, guardAddr, pageSize, testMarkSlot, testFallback, &ctx,
        &res));
    assert(res.fellBack);
    assert(!ctx.guardViolation);
    assert(ctx.fallbackCount == 2u);
    assert(ctx.fallbackRanges[0][0] == (uintptr_t)region);
    assert(ctx.fallbackRanges[0][1] == guardAddr);
    assert(ctx.fallbackRanges[1][0] == guardAddr + pageSize);
    assert(ctx.fallbackRanges[1][1] == (uintptr_t)(region + pageSize * 3));
    assert(ctx.sawFallbackWord);
    assert(ctx.sawFallbackWordInRange[0] && ctx.sawFallbackWordInRange[1]);

    assert(StackSliceDelimccOneshot_Resume(slice, NULL, 0, NULL) == REFMAP_OK);
    StackSliceDelimccOneshot_Destroy(slice);
    munmap(region, pageSize * 3);
    ImmixPreciseStack_Destroy(&st);
    free(sm.data);
    printf("PASS: test_oneshot_slice_with_guard_page\n");
}

static void test_multishot_inline_and_resolver(void) {
    Buf sm = {0};
    buildTwoFrameStackMap(&sm, 0x10000u, 0x20000u);

    ImmixPreciseStackState st;
    assert(ImmixPreciseStack_InitFromBuffers(
        &st, sm.data, sm.len, NULL, 0, 0, 0, CFI_ARCH_HOST));

    size_t payOff = StackSliceDelimccMultishot_PayloadOffset(0);
    size_t totalBytes = StackSliceDelimccMultishot_CalcBufferSize(64u, 0);
    assert(payOff >= sizeof(StackFrameSlice));
    assert(totalBytes >= payOff + 64u);

    uint8_t *blob = (uint8_t *)calloc(1, totalBytes);
    assert(blob != NULL);
    StackFrameSlice *msSlice = (StackFrameSlice *)blob;
    uintptr_t *payload = (uintptr_t *)(blob + payOff);

    uintptr_t liveObj = 0x55667780ULL;
    uintptr_t nonPtr = 0x44332210ULL;
    payload[1] = liveObj;
    payload[2] = nonPtr;
    payload[7] = 0u;

    assert(StackSliceDelimccMultishot_CaptureAfterMemcpy(
               msSlice, (uintptr_t)payload, 64u, 0x10010u, 0u, NULL, NULL,
               NULL, NULL) == REFMAP_OK);

    /* Resolver registration & lookup */
    ImmixPreciseStack_RegisterMultishotBlobResolver(NULL);
    assert(ImmixPreciseStack_ResolveMultishotSliceForBlob(blob, totalBytes) ==
           NULL);
    ImmixPreciseStack_RegisterMultishotBlobResolver(testBlobResolver);
    assert(ImmixPreciseStack_ResolveMultishotSliceForBlob(blob, totalBytes) ==
           msSlice);
    assert(ImmixPreciseStack_ResolveMultishotSliceForBlob(NULL, totalBytes) ==
           NULL);
    assert(ImmixPreciseStack_ResolveMultishotSliceForBlob(blob, 0u) == NULL);
    ImmixPreciseStack_RegisterMultishotBlobResolver(NULL);

    TestMarkCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ImmixPreciseWalkResult res;
    assert(ImmixPreciseStack_ScanMultishotSliceSTW(
        &st, msSlice, testMarkSlot, testFallback, &ctx, &res));
    assert(res.slotsVisited == 1u);
    assert(wasMarked(&ctx, (const void *)liveObj));
    assert(!wasMarked(&ctx, (const void *)nonPtr));

    /* Fail-closed: non-inline slice MUST be rejected */
    StackFrameSlice externalSlice;
    StackFrameSlice_Init(&externalSlice, (uintptr_t)payload, 64u, 0u, NULL);
    StackFrameSlice_Publish(&externalSlice, 0x10010u, false, NULL, NULL);
    memset(&ctx, 0, sizeof(ctx));
    assert(!ImmixPreciseStack_ScanMultishotSliceSTW(
        &st, &externalSlice, testMarkSlot, testFallback, &ctx, &res));
    assert(ctx.markedCount == 0u);

    free(blob);
    ImmixPreciseStack_Destroy(&st);
    free(sm.data);
    printf("PASS: test_multishot_inline_and_resolver\n");
}

static void test_c_transition_unknown_fallback_and_abort(void) {
    Buf sm = {0};
    Buf eh = {0};
    buildTwoFrameStackMap(&sm, 0x10000u, 0x20000u);
    buildCTransitionEhFrame(&eh, 0x30000u);

    ImmixPreciseStackState st;
    assert(ImmixPreciseStack_InitFromBuffers(
        &st, sm.data, sm.len, eh.data, eh.len, 0u, 0u, CFI_ARCH_HOST));

    uintptr_t cFrameWord = 0xFEEDFACEULL;
    uintptr_t callerLive = 0xABCD1230ULL;
    uintptr_t callerStale = 0xDEAD2220ULL;

    _Alignas(16) uintptr_t stack[16];
    memset(stack, 0, sizeof(stack));
    stack[2] = cFrameWord;
    stack[7] = 0x20020u;
    stack[9] = callerStale;
    stack[10] = callerLive;
    stack[15] = 0u;

    TestMarkCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.targetFakeHeapAddr = cFrameWord;
    ImmixPreciseWalkResult res;
    assert(ImmixPreciseStack_ScanChainSTW(
        &st, 0x30010u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res));
    assert(res.fallbackFrames == 1u);
    assert(res.fellBack);
    assert(ctx.sawFallbackWord);
    assert(wasMarked(&ctx, (const void *)callerLive));
    assert(!wasMarked(&ctx, (const void *)callerStale));

    /* Unknown IP without CFI coverage triggers fallback */
    memset(&ctx, 0, sizeof(ctx));
    ctx.targetFakeHeapAddr = cFrameWord;
    assert(ImmixPreciseStack_ScanChainSTW(
        &st, 0x44444u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res));
    assert(res.fellBack);
    assert(res.fallbackFrames == 1u);
    assert(ctx.sawFallbackWord);

    /* Non-zero fallback return code MUST abort and return false */
    memset(&ctx, 0, sizeof(ctx));
    ctx.fallbackReturnCode = -42;
    assert(!ImmixPreciseStack_ScanChainSTW(
        &st, 0x44444u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res));
    assert(res.status == -42);
    assert(res.fellBack);

    /* Fail-closed on NULL / uninitialized / malformed / empty StackMap */
    ImmixPreciseStackState zeroSt;
    memset(&zeroSt, 0, sizeof(zeroSt));
    assert(!ImmixPreciseStack_ScanChainSTW(
        NULL, 0x10010u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res));
    assert(!ImmixPreciseStack_ScanChainSTW(
        &zeroSt, 0x10010u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res));
    assert(!ImmixPreciseStack_InitFromBuffers(
        &zeroSt, NULL, 0u, NULL, 0u, 0u, 0u, CFI_ARCH_HOST));
    const uint8_t badSm[8] = {0x99, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04};
    assert(!ImmixPreciseStack_InitFromBuffers(
        &zeroSt, badSm, sizeof(badSm), NULL, 0u, 0u, 0u, CFI_ARCH_HOST));

    ImmixPreciseStack_Destroy(&st);
    free(sm.data);
    free(eh.data);
    printf("PASS: test_c_transition_unknown_fallback_and_abort\n");
}

static StackFrameLookupStatus narrowLookupStub(uintptr_t strippedIP,
                                               SafepointFrameInfo *outInfo,
                                               void *lookupCtx) {
    (void)lookupCtx;
    if (strippedIP == 0x50000u) {
        memset(outInfo, 0, sizeof(*outInfo));
        outInfo->mapOffset = 0u;
        outInfo->frameSizeBytes = 64u;
        outInfo->callerSpDeltaBytes = 64u;
        outInfo->returnAddrOffset = 56;
        return SFS_LOOKUP_EXACT;
    }
    return SFS_LOOKUP_UNKNOWN;
}

static void test_narrow_slot_rejected(void) {
    /* Encode a ReferenceMap entry with REFMAP_FLAG_NARROW_SLOTS set. */
    ReferenceMapRun run = {0, 0, 1};
    ReferenceMapDesc desc;
    memset(&desc, 0, sizeof(desc));
    desc.flags = REFMAP_FLAG_NARROW_SLOTS;
    desc.directRunCount = 1u;
    desc.directRuns = &run;

    uint8_t pool[64];
    uint32_t written = 0u;
    assert(ReferenceMap_Encode(&desc, pool, sizeof(pool), &written) ==
           REFMAP_OK);

    _Alignas(16) uintptr_t stack[8];
    memset(stack, 0, sizeof(stack));
    stack[0] = 0x12345678ULL;

    /* Walk directly via ImmixPreciseStackState populated with the encoded pool. */
    ImmixPreciseStackState st;
    memset(&st, 0, sizeof(st));
    st.smIndex.pool = pool;
    st.smIndex.poolSize = written;
    st.smIndex.pcs = (uintptr_t *)malloc(sizeof(uintptr_t));
    st.smIndex.frames = (SafepointFrameInfo *)malloc(sizeof(SafepointFrameInfo));
    st.smIndex.hashSlots = (uint32_t *)malloc(sizeof(uint32_t) * 2u);
    assert(st.smIndex.pcs != NULL && st.smIndex.frames != NULL &&
           st.smIndex.hashSlots != NULL);
    st.smIndex.pcs[0] = 0x50000u;
    st.smIndex.count = 1u;
    st.smIndex.hashMask = 1u;
    st.smIndex.hashSlots[0] = 0u;
    st.smIndex.hashSlots[1] = 0u;
    (void)narrowLookupStub(0x50000u,
                           &st.smIndex.frames[0], NULL);
    st.smReady = true;
    st.initialized = true;

    TestMarkCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ImmixPreciseWalkResult res;
    bool ok = ImmixPreciseStack_ScanChainSTW(
        &st, 0x50000u, (uintptr_t)stack, (uintptr_t)(stack + 8), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res);
    assert(!ok);
    assert(res.status == REFMAP_ERR_FORMAT);
    assert(res.fellBack);
    assert(ctx.markedCount == 0u);

    free(st.smIndex.pcs);
    free(st.smIndex.frames);
    free(st.smIndex.hashSlots);
    printf("PASS: test_narrow_slot_rejected\n");
}


typedef struct ImmixStage13FwdCtx {
    uintptr_t oldBase;
    uintptr_t delta;
    uint32_t fwdCalls;
} ImmixStage13FwdCtx;

static void *immixStage13ForwardFn(void *obj, void *rawCtx) {
    ImmixStage13FwdCtx *fctx = (ImmixStage13FwdCtx *)rawCtx;
    fctx->fwdCalls++;
    uintptr_t p = (uintptr_t)obj;
    if (p >= fctx->oldBase && p < fctx->oldBase + 0x10000ULL) {
        return (void *)(p + fctx->delta);
    }
    return obj;
}

static void initImmixMockIndex(ImmixPreciseStackState *st, uint8_t *pool,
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

static void test_stage13_relocate_exact_and_derived(void) {
    uint8_t pool[128];
    uint32_t poolLen = 0u;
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
                                           pool, sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    uintptr_t pcs[2] = {0xA0010ULL, 0xA0020ULL};
    SafepointFrameInfo frames[2];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 32u;
    frames[0].callerSpDeltaBytes = 40u;
    frames[0].returnAddrOffset = 32;
    frames[1].mapOffset = 0u;
    frames[1].frameSizeBytes = 32u;
    frames[1].callerSpDeltaBytes = 32u;

    ImmixPreciseStackState st;
    initImmixMockIndex(&st, pool, poolLen, pcs, frames, 2u);

    _Alignas(16) uintptr_t payload[9];
    memset(payload, 0, sizeof(payload));
    const uintptr_t oldBase = 0x40000000ULL;
    const uintptr_t delta = 0x00200000ULL;
    payload[0] = oldBase;
    payload[1] = 0x11223344ULL;
    payload[2] = oldBase + 0x20ULL;
    payload[4] = pcs[1];
    payload[5] = oldBase + 0x100ULL;
    payload[6] = 0x55667788ULL;
    payload[7] = oldBase + 0x138ULL;

    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0u, NULL);
    StackFrameSlice_Publish(&sfs, pcs[0], false, NULL, NULL);

    ImmixStage13FwdCtx fctx = {oldBase, delta, 0u};
    ImmixPreciseWalkResult res;
    assert(ImmixPreciseStack_RelocateSliceSTW(&st, &sfs,
                                              immixStage13ForwardFn,
                                              &fctx, &res));
    assert(res.status == REFMAP_OK);
    assert(res.framesWalked == 2u);
    assert(res.slotsVisited == 2u);
    assert(!res.fellBack);
    assert(!StackFrameSlice_IsPinned(&sfs));

    assert(payload[0] == oldBase + delta);
    assert(payload[1] == 0x11223344ULL);
    assert(payload[2] == oldBase + delta + 0x20ULL);
    assert(payload[5] == oldBase + 0x100ULL + delta);
    assert(payload[6] == 0x55667788ULL);
    assert(payload[7] == oldBase + 0x138ULL + delta);

    free(st.smIndex.hashSlots);
    printf("PASS: test_stage13_relocate_exact_and_derived\n");
}

static void test_stage13_relocate_autopin_and_no_partial(void) {
    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[512];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           pool, sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    uintptr_t pcs[1] = {0xA1000ULL};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 16u;
    frames[0].callerSpDeltaBytes = 24u;
    frames[0].returnAddrOffset = 16;

    ImmixPreciseStackState st;
    initImmixMockIndex(&st, pool, poolLen, pcs, frames, 1u);

    _Alignas(16) uintptr_t payload[6];
    memset(payload, 0, sizeof(payload));
    const uintptr_t oldBase = 0x50000000ULL;
    const uintptr_t delta = 0x00100000ULL;
    payload[0] = oldBase + 0x40ULL;
    payload[2] = 0xDEADBEEFULL; /* unknown caller PC */

    /* Multi-frame chain: frame 0 exact, frame 1 unknown -> no partial reloc. */
    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0u, NULL);
    StackFrameSlice_Publish(&sfs, pcs[0], false, NULL, NULL);

    ImmixStage13FwdCtx fctx = {oldBase, delta, 0u};
    ImmixPreciseWalkResult res;
    assert(!ImmixPreciseStack_RelocateSliceSTW(&st, &sfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(res.fellBack);
    assert(fctx.fwdCalls == 0u);
    assert(payload[0] == oldBase + 0x40ULL);
    assert(StackFrameSlice_IsPinned(&sfs));

    /* Narrow-only map -> auto-pins, 0 slots rewritten. */
    uint8_t narrowPool[64];
    uint32_t narrowLen = 0u;
    ReferenceMapRawDesc nraw;
    memset(&nraw, 0, sizeof(nraw));
    nraw.flags = REFMAP_FLAG_NARROW_SLOTS;
    nraw.directStackCount = 1u;
    nraw.directStackOffsetsBytes = directOffs;
    assert(ReferenceMap_NormalizeAndEncode(&nraw, scratch, sizeof(scratch),
                                           narrowPool, sizeof(narrowPool),
                                           &narrowLen) == REFMAP_OK);
    SafepointFrameInfo nframes[1];
    memset(nframes, 0, sizeof(nframes));
    nframes[0].mapOffset = 0u;
    nframes[0].frameSizeBytes = 16u;
    nframes[0].callerSpDeltaBytes = 16u;
    ImmixPreciseStackState nst;
    initImmixMockIndex(&nst, narrowPool, narrowLen, pcs, nframes, 1u);

    StackFrameSlice nsfs;
    StackFrameSlice_Init(&nsfs, (uintptr_t)payload, 16u, 0u, NULL);
    StackFrameSlice_Publish(&nsfs, pcs[0], false, NULL, NULL);
    assert(!ImmixPreciseStack_RelocateSliceSTW(&nst, &nsfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(fctx.fwdCalls == 0u);
    assert(StackFrameSlice_IsPinned(&nsfs));
    free(nst.smIndex.hashSlots);

    /* Unparked (UNPUBLISHED) slice -> transient SFS_ERR_BUSY, NOT pinned. */
    StackFrameSlice usfs;
    StackFrameSlice_Init(&usfs, (uintptr_t)payload, 16u, 0u, NULL);
    assert(!ImmixPreciseStack_RelocateSliceSTW(&st, &usfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_BUSY);
    assert(fctx.fwdCalls == 0u);
    assert(!StackFrameSlice_IsPinned(&usfs));

    /* Active/modifying slice -> SFS_ERR_BUSY, NOT pinned; succeeds once idle. */
    _Alignas(16) uintptr_t idlePay[2] = {oldBase + 0x80ULL, 0u};
    StackFrameSlice msfs;
    StackFrameSlice_Init(&msfs, (uintptr_t)idlePay, (uint32_t)sizeof(idlePay),
                         0u, NULL);
    StackFrameSlice_BeginModify(&msfs);
    assert(!ImmixPreciseStack_RelocateSliceSTW(&st, &msfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_BUSY);
    assert(fctx.fwdCalls == 0u);
    assert(!StackFrameSlice_IsPinned(&msfs));
    StackFrameSlice_CommitModified(&msfs, pcs[0], false, NULL, NULL);
    assert(ImmixPreciseStack_RelocateSliceSTW(&st, &msfs,
                                              immixStage13ForwardFn,
                                              &fctx, &res));
    assert(res.status == REFMAP_OK);
    assert(idlePay[0] == oldBase + 0x80ULL + delta);
    fctx.fwdCalls = 0u;

    /* SFS_FLAG_IMMUTABLE -> SFS_ERR_PINNED, NOT mutated/pinned. */
    _Alignas(16) uintptr_t immPay[2] = {oldBase + 0xC0ULL, 0u};
    StackFrameSlice isfs;
    StackFrameSlice_Init(&isfs, (uintptr_t)immPay, (uint32_t)sizeof(immPay),
                         SFS_FLAG_IMMUTABLE, NULL);
    StackFrameSlice_Publish(&isfs, pcs[0], false, NULL, NULL);
    assert(!ImmixPreciseStack_RelocateSliceSTW(&st, &isfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(fctx.fwdCalls == 0u);
    assert(immPay[0] == oldBase + 0xC0ULL);
    assert(!StackFrameSlice_IsPinned(&isfs));

    /* HELIX_MS_COPY_MASK busy guard on inline slice -> SFS_ERR_BUSY, NOT pinned. */
    _Alignas(16) uint8_t inlineBuf[sizeof(StackFrameSlice) + 16u];
    memset(inlineBuf, 0, sizeof(inlineBuf));
    StackFrameSlice *gsfs = (StackFrameSlice *)inlineBuf;
    gsfs->payloadRef = (intptr_t)sizeof(StackFrameSlice);
    gsfs->payloadSizeBytes = 16u;
    gsfs->ip = pcs[0];
    gsfs->flags = SFS_STATE_PUBLISHED | SFS_FLAG_INLINE_PAYLOAD |
                  (1U << HELIX_MS_COPY_SHIFT);
    assert(!ImmixPreciseStack_RelocateSliceSTW(&st, gsfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_BUSY);
    assert(fctx.fwdCalls == 0u);
    assert(!StackFrameSlice_IsPinned(gsfs));

    /* Caller-arg error (NULL forwardFn) must NOT pin slice. */
    assert(!ImmixPreciseStack_RelocateSliceSTW(&st, &usfs, NULL, &fctx, &res));
    assert(res.status == REFMAP_ERR_ARG);
    assert(!StackFrameSlice_IsPinned(&usfs));

    /* C-transition frame via .eh_frame pierce -> auto-pins, 0 slots rewritten. */
    Buf smBuf = {0}, ehBuf = {0};
    const uint64_t cPc = 0x30010ULL;
    buildCTransitionEhFrame(&ehBuf, 0x30000ULL);
    bufU8(&smBuf, 3); bufU8(&smBuf, 0); bufU16(&smBuf, 0);
    bufU32(&smBuf, 0); bufU32(&smBuf, 0); bufU32(&smBuf, 0);
    ImmixPreciseStackState cst;
    assert(ImmixPreciseStack_InitFromBuffers(&cst, smBuf.data, smBuf.len,
                                             ehBuf.data, ehBuf.len, 0u, 0u,
                                             CFI_ARCH_HOST));
    _Alignas(16) uint8_t cStack[128];
    memset(cStack, 0, sizeof(cStack));
    StackFrameSlice csfs;
    StackFrameSlice_Init(&csfs, (uintptr_t)cStack, (uint32_t)sizeof(cStack),
                         0u, NULL);
    StackFrameSlice_Publish(&csfs, (uintptr_t)cPc, false, NULL, NULL);
    assert(!ImmixPreciseStack_RelocateSliceSTW(&cst, &csfs,
                                               immixStage13ForwardFn,
                                               &fctx, &res));
    assert(res.status == SFS_ERR_PINNED);
    assert(fctx.fwdCalls == 0u);
    assert(StackFrameSlice_IsPinned(&csfs));
    ImmixPreciseStack_Destroy(&cst);
    free(smBuf.data);
    free(ehBuf.data);

    free(st.smIndex.hashSlots);
    printf("PASS: test_stage13_relocate_autopin_and_no_partial\n");
}

typedef struct {
    TestMarkCtx markCtx;
    uint32_t conservativeCalls;
    uintptr_t conservativeFroms[4];
    uintptr_t conservativeTos[4];
} MultiRangeCtx;

static void testConservativeRange(uintptr_t from, uintptr_t to, void *ctx) {
    MultiRangeCtx *mc = (MultiRangeCtx *)ctx;
    assert(mc->conservativeCalls < 4u);
    mc->conservativeFroms[mc->conservativeCalls] = from;
    mc->conservativeTos[mc->conservativeCalls] = to;
    mc->conservativeCalls++;
}

static void test_multi_range_active_selection(void) {
    uintptr_t rFroms[2] = {0x1000u, 0x3000u};
    uintptr_t rTos[2]   = {0x2000u, 0x4000u};

    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0x7000u, 0x1000u) == 0);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0x7000u, 0x1FFFu) == 0);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0x7000u, 0x2000u) == -1);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0x7000u, 0x3500u) == 1);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0x7000u, 0x4000u) == -1);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0u,      0x1500u) == -1);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 2, 0x7000u, 0u)      == -1);
    /* nRanges == 0 and NULL pointer guards. */
    assert(ImmixPreciseStack_FindActiveRange(rFroms, rTos, 0, 0x7000u, 0x1500u) == -1);
    assert(ImmixPreciseStack_FindActiveRange(NULL,   rTos, 2, 0x7000u, 0x1500u) == -1);
    assert(ImmixPreciseStack_FindActiveRange(rFroms, NULL, 2, 0x7000u, 0x1500u) == -1);

    uintptr_t badFroms[2] = {0x5000u, 0x3000u};
    uintptr_t badTos[2]   = {0x5000u, 0x4000u};
    assert(ImmixPreciseStack_FindActiveRange(badFroms, badTos, 2, 0x7000u, 0x5000u) == -1);
    assert(ImmixPreciseStack_FindActiveRange(badFroms, badTos, 2, 0x7000u, 0x3200u) == 1);

    /* Build a real 1-frame stackmap for range[1] so ScanRangesSTW exercises
     * production dispatch for both success and failure fallback. */
    ReferenceMapDesc desc;
    memset(&desc, 0, sizeof(desc));
    ReferenceMapRun run = {1, 0u, 1u};
    desc.directRunCount = 1u;
    desc.directRuns = &run;
    uint8_t pool[64];
    uint32_t written = 0u;
    assert(ReferenceMap_Encode(&desc, pool, sizeof(pool), &written) == REFMAP_OK);

    uintptr_t pcs[1] = {0x70010u};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 64u;
    frames[0].callerSpDeltaBytes = 64u;
    frames[0].returnAddrOffset = 56;

    ImmixPreciseStackState st;
    initImmixMockIndex(&st, pool, written, pcs, frames, 1u);

    _Alignas(16) uintptr_t stack0[8];
    _Alignas(16) uintptr_t stack1[8];
    memset(stack0, 0, sizeof(stack0));
    memset(stack1, 0, sizeof(stack1));
    const uintptr_t liveObj = 0x555500DEAD112200ULL;
    stack1[1] = liveObj;

    uintptr_t realFroms[2] = {(uintptr_t)stack0, (uintptr_t)stack1};
    uintptr_t realTos[2]   = {(uintptr_t)(stack0 + 8), (uintptr_t)(stack1 + 8)};

    /* (a) Range 1 matches & succeeds: range 1 scanned precisely, range 0 conservatively. */
    MultiRangeCtx mc;
    memset(&mc, 0, sizeof(mc));
    ImmixPreciseWalkResult res;
    int scannedIdx = ImmixPreciseStack_ScanRangesSTW(
        &st, realFroms, realTos, 2, 0x70010u, (uintptr_t)stack1, 0U, NULL,
        testMarkSlot, testFallback, testConservativeRange, &mc, &res);
    assert(scannedIdx == 1);
    assert(res.status == REFMAP_OK);
    assert(wasMarked(&mc.markCtx, (const void *)liveObj));
    assert(mc.conservativeCalls == 1u);
    assert(mc.conservativeFroms[0] == realFroms[0]);
    assert(mc.conservativeTos[0] == realTos[0]);

    /* (b) Range 1 matches but ScanChainSTW fails (non-zero csrMask with NULL csrSlots):
     * ALL ranges scanned conservatively (preciseRangeIdx reset to -1). */
    memset(&mc, 0, sizeof(mc));
    scannedIdx = ImmixPreciseStack_ScanRangesSTW(
        &st, realFroms, realTos, 2, 0x70010u, (uintptr_t)stack1, (uint16_t)(1U << 1U), NULL,
        testMarkSlot, testFallback, testConservativeRange, &mc, &res);
    assert(scannedIdx == -1);
    assert(mc.conservativeCalls == 2u);
    assert(mc.conservativeFroms[0] == realFroms[0]);
    assert(mc.conservativeFroms[1] == realFroms[1]);

    /* (c) Lookup-failure fallback: unknown top PC triggers fallbackFn while keeping other ranges conservative. */
    memset(&mc, 0, sizeof(mc));
    scannedIdx = ImmixPreciseStack_ScanRangesSTW(
        &st, realFroms, realTos, 2, 0xDEADBEEFu, (uintptr_t)stack1, 0U, NULL,
        testMarkSlot, testFallback, testConservativeRange, &mc, &res);
    assert(scannedIdx == 1);
    assert(res.status == REFMAP_OK);
    assert(res.fellBack);
    assert(mc.conservativeCalls == 1u);
    assert(mc.conservativeFroms[0] == realFroms[0]);
    assert(mc.conservativeTos[0] == realTos[0]);

    free(st.smIndex.hashSlots);
    printf("PASS: test_multi_range_active_selection\n");
}

static void test_top_csr_valid_mask_propagation(void) {
    ReferenceMapDesc desc0;
    memset(&desc0, 0, sizeof(desc0));
    ReferenceMapDesc desc1;
    memset(&desc1, 0, sizeof(desc1));
    desc1.directRegMask = (uint32_t)(1U << 1U);

    uint8_t pool[128];
    uint32_t off0 = 0u, off1 = 0u, written0 = 0u, written1 = 0u;
    assert(ReferenceMap_Encode(&desc0, pool + off0, sizeof(pool) - off0, &written0) == REFMAP_OK);
    off1 = written0;
    assert(ReferenceMap_Encode(&desc1, pool + off1, sizeof(pool) - off1, &written1) == REFMAP_OK);

    uintptr_t pcs[2] = {0x60010u, 0x60020u};
    SafepointFrameInfo frames[2];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = off0;
    frames[0].frameSizeBytes = 64u;
    frames[0].callerSpDeltaBytes = 64u;
    frames[0].returnAddrOffset = 56;
    frames[0].csrPresentMask = 0u;
    frames[1].mapOffset = off1;
    frames[1].frameSizeBytes = 64u;
    frames[1].callerSpDeltaBytes = 64u;
    frames[1].returnAddrOffset = 56;

    ImmixPreciseStackState st;
    initImmixMockIndex(&st, pool, written0 + written1, pcs, frames, 2u);

    _Alignas(16) uintptr_t stack[16];
    memset(stack, 0, sizeof(stack));
    stack[7] = 0x60020u;
    stack[15] = 0u;

    TestMarkCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ImmixPreciseWalkResult res;
    assert(!ImmixPreciseStack_ScanChainSTW(
        &st, 0x60010u, (uintptr_t)stack, (uintptr_t)(stack + 16), 0U, NULL,
        testMarkSlot, testFallback, &ctx, &res));
    assert(res.status == REFMAP_ERR_UNRESOLVED_REG);

    assert(!ImmixPreciseStack_ScanChainSTW(
        &st, 0x60010u, (uintptr_t)stack, (uintptr_t)(stack + 16),
        (uint16_t)(1U << 1U), NULL, testMarkSlot, testFallback, &ctx, &res));

    const uintptr_t liveCallerRegObj = 0x555500A1B2C3D400ULL;
    uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
    memset(csrSlots, 0, sizeof(csrSlots));
    csrSlots[1] = liveCallerRegObj;
    memset(&ctx, 0, sizeof(ctx));
    assert(ImmixPreciseStack_ScanChainSTW(
        &st, 0x60010u, (uintptr_t)stack, (uintptr_t)(stack + 16),
        (uint16_t)(1U << 1U), csrSlots, testMarkSlot, testFallback, &ctx, &res));
    assert(res.status == REFMAP_OK);
    assert(res.framesWalked == 2u);
    assert(wasMarked(&ctx, (const void *)liveCallerRegObj));

    /* Unset bit in topCsrValidMask must be ignored even when csrSlots[1] holds a value. */
    memset(&ctx, 0, sizeof(ctx));
    assert(!ImmixPreciseStack_ScanChainSTW(
        &st, 0x60010u, (uintptr_t)stack, (uintptr_t)(stack + 16),
        (uint16_t)(1U << 2U), csrSlots, testMarkSlot, testFallback, &ctx, &res));
    assert(res.status == REFMAP_ERR_UNRESOLVED_REG);
    assert(!wasMarked(&ctx, (const void *)liveCallerRegObj));

    free(st.smIndex.hashSlots);
    printf("PASS: test_top_csr_valid_mask_propagation\n");
}

int main(void) {
    test_exact_chain_and_no_conservative_leaks();
    test_oneshot_slice_with_guard_page();
    test_multishot_inline_and_resolver();
    test_c_transition_unknown_fallback_and_abort();
    test_narrow_slot_rejected();
    test_stage13_relocate_exact_and_derived();
    test_stage13_relocate_autopin_and_no_partial();
    test_multi_range_active_selection();
    test_top_csr_valid_mask_propagation();
    printf("ALL IMMIX PRECISE STACK TESTS PASSED (9/9)\n");
    return 0;
}

#else

int main(void) {
    printf("SKIP: immix_precise_stack_test (SCALANATIVE_PRECISE_STACK disabled)\n");
    return 0;
}

#endif /* IMMIX_PRECISE_STACK_ENABLED */
