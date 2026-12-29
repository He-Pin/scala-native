// Shared runtime stubs, RTTIs, and cross-suite helpers for Helix GC C tests.
#include "helix_test_common.h"
#include "StackTrace.h"
#include "platform/unwind.h"

// =============================================================================
// Minimal runtime stubs for standalone C harness
// =============================================================================
SN_ThreadLocal ThreadInfo currentThreadInfo = {0};

#ifdef USES_COMPACT_CLASS_REF
// Static buffer hosting test RTTIs so signed 32-bit offsets from
// __scalanative_class_base stay tiny and valid.
char __scalanative_class_base[18432] __attribute__((aligned(64)));
#endif

void scalanative_StackOverflowGuards_close(void) {}
static SN_ThreadLocal const HelixTestMockFrame *tlsMockUnwindFrames = NULL;
static SN_ThreadLocal int tlsMockUnwindFrameCount = 0;
static SN_ThreadLocal HelixTestUnwindStepHookFn tlsMockUnwindStepHook = NULL;

void helixTestConfigureMockUnwind(const HelixTestMockFrame *frames,
                                  int frameCount,
                                  HelixTestUnwindStepHookFn stepHook) {
    tlsMockUnwindFrames = frames;
    tlsMockUnwindFrameCount = frameCount;
    tlsMockUnwindStepHook = stepHook;
}

int scalanative_unwind_get_context(void *context) {
    if (context != NULL) {
        *(int *)context = 0;
    }
    return 0;
}

int scalanative_unwind_init_local(void *cursor, void *context) {
    (void)context;
    if (cursor == NULL) {
        return -1;
    }
    *(int *)cursor = -1;
    return 0;
}

int scalanative_unwind_step(void *cursor) {
    if (cursor == NULL || tlsMockUnwindFrameCount <= 0) {
        return 0;
    }
    int nextIdx = (*(int *)cursor) + 1;
    if (nextIdx >= tlsMockUnwindFrameCount) {
        return 0;
    }
    *(int *)cursor = nextIdx;
    if (tlsMockUnwindStepHook != NULL) {
        tlsMockUnwindStepHook(nextIdx);
    }
    return 1;
}

int scalanative_unwind_get_reg(void *cursor, int regnum, size_t *valp) {
    (void)regnum;
    if (cursor == NULL || valp == NULL) {
        return -1;
    }
    int idx = *(int *)cursor;
    if (idx < 0 || idx >= tlsMockUnwindFrameCount) {
        *valp = 0;
        return -1;
    }
    if (tlsMockUnwindFrames != NULL) {
        *valp = tlsMockUnwindFrames[idx].pc;
    } else {
        *valp = (size_t)0x100000U + (size_t)idx * 16U;
    }
    return 0;
}

int scalanative_unw_reg_ip(void) { return 0; }

size_t scalanative_unwind_sizeof_context(void) { return sizeof(max_align_t); }

size_t scalanative_unwind_sizeof_cursor(void) { return sizeof(max_align_t); }

int scalanative_unwind_get_proc_name_by_ip(size_t ip, char *buffer,
                                           size_t length, size_t *offset) {
    if (buffer == NULL || length == 0) {
        return -1;
    }
    buffer[0] = '\0';
    if (tlsMockUnwindFrames == NULL) {
        if (offset != NULL) {
            *offset = 0;
        }
        const char *syn = "helix_mock_frame+0x10";
        size_t slen = strlen(syn);
        if (slen >= length) {
            return -1;
        }
        memcpy(buffer, syn, slen + 1);
        return 0;
    }
    for (int i = 0; i < tlsMockUnwindFrameCount; i++) {
        if (tlsMockUnwindFrames[i].pc == ip) {
            if (tlsMockUnwindFrames[i].byIpRc != 0 ||
                tlsMockUnwindFrames[i].byIpSym == NULL) {
                return tlsMockUnwindFrames[i].byIpRc != 0
                           ? tlsMockUnwindFrames[i].byIpRc
                           : -1;
            }
            size_t slen = strlen(tlsMockUnwindFrames[i].byIpSym);
            if (slen >= length) {
                memcpy(buffer, tlsMockUnwindFrames[i].byIpSym, length - 1);
                buffer[length - 1] = '\0';
            } else {
                memcpy(buffer, tlsMockUnwindFrames[i].byIpSym, slen + 1);
            }
            if (offset != NULL) {
                *offset = tlsMockUnwindFrames[i].byIpOffset;
            }
            return 0;
        }
    }
    return -1;
}

int scalanative_unwind_get_proc_name(void *cursor, char *buffer, size_t length,
                                     void *offset) {
    if (cursor == NULL || buffer == NULL || length == 0) {
        return -1;
    }
    buffer[0] = '\0';
    int idx = *(int *)cursor;
    if (tlsMockUnwindFrames == NULL || idx < 0 ||
        idx >= tlsMockUnwindFrameCount) {
        return -1;
    }
    if (tlsMockUnwindFrames[idx].procNameRc != 0 ||
        tlsMockUnwindFrames[idx].procNameSym == NULL) {
        return tlsMockUnwindFrames[idx].procNameRc != 0
                   ? tlsMockUnwindFrames[idx].procNameRc
                   : -1;
    }
    size_t slen = strlen(tlsMockUnwindFrames[idx].procNameSym);
    if (slen >= length) {
        memcpy(buffer, tlsMockUnwindFrames[idx].procNameSym, length - 1);
        buffer[length - 1] = '\0';
    } else {
        memcpy(buffer, tlsMockUnwindFrames[idx].procNameSym, slen + 1);
    }
    if (offset != NULL) {
        *(size_t *)offset = tlsMockUnwindFrames[idx].procNameOffset;
    }
    return 0;
}
size_t scalanative_page_size(void) { return 16384; }

// Recoverable OutOfMemoryError test hooks (simulate OutOfMemory.scala +
// C++ exception unwind via thread-localjmp_buf when armed by Test 14).
SN_ThreadLocal jmp_buf *oomCatchBuf = NULL;
SN_ThreadLocal void *oomCaughtError = NULL;
SN_ThreadLocal bool oomCaughtWasFallback = false;
SN_ThreadLocal bool oomCaughtWasStallTimeout = false;
static SN_ThreadLocal bool oomNextIsStallTimeout = false;
void (*oomWhileCreatingError)(void) = NULL;
uint64_t mockFallbackOomSentinel = 0xFA11BAC000000001ULL;
uint64_t mockFallbackStallTimeoutOomSentinel = 0xFA11BAC057A11002ULL;

Rtti *nodeRtti = NULL;

void *scalanative_createOutOfMemoryError(void) {
    // Allocate a fresh heap object + simulated stack-trace array from the
    // emergency OOM reserve TLAB!
    oomNextIsStallTimeout = false;
    void *errObj = scalanative_GC_alloc_small(nodeRtti, 64);
    assert(errObj != NULL);
    if (oomWhileCreatingError != NULL) {
        oomWhileCreatingError();
    }
    return errObj;
}

void *scalanative_createAllocStallTimeoutError(void) {
    oomNextIsStallTimeout = true;
    void *errObj = scalanative_GC_alloc_small(nodeRtti, 64);
    assert(errObj != NULL);
    if (oomWhileCreatingError != NULL) {
        oomWhileCreatingError();
    }
    return errObj;
}

__attribute__((noreturn)) void scalanative_throw(void *obj) {
    if (oomCatchBuf != NULL) {
        oomCaughtError = obj;
        bool isHeapFb = (obj == (void *)&mockFallbackOomSentinel);
        bool isTimeoutFb =
            (obj == (void *)&mockFallbackStallTimeoutOomSentinel);
        oomCaughtWasFallback = isHeapFb || isTimeoutFb;
        oomCaughtWasStallTimeout =
            isTimeoutFb || (!isHeapFb && oomNextIsStallTimeout);
        oomNextIsStallTimeout = false;
        longjmp(*oomCatchBuf, 1);
    }
    fprintf(stderr, "Unhandled mock OutOfMemoryError in helix_gc_test\n");
    _Exit(1);
}

__attribute__((noreturn)) void scalanative_throwOutOfMemoryErrorFallback(void) {
    oomNextIsStallTimeout = false;
    scalanative_throw((void *)&mockFallbackOomSentinel);
}

__attribute__((noreturn)) void
scalanative_throwAllocStallTimeoutErrorFallback(void) {
    oomNextIsStallTimeout = true;
    scalanative_throw((void *)&mockFallbackStallTimeoutOomSentinel);
}

SN_ThreadLocal void *mockCurrentThread = NULL;
SN_ThreadLocal void *mockCurrentNativeThread = NULL;
SN_ThreadLocal void *mockCurrentLockStack = NULL;
void scalanative_tls_gc_slots(void **outSlots[3]) {
    outSlots[0] = &mockCurrentThread;
    outSlots[1] = &mockCurrentNativeThread;
    outSlots[2] = &mockCurrentLockStack;
}

bool scalanative_detectExternalThreadStack(ThreadInfo *info) {
#ifdef _MSC_VER
    uintptr_t sp = (uintptr_t)_AddressOfReturnAddress();
#else
    uintptr_t sp = (uintptr_t)__builtin_frame_address(0);
#endif
    info->stackTop = (void *)sp;
    info->stackBottom = (void *)((sp + 4096) & ~(uintptr_t)4095);
    return true;
}

static int32_t nodeRefOffsets[] = {(int32_t)offsetof(TestNode, next),
                                   (int32_t)offsetof(TestNode, aux),
                                   LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};

static int32_t weakRefOffsets[] = {LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};

static int32_t queuedRefOffsets[] = {
    (int32_t)offsetof(TestQueuedRef, nextReference),
    (int32_t)offsetof(TestQueuedRef, payloadNode), LAST_FIELD_OFFSET,
    LAST_FIELD_OFFSET};

static int32_t rawPtrHolderOffsets[] = {
    LAST_FIELD_OFFSET, (int32_t)offsetof(TestRawPtrHolder, rawPtr),
    LAST_FIELD_OFFSET};

static int32_t commonSuspendedStacksRefOffsets[] = {
    LAST_FIELD_OFFSET, (int32_t)offsetof(Object, fields), LAST_FIELD_OFFSET};

static int32_t commonEmptyObjRefOffsets[] = {LAST_FIELD_OFFSET,
                                             LAST_FIELD_OFFSET};

Rtti *objArrayRtti = NULL;
Rtti *byteArrayRtti = NULL;
Rtti *blobArrayRtti = NULL;
Rtti *weakRefRtti = NULL;
Rtti *softRefRtti = NULL;
Rtti *phantomRefRtti = NULL;
Rtti *humongousWeakRefRtti = NULL;
Rtti *rawPtrHolderRtti = NULL;
Rtti *suspendedStacksRtti = NULL;
Rtti *emptyObjRtti = NULL;
Rtti *charArrayRtti = NULL;

void initTestRttis(void) {
#ifdef USES_COMPACT_CLASS_REF
    _Static_assert(sizeof(Rtti) <= 512U,
                   "Test RTTI slots in __scalanative_class_base are spaced "
                   "512 bytes apart");
    _Static_assert(6656U + sizeof(Rtti) <= 7168U &&
                       0x1E00U + sizeof(Rtti) <=
                           sizeof(__scalanative_class_base),
                   "Test RTTI arena __scalanative_class_base too small or "
                   "collides with +7168 / boxedPtrRtti at +0x1E00");
    memset(__scalanative_class_base, 0, sizeof(__scalanative_class_base));
    // Start above offset 0 to match ClassBase (word 0 reserved as zero).
    nodeRtti = (Rtti *)(__scalanative_class_base + 64);
    objArrayRtti = (Rtti *)(__scalanative_class_base + 576);
    byteArrayRtti = (Rtti *)(__scalanative_class_base + 1088);
    weakRefRtti = (Rtti *)(__scalanative_class_base + 1600);
    // Reserve +2048..+4095 for Test 9/10/11 RTTIs; place blobArrayRtti at +4096
    // so Test 9's memset(suspendedStacksRtti, 0, sizeof(Rtti)) never overlaps.
    suspendedStacksRtti = (Rtti *)(__scalanative_class_base + 2048);
    emptyObjRtti = (Rtti *)(__scalanative_class_base + 2560);
    charArrayRtti = (Rtti *)(__scalanative_class_base + 3072);
    blobArrayRtti = (Rtti *)(__scalanative_class_base + 4096);
    rawPtrHolderRtti = (Rtti *)(__scalanative_class_base + 4608);
    // +5120 is reserved for Test 53 `mixedRtti`; +5632/+6144 for Test 59
    // `d2BaseRtti`/`d2SubRtti`; +7680 (+0x1E00) for `boxedPtrRtti`;
    // +8192/+8704/+9216 for Test 117 RTTIs.
    humongousWeakRefRtti = (Rtti *)(__scalanative_class_base + 6656);
    softRefRtti = (Rtti *)(__scalanative_class_base + 9728);
    phantomRefRtti = (Rtti *)(__scalanative_class_base + 10240);
#else
    static Rtti rNode, rObjArr, rByteArr, rWeak, rSoft, rPhantom, rHumWeak,
        rSusp, rEmpty, rCharArr, rBlobArr, rRawHolder;
    nodeRtti = &rNode;
    objArrayRtti = &rObjArr;
    byteArrayRtti = &rByteArr;
    weakRefRtti = &rWeak;
    softRefRtti = &rSoft;
    phantomRefRtti = &rPhantom;
    humongousWeakRefRtti = &rHumWeak;
    suspendedStacksRtti = &rSusp;
    emptyObjRtti = &rEmpty;
    charArrayRtti = &rCharArr;
    blobArrayRtti = &rBlobArr;
    rawPtrHolderRtti = &rRawHolder;
    memset(nodeRtti, 0, sizeof(Rtti));
    memset(objArrayRtti, 0, sizeof(Rtti));
    memset(byteArrayRtti, 0, sizeof(Rtti));
    memset(weakRefRtti, 0, sizeof(Rtti));
    memset(softRefRtti, 0, sizeof(Rtti));
    memset(phantomRefRtti, 0, sizeof(Rtti));
    memset(humongousWeakRefRtti, 0, sizeof(Rtti));
    memset(suspendedStacksRtti, 0, sizeof(Rtti));
    memset(emptyObjRtti, 0, sizeof(Rtti));
    memset(charArrayRtti, 0, sizeof(Rtti));
    memset(blobArrayRtti, 0, sizeof(Rtti));
    memset(rawPtrHolderRtti, 0, sizeof(Rtti));
#endif

    nodeRtti->size = (int32_t)sizeof(TestNode);
    nodeRtti->refFieldOffsets = nodeRefOffsets;

    objArrayRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_REFERENCES;
    objArrayRtti->size = (int32_t)sizeof(ArrayHeader);

    byteArrayRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_NONE;
    byteArrayRtti->size = (int32_t)sizeof(ArrayHeader);

    blobArrayRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_CONSERVATIVE;
    blobArrayRtti->size = (int32_t)sizeof(ArrayHeader);

    weakRefRtti->rt.flags = RTTI_REFERENCE_KIND_WEAK;
    weakRefRtti->size = (int32_t)sizeof(TestWeakRef);
    weakRefRtti->refFieldOffsets = weakRefOffsets;

    softRefRtti->rt.flags = RTTI_REFERENCE_KIND_SOFT;
    softRefRtti->size = (int32_t)sizeof(TestQueuedRef);
    softRefRtti->refFieldOffsets = queuedRefOffsets;

    phantomRefRtti->rt.flags = RTTI_REFERENCE_KIND_PHANTOM;
    phantomRefRtti->size = (int32_t)sizeof(TestQueuedRef);
    phantomRefRtti->refFieldOffsets = queuedRefOffsets;

    // Large Reference subclass (> 2 * 256 KiB = 512 KiB) guaranteed to bypass
    // Medium Super-Region single-object eligibility (`<= 2 * regionSize`) and
    // land directly in `HELIX_REGION_HUMONGOUS_START`.
    humongousWeakRefRtti->rt.flags = RTTI_REFERENCE_KIND_WEAK;
    humongousWeakRefRtti->size = (int32_t)(528U * 1024U);
    humongousWeakRefRtti->refFieldOffsets = weakRefOffsets;

    suspendedStacksRtti->rt.flags =
        RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
    suspendedStacksRtti->size = (int32_t)sizeof(MockSuspendedStacks);
    suspendedStacksRtti->refFieldOffsets = commonSuspendedStacksRefOffsets;

    emptyObjRtti->size = (int32_t)sizeof(ObjectHeader);
    emptyObjRtti->refFieldOffsets = commonEmptyObjRefOffsets;

    charArrayRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_NONE;
    charArrayRtti->size = (int32_t)sizeof(ArrayHeader);

    rawPtrHolderRtti->size = (int32_t)sizeof(TestRawPtrHolder);
    rawPtrHolderRtti->refFieldOffsets = rawPtrHolderOffsets;
}

TestNode *allocNode(uint64_t id) {
    TestNode *n =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    n->magic = 0xCAFEBABE12345678ULL ^ id;
    n->id = id;
    for (int i = 0; i < 4; i++) {
        n->payload[i] = id * 31ULL + (uint64_t)i;
    }
    return n;
}

void verifyNode(const TestNode *n, uint64_t expectedId) {
    assert(n != NULL);
    if (n->id != expectedId) {
        uint32_t rIdx = HelixHeap_ContainsPtr(&helixHeap, n)
                            ? HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n)
                            : UINT32_MAX;
        int st = rIdx != UINT32_MAX
                     ? atomic_load(&helixHeap.regions[rIdx].state)
                     : -1;
        fprintf(stderr,
                "verifyNode MISMATCH: ptr=%p rIdx=%u state=%d gotId=%llu "
                "expectedId=%llu magic=0x%llx\n",
                (const void *)n, rIdx, st, (unsigned long long)n->id,
                (unsigned long long)expectedId, (unsigned long long)n->magic);
    }
    assert(n->id == expectedId);
    assert(n->magic == (0xCAFEBABE12345678ULL ^ expectedId));
    for (int i = 0; i < 4; i++) {
        assert(n->payload[i] == expectedId * 31ULL + (uint64_t)i);
    }
}

atomic_int weakCallbackCount = 0;
void testWeakCallback(void) { atomic_fetch_add(&weakCallbackCount, 1); }

NOINLINE NO_SANITIZE void scrubStackFrame(void) {
    // Overwrite 16 KiB of stack via volatile stores (conforming C11, zero
    // cast-away-volatile UB) so deep `-O0`/ASan/inlined slow-path frames leave
    // zero stale pointer residue below the test frame.
    volatile uint64_t zeroes[2048];
    for (size_t i = 0; i < 2048U; i++) {
        zeroes[i] = 0ULL;
    }
    (void)zeroes[0];
}

NOINLINE void test61ScrubStack(void) { scrubStackFrame(); }

atomic_uint_fast64_t mockVThreadTracerCalls = 0;

void mockVThreadStackTracer(void **fields, GC_ScanRangeFn *scan, void *ctx) {
    MockCapturedStack *cs = (MockCapturedStack *)fields[0];
    if (cs == NULL)
        return;
    atomic_fetch_add_explicit(&mockVThreadTracerCalls, 1ULL,
                              memory_order_relaxed);
    if (cs->skipScan)
        return;
    atomic_store(&cs->markedIn, scalanative_GC_mark_cycle());
    if (cs->emptyRange) {
        scan(ctx, &cs->words[0], &cs->words[0]);
        return;
    }
    scan(ctx, &cs->words[0], &cs->words[16]);
    if (cs->extraWords != NULL && cs->extraWordCount > 0U) {
        scan(ctx, &cs->extraWords[0], &cs->extraWords[cs->extraWordCount]);
    }
}

// Quiesce background Young/Old GC cycles (using the same gcCycleLock +
// seq_cst Dekker protocol as CollectOld) before a test thread directly
// inspects GC-internal arrays (`cardSnapshot`, `oldGroupDrainCards`, manual
// deferred reclaim).
void quiesceBgGcBegin(void) {
    while (!mutex_tryLock(&helixHeap.gcCycleLock)) {
        scalanative_GC_yield();
        thread_yield();
    }
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_seq_cst)) {
        scalanative_GC_yield();
        thread_yield();
    }
}

void quiesceBgGcEnd(void) {
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    HelixHeap_NotifyGcProgress(&helixHeap);
    mutex_unlock(&helixHeap.gcCycleLock);
}

bool startupLazyInvariantsVerified = false;

void verifyStartupLazyInvariantsImmediatelyAfterInit(void) {
    // Compile-time & runtime cache-line isolation invariants (PR #5792):
    assert(sizeof(HelixRegion) % 64 == 0);
    assert(offsetof(HelixHeap, regionLock) % HELIX_CACHE_LINE_SIZE == 0 ||
           offsetof(HelixHeap, heapCommittedBytes) % HELIX_CACHE_LINE_SIZE ==
               0);
    assert(offsetof(HelixHeap, gcCycleLock) % HELIX_CACHE_LINE_SIZE == 0);
    assert(offsetof(HelixHeap, youngWorkQueue) % HELIX_CACHE_LINE_SIZE == 0);
    assert(offsetof(HelixHeap, oldMarkQueue) % HELIX_CACHE_LINE_SIZE == 0);
    assert(offsetof(HelixHeap, satbQueue) % HELIX_CACHE_LINE_SIZE == 0);
    assert(offsetof(HelixHeap, youngWeakRefQueue) % HELIX_CACHE_LINE_SIZE == 0);
    assert(offsetof(HelixHeap, oldWeakRefQueue) % HELIX_CACHE_LINE_SIZE == 0);
    assert(offsetof(HelixHeap, youngPromotedBytes) % HELIX_CACHE_LINE_SIZE ==
           0);
    assert(offsetof(HelixHeap, taskCursor) % HELIX_CACHE_LINE_SIZE == 0);
    assert(((uintptr_t)&HelixSynchronizer_stopThreads) %
               HELIX_CACHE_LINE_SIZE ==
           0);

    // Immediately after scalanative_GC_init(), 0 background threads and 0
    // auxiliary GC tables should be spawned/mapped yet:
    assert(atomic_load(&helixHeap.totalWorkerCount) == 0);
    assert(!helixHeap.bgThreadStarted);
    assert(!atomic_load(&helixHeap.youngMetadataReady));
    assert(!atomic_load(&helixHeap.oldMetadataReady));
    assert(helixHeap.cardSnapshot == NULL);
    assert(helixHeap.oldDeltaCards == NULL);
    assert(helixHeap.liveBitmap.words == NULL);
    assert(helixHeap.crdt.entries == NULL);
    for (uint32_t g = 0; g < HELIX_MAX_GROUPS; g++) {
        assert(helixHeap.groupRSets[g].words == NULL);
    }
    // Small 32 MB / 256 KB-region test heap must keep THP disabled to avoid
    // 2 MiB RSS bloat on compact/embedded heaps.
    assert(!helixHeap.thpEnabled);
    // Directly exercise the THP policy & 2 MiB metadata alignment/prefix-only
    // geometry helpers across enabled/disabled, sub-2 MiB, exact-2 MiB,
    // non-multiple (3 MiB tail exclusion), and size overflow cases.
    {
        size_t r = 0U, a = 0U, thp = 0U;
        assert(HelixHeap_ResolveThpMapping(1048576U, 4096U, 4096U, true, &r, &a,
                                           &thp));
        assert(r == 1048576U && a == 4096U && thp == 0U);

        assert(HelixHeap_ResolveThpMapping(2097152U, 4096U, 4096U, true, &r, &a,
                                           &thp));
        assert(r == HELIX_THP_PAGE_SIZE && a == HELIX_THP_PAGE_SIZE &&
               thp == HELIX_THP_PAGE_SIZE);

        assert(HelixHeap_ResolveThpMapping(3145728U, 4096U, 4096U, true, &r, &a,
                                           &thp));
        assert(r == 3145728U && a == HELIX_THP_PAGE_SIZE &&
               thp == HELIX_THP_PAGE_SIZE);

        assert(HelixHeap_ResolveThpMapping(3145728U, 4096U, 4096U, false, &r,
                                           &a, &thp));
        assert(r == 3145728U && a == 4096U && thp == 0U);

        assert(!HelixHeap_ResolveThpMapping(SIZE_MAX, 4096U, 4096U, true, &r,
                                            &a, &thp));

        assert(!HelixHeap_ShouldEnableThp(32ULL << 20, 2ULL << 20, 1L));
        assert(!HelixHeap_ShouldEnableThp(128ULL << 20, 1ULL << 20, 1L));
        assert(!HelixHeap_ShouldEnableThp(128ULL << 20, 2ULL << 20, 0L));
#if defined(__linux__) && defined(MADV_HUGEPAGE)
        assert(HelixHeap_ShouldEnableThp(64ULL << 20, 2ULL << 20, 1L));
        assert(HelixHeap_ShouldEnableThp(128ULL << 20, 2ULL << 20, 1L));
#else
        assert(!HelixHeap_ShouldEnableThp(128ULL << 20, 2ULL << 20, 1L));
#endif
        const char *madv = "always defer defer+madvise [madvise] never\n";
        const char *alw = "[always] defer defer+madvise madvise never\n";
        const char *dm = "always defer [defer+madvise] madvise never\n";
        const char *def = "always [defer] defer+madvise madvise never\n";
        const char *nev = "always defer defer+madvise madvise [never]\n";
        assert(HelixHeap_LinuxThpDefragIsSync(madv, strlen(madv)));
        assert(HelixHeap_LinuxThpDefragIsSync(alw, strlen(alw)));
        assert(HelixHeap_LinuxThpDefragIsSync(dm, strlen(dm)));
        assert(!HelixHeap_LinuxThpDefragIsSync(def, strlen(def)));
        assert(!HelixHeap_LinuxThpDefragIsSync(nev, strlen(nev)));
        assert(!HelixHeap_LinuxThpDefragIsSync(NULL, 0U));
        assert(!HelixHeap_LinuxThpDefragIsSync("[madvise", 8U));
    }
    // Verify L1 read-only Init-Group filter bitmap construction
    // (`HelixRoots_BuildReadOnlyOldGroupBits`): skips empty groups, includes
    // unpinned Group-g singletons + 4x Super-Region spans + RAW_PTR regions,
    // and excludes other groups and already-pinned regions.
    {
        HelixHeap fakeHeap;
        memset(&fakeHeap, 0, sizeof(fakeHeap));
        HelixRegion regs[16];
        memset(regs, 0, sizeof(regs));
        atomic_uint_fast64_t rawBmp[1];
        atomic_uint_fast64_t oldBmp[1];
        atomic_init(&rawBmp[0], 0ULL);
        atomic_init(&oldBmp[0], 0ULL);
        fakeHeap.regions = regs;
        fakeHeap.rawPtrRegionBitmap = rawBmp;
        fakeHeap.oldRegionBitmap = oldBmp;

        for (uint32_t i = 0U; i < 16U; i++) {
            atomic_init(&regs[i].state, HELIX_REGION_FREE);
            atomic_init(&regs[i].groupId, -1);
            atomic_init(&regs[i].cyclePinned, HELIX_CYCLE_PIN_NONE);
            atomic_init(&regs[i].permanentPinCount, 0U);
            atomic_init(&regs[i].transientPinCount, 0U);
            atomic_init(&regs[i].regionFlags, 0U);
        }
        uint64_t bits[1] = {UINT64_MAX};
        assert(!HelixRoots_BuildReadOnlyOldGroupBits(&fakeHeap, 16U, 0, bits));
        assert(bits[0] == 0ULL);

        // Region 1: unpinned Old in group 0
        atomic_store(&regs[1].state, HELIX_REGION_OLD);
        atomic_store(&regs[1].groupId, 0);
        // Region 2: pinned Old in group 0 (must be excluded)
        atomic_store(&regs[2].state, HELIX_REGION_OLD);
        atomic_store(&regs[2].groupId, 0);
        atomic_store(&regs[2].permanentPinCount, 1U);
        // Region 3: unpinned Old in group 1 (must be excluded for group 0)
        atomic_store(&regs[3].state, HELIX_REGION_OLD);
        atomic_store(&regs[3].groupId, 1);
        // Regions 4..7: 4x Super-Region in group 0 (groupPlan lists head=4)
        for (uint32_t k = 0U; k < 4U; k++) {
            atomic_store(&regs[4U + k].state, HELIX_REGION_OLD);
            atomic_store(&regs[4U + k].groupId, 0);
            atomic_store(&regs[4U + k].regionFlags,
                         k == 0U ? HELIX_REGION_FLAG_SUPER_HEAD
                                 : HELIX_REGION_FLAG_SUPER_CONT);
        }
        regs[4].humongousSpan = 4U;
        // Region 10: active RAW_PTR region (must always be included)
        atomic_store(&regs[10].state, HELIX_REGION_OLD);
        atomic_store(&regs[10].regionFlags, HELIX_REGION_FLAG_RAW_PTR);
        atomic_store(&rawBmp[0], (1ULL << 10U));
        atomic_store(&oldBmp[0], (1ULL << 1U) | (1ULL << 2U) | (1ULL << 3U) |
                                     (0xFULL << 4U) | (1ULL << 10U));

        uint32_t grp0Ids[2] = {1U, 4U};
        fakeHeap.groupPlan.groupCount = 1U;
        fakeHeap.groupPlan.groups[0].regionIds = grp0Ids;
        fakeHeap.groupPlan.groups[0].count = 2U;

        assert(HelixRoots_BuildReadOnlyOldGroupBits(&fakeHeap, 16U, 0, bits));
        uint64_t expected = (1ULL << 1U) | (0xFULL << 4U) | (1ULL << 10U);
        assert(bits[0] == expected);
        (void)expected;

        // Fallback when groupPlan is empty scans oldRegionBitmap accurately.
        fakeHeap.groupPlan.groupCount = 0U;
        assert(HelixRoots_BuildReadOnlyOldGroupBits(&fakeHeap, 16U, 1, bits));
        assert(bits[0] == ((1ULL << 3U) | (1ULL << 10U)));
    }
    // Verify CPU-affinity & fallback stripe selection plus 8/16 MiB pthread
    // stack stride spread for evacCopierStripes (guards against 1-2 stripe
    // hash collapse on Linux default 8 MiB thread stacks).
    {
        assert(HelixHeap_SelectStripe(3, 0x123400ULL, 1U) == 0U);
        assert(HelixHeap_SelectStripe(0, 0x123400ULL, 4U) == 0U);
        assert(HelixHeap_SelectStripe(1, 0x123400ULL, 4U) == 1U);
        assert(HelixHeap_SelectStripe(2, 0x123400ULL, 4U) == 2U);
        assert(HelixHeap_SelectStripe(3, 0x123400ULL, 4U) == 3U);
        assert(HelixHeap_SelectStripe(6, 0x123400ULL, 4U) == 2U);
        assert(HelixHeap_SelectStripe(7, 0x123400ULL, 2U) == 1U);
        assert(HelixHeap_SelectStripe(5, 0x123400ULL, 3U) == 2U);

        uint32_t seenMask = 0U;
        for (uintptr_t k = 0; k < 256U; k++) {
            uint32_t s = HelixHeap_SelectStripe(
                -1, 0x600000100000ULL + k * 256U, HELIX_ACTIVE_REGION_STRIPES);
            assert(s < HELIX_ACTIVE_REGION_STRIPES);
            seenMask |= (1U << s);
        }
        assert(seenMask == ((1U << HELIX_ACTIVE_REGION_STRIPES) - 1U));

        // Deterministic golden spread check: legacy `((sp>>12)^(sp>>18))&63`
        // collapsed 16 threads onto 2 stripes (8 MiB) and 1 stripe (16 MiB);
        // the golden-ratio mix hits all 16 distinct stripes for these strides.
        const uintptr_t strides[3] = {512ULL << 10, 8ULL << 20, 16ULL << 20};
        for (size_t si = 0; si < 3U; si++) {
            uint64_t evacMask = 0ULL;
            for (uintptr_t k = 0; k < 16U; k++) {
                uint32_t idx = HelixHeap_SelectEvacStripe(0x7f1234567000ULL +
                                                          k * strides[si]);
                assert(idx < HELIX_EVAC_COPIER_STRIPES);
                evacMask |= (1ULL << idx);
            }
#if UINTPTR_MAX == UINT64_MAX
            assert(__builtin_popcountll(evacMask) == 16);
#else
            assert(__builtin_popcountll(evacMask) >= 14);
#endif
        }

        errno = ENOENT;
        int cpu = HelixHeap_CurrentCpuId();
        assert(errno == ENOENT);
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
        if (sched_getcpu() >= 0) {
            assert(cpu >= 0);
        }
#else
        assert(cpu == -1);
#endif
    }
#ifdef __linux__
    // On Linux 5.17+ kernels with CONFIG_ANON_VMA_NAME (probed independently
    // so a broken helixTagAnonVma cannot make this check vacuous), verify
    // PR_SET_VMA_ANON_NAME tagged Helix's anonymous mappings in
    // /proc/self/maps.
    {
        long pgRaw = sysconf(_SC_PAGESIZE);
        size_t pg = pgRaw > 0 ? (size_t)pgRaw : 4096U;
        void *probe = mmap(NULL, pg, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        bool kernelSupportsAnonVmaName = false;
        if (probe != MAP_FAILED) {
            const char *probeName = "helix-probe";
            kernelSupportsAnonVmaName =
                (prctl(PR_SET_VMA, (unsigned long)PR_SET_VMA_ANON_NAME,
                       (unsigned long)(uintptr_t)probe, (unsigned long)pg,
                       (unsigned long)(uintptr_t)probeName) == 0);
            (void)munmap(probe, pg);
        }
        if (kernelSupportsAnonVmaName) {
            FILE *maps = fopen("/proc/self/maps", "r");
            assert(maps != NULL);
            bool sawHeap = false;
            bool sawRegions = false;
            bool sawCards = false;
            bool sawAllocBm = false;
            char line[512];
            while (fgets(line, sizeof(line), maps) != NULL) {
                if (strstr(line, "[anon:helix-heap]") != NULL)
                    sawHeap = true;
                if (strstr(line, "[anon:helix-regions]") != NULL)
                    sawRegions = true;
                if (strstr(line, "[anon:helix-card-table]") != NULL)
                    sawCards = true;
                if (strstr(line, "[anon:helix-alloc-bitmap]") != NULL)
                    sawAllocBm = true;
            }
            fclose(maps);
            assert(sawHeap);
            assert(sawRegions);
            assert(sawCards);
            assert(sawAllocBm);
        }
    }
#endif
    // Emergency OOM reserve region must be pre-reserved at startup:
    assert(atomic_load(&helixHeap.emergencyRegionId) != UINT32_MAX);
    assert(!atomic_load(&helixHeap.emergencyClaimed));
    startupLazyInvariantsVerified = true;
}

NOINLINE void dirtyAndDiscardLifecycles(void) {
    // Lifecycle 1: dirty 120KB across TLAB slices with 0xCD pattern.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int i = 0; i < 15; i++) {
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 8000, 1);
        uint8_t *bytes = (uint8_t *)(arr + 1);
        for (int b = 0; b < 8000; b++) {
            assert(bytes[b] == 0);
            bytes[b] = 0xCD;
        }
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    // Lifecycle 2: dirty only 24KB in recycled region, then collect so
    // monotonic dirtyLimit must still preserve the 120KB dirty high-water mark!
    for (int i = 0; i < 3; i++) {
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 8000, 1);
        uint8_t *bytes = (uint8_t *)(arr + 1);
        for (int b = 0; b < 8000; b++) {
            assert(bytes[b] == 0);
            bytes[b] = 0xAB;
        }
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    // Exercise background physical page decay across 3 cycles.
    HelixHeap_DecayFreeRegions(&helixHeap);
    HelixHeap_DecayFreeRegions(&helixHeap);
    HelixHeap_DecayFreeRegions(&helixHeap);

    // Lifecycle 3: allocate 160KB of fresh ByteArrays + Humongous ByteArray
    // and assert 100% zeroed memory everywhere.
    for (int i = 0; i < 20; i++) {
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 8000, 1);
        uint8_t *bytes = (uint8_t *)(arr + 1);
        for (int b = 0; b < 8000; b++) {
            assert(bytes[b] == 0);
            bytes[b] = 0x5A;
        }
    }
    ArrayHeader *hum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 300000, 1);
    uint8_t *hbytes = (uint8_t *)(hum + 1);
    for (int b = 0; b < 300000; b++) {
        assert(hbytes[b] == 0);
        hbytes[b] = 0x77;
    }
}
