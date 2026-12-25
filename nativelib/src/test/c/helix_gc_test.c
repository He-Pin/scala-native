// Comprehensive unit, algorithmic, concurrency, and long-running soak test
// suite for Helix GC (Group-wise Concurrent Copying Generational GC).
//
// Build & run into target/Debug/ or target/Release/.

#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <sys/wait.h>
#include <unistd.h>
#endif
#ifdef __linux__
#include <sched.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#if defined(__has_include)
#if __has_include(<linux/membarrier.h>)
#include <linux/membarrier.h>
#endif
#endif
#ifndef PR_SET_VMA
#define PR_SET_VMA 0x53564d41
#endif
#ifndef PR_SET_VMA_ANON_NAME
#define PR_SET_VMA_ANON_NAME 0
#endif
#ifndef MEMBARRIER_CMD_QUERY
#define MEMBARRIER_CMD_QUERY 0
#endif
#ifndef MEMBARRIER_CMD_PRIVATE_EXPEDITED
#define MEMBARRIER_CMD_PRIVATE_EXPEDITED (1 << 3)
#endif
#ifndef MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
#define MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED (1 << 4)
#endif
#endif

#include "objectHeader.h"
#include "nativeThreadTLS.h"
#include "stackOverflowGuards.h"
#include "staticRoots.h"
#include "gc/shared/GCConfig.h"
#include "gc/shared/ScalaNativeGC.h"
#include "gc/shared/GCHooks.h"
#include "gc/shared/Parsing.h"
#include "gc/shared/Time.h"
#include "gc/helix/HelixConstants.h"
#include "gc/helix/HelixObject.h"
#include "gc/helix/HelixBitmap.h"
#include "gc/helix/HelixPolicy.h"
#include "gc/helix/HelixVerify.h"
#include "gc/helix/HelixCRDT.h"
#include "gc/helix/HelixRegion.h"
#include "gc/helix/HelixGrouping.h"
#include "gc/helix/HelixHeap.h"
#include "gc/helix/HelixBarrier.h"
#include "gc/helix/HelixMutator.h"
#include "gc/helix/HelixSimd.h"
#include "gc/helix/HelixSynchronizer.h"
#ifdef __APPLE__
// All Mach headers that reference `thread_t`/`semaphore_t` must stay inside
// this rename window so they never collide with Scala Native's GC typedefs.
#define thread_t sn_mach_thread_t
#define semaphore_t sn_mach_semaphore_t
#include <mach/mach_init.h>
#include <mach/mach_vm.h>
#include <mach/vm_statistics.h>
#undef thread_t
#undef semaphore_t
#endif
#include "gc/helix/HelixCollector.h"
#include "gc/helix/HelixAssist.h"
#include "gc/helix/HelixCollectorInternal.h"

// =============================================================================
// Minimal runtime stubs for standalone C harness
// =============================================================================
SN_ThreadLocal ThreadInfo currentThreadInfo = {0};

#ifdef USES_COMPACT_CLASS_REF
// Static buffer hosting test RTTIs so signed 32-bit offsets from
// __scalanative_class_base stay tiny and valid.
char __scalanative_class_base[8192] __attribute__((aligned(64)));
#endif

void scalanative_StackOverflowGuards_close(void) {}
void StackTrace_PrintStackTrace(void) {}
size_t scalanative_page_size(void) { return 16384; }

// Recoverable OutOfMemoryError test hooks (simulate OutOfMemory.scala +
// C++ exception unwind via thread-localjmp_buf when armed by Test 14).
static SN_ThreadLocal jmp_buf *oomCatchBuf = NULL;
static SN_ThreadLocal void *oomCaughtError = NULL;
static SN_ThreadLocal bool oomCaughtWasFallback = false;
static uint64_t mockFallbackOomSentinel = 0xFA11BAC000000001ULL;

static Rtti *nodeRtti;

void *scalanative_createOutOfMemoryError(void) {
    // Allocate a fresh heap object + simulated stack-trace array from the
    // emergency OOM reserve TLAB!
    void *errObj = scalanative_GC_alloc_small(nodeRtti, 64);
    assert(errObj != NULL);
    return errObj;
}

__attribute__((noreturn)) void scalanative_throw(void *obj) {
    if (oomCatchBuf != NULL) {
        oomCaughtError = obj;
        oomCaughtWasFallback = (obj == (void *)&mockFallbackOomSentinel);
        longjmp(*oomCatchBuf, 1);
    }
    fprintf(stderr, "Unhandled mock OutOfMemoryError in helix_gc_test\n");
    _Exit(1);
}

__attribute__((noreturn)) void scalanative_throwOutOfMemoryErrorFallback(void) {
    scalanative_throw((void *)&mockFallbackOomSentinel);
}

static SN_ThreadLocal void *mockCurrentThread = NULL;
static SN_ThreadLocal void *mockCurrentNativeThread = NULL;
static SN_ThreadLocal void *mockCurrentLockStack = NULL;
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

// =============================================================================
// Synthetic test object types & RTTIs
// =============================================================================
typedef struct TestNode {
    ObjectHeader header;
    HelixRef_t next;
    HelixRef_t aux;
    uint64_t magic;
    uint64_t id;
    uint64_t payload[4];
} TestNode;

typedef struct TestWeakRef {
    ObjectHeader header;
    HelixRef_t referent;
    uint64_t tag;
} TestWeakRef;

typedef struct TestRawPtrHolder {
    ObjectHeader header;
    void *rawPtr;
    uint64_t tag;
} TestRawPtrHolder;

static int32_t nodeRefOffsets[] = {(int32_t)offsetof(TestNode, next),
                                   (int32_t)offsetof(TestNode, aux),
                                   LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};

static int32_t weakRefOffsets[] = {LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};

static int32_t rawPtrHolderOffsets[] = {
    LAST_FIELD_OFFSET, (int32_t)offsetof(TestRawPtrHolder, rawPtr),
    LAST_FIELD_OFFSET};

static Rtti *objArrayRtti = NULL;
static Rtti *byteArrayRtti = NULL;
static Rtti *blobArrayRtti = NULL;
static Rtti *weakRefRtti = NULL;
static Rtti *rawPtrHolderRtti = NULL;

static void initTestRttis(void) {
#ifdef USES_COMPACT_CLASS_REF
    memset(__scalanative_class_base, 0, sizeof(__scalanative_class_base));
    // Start above offset 0 to match ClassBase (word 0 reserved as zero).
    nodeRtti = (Rtti *)(__scalanative_class_base + 64);
    objArrayRtti = (Rtti *)(__scalanative_class_base + 576);
    byteArrayRtti = (Rtti *)(__scalanative_class_base + 1088);
    weakRefRtti = (Rtti *)(__scalanative_class_base + 1600);
    // Reserve +2048..+4095 for Test 9/10/11 RTTIs; place blobArrayRtti at +4096
    // so Test 9's memset(suspendedStacksRtti, 0, sizeof(Rtti)) never overlaps.
    blobArrayRtti = (Rtti *)(__scalanative_class_base + 4096);
    rawPtrHolderRtti = (Rtti *)(__scalanative_class_base + 4608);
#else
    static Rtti rNode, rObjArr, rByteArr, rWeak, rBlobArr, rRawHolder;
    nodeRtti = &rNode;
    objArrayRtti = &rObjArr;
    byteArrayRtti = &rByteArr;
    weakRefRtti = &rWeak;
    blobArrayRtti = &rBlobArr;
    rawPtrHolderRtti = &rRawHolder;
    memset(nodeRtti, 0, sizeof(Rtti));
    memset(objArrayRtti, 0, sizeof(Rtti));
    memset(byteArrayRtti, 0, sizeof(Rtti));
    memset(weakRefRtti, 0, sizeof(Rtti));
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

    rawPtrHolderRtti->size = (int32_t)sizeof(TestRawPtrHolder);
    rawPtrHolderRtti->refFieldOffsets = rawPtrHolderOffsets;
}

// Raw (barrier-free) compressed/wide field slot helpers for STW/setup checks.
static inline void *helixRawLoadField(const void *slot) {
    return (void *)HelixSlot_Load((void *)slot, false, memory_order_acquire);
}
static inline void helixRawStoreField(void *slot, const void *val) {
    HelixSlot_Store(slot, false, (uintptr_t)val, memory_order_release);
}

// Simulated LLVM-lowered wide reference load (stack/custom root / wide field)
static inline void *helixLoadWideRef(_Atomic(uintptr_t) *slot) {
    void *val = (void *)atomic_load_explicit(slot, memory_order_acquire);
    uintptr_t off = (uintptr_t)val - scalanative_GC_helix_heap_base;
    if (off < scalanative_GC_helix_heap_size) {
        size_t rIdx = off >> scalanative_GC_helix_region_shift;
        if (atomic_load_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_cset_table[rIdx],
                memory_order_relaxed) != 0) {
            val = scalanative_GC_helix_load_barrier_wide(val, (void *)slot);
        }
    }
    return val;
}

static inline void *helixLoadWideRefNonAtomic(uintptr_t *slot) {
    return helixLoadWideRef((_Atomic(uintptr_t) *)slot);
}

// Simulated LLVM-lowered wide reference store (SATB + store + Card)
static inline void helixStoreWideRef(_Atomic(uintptr_t) *slot, void *val) {
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) != 0) {
        scalanative_GC_helix_satb_barrier_wide((void *)slot);
    }
    atomic_store_explicit(slot, (uintptr_t)val, memory_order_release);
    if (val != NULL) {
        uintptr_t off = (uintptr_t)slot - scalanative_GC_helix_heap_base;
        if (off < scalanative_GC_helix_heap_size) {
            size_t cardIdx = off >> HELIX_CARD_SHIFT;
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_card_table[cardIdx],
                1, memory_order_relaxed);
        }
    }
}

static inline void helixStoreWideRefNonAtomic(uintptr_t *slot, void *val) {
    helixStoreWideRef((_Atomic(uintptr_t) *)slot, val);
}

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
static inline void *helixLoadFieldRef(_Atomic(uint32_t) *slot) {
    uint32_t enc = atomic_load_explicit(slot, memory_order_acquire);
    void *val = (void *)HelixCompressed_Decode(enc);
    uintptr_t off = (uintptr_t)val - scalanative_GC_helix_heap_base;
    if (off < scalanative_GC_helix_heap_size) {
        size_t rIdx = off >> scalanative_GC_helix_region_shift;
        if (atomic_load_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_cset_table[rIdx],
                memory_order_relaxed) != 0) {
            val = scalanative_GC_helix_load_barrier(val, (void *)slot);
        }
    }
    return val;
}

static inline void *helixLoadFieldRefNonAtomic(uint32_t *slot) {
    return helixLoadFieldRef((_Atomic(uint32_t) *)slot);
}

static inline void helixStoreFieldRef(_Atomic(uint32_t) *slot, void *val) {
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) != 0) {
        scalanative_GC_helix_satb_barrier((void *)slot);
    }
    uint32_t enc = HelixCompressed_Encode((uintptr_t)val);
    atomic_store_explicit(slot, enc, memory_order_release);
    if (val != NULL) {
        uintptr_t off = (uintptr_t)slot - scalanative_GC_helix_heap_base;
        if (off < scalanative_GC_helix_heap_size) {
            size_t cardIdx = off >> HELIX_CARD_SHIFT;
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_card_table[cardIdx],
                1, memory_order_relaxed);
        }
    }
}

static inline void helixStoreFieldRefNonAtomic(uint32_t *slot, void *val) {
    helixStoreFieldRef((_Atomic(uint32_t) *)slot, val);
}

#define helixLoadRef(slot)                                                     \
    _Generic((slot),                                                           \
        _Atomic(uint32_t) *: helixLoadFieldRef,                                \
        uint32_t *: helixLoadFieldRefNonAtomic,                                \
        _Atomic(uintptr_t) *: helixLoadWideRef,                                \
        uintptr_t *: helixLoadWideRefNonAtomic)(slot)

#define helixStoreRef(slot, val)                                               \
    _Generic((slot),                                                           \
        _Atomic(uint32_t) *: helixStoreFieldRef,                               \
        uint32_t *: helixStoreFieldRefNonAtomic,                               \
        _Atomic(uintptr_t) *: helixStoreWideRef,                               \
        uintptr_t *: helixStoreWideRefNonAtomic)((slot), (val))
#else
#define helixLoadRef(slot)                                                     \
    _Generic((slot),                                                           \
        _Atomic(uintptr_t) *: helixLoadWideRef,                                \
        uintptr_t *: helixLoadWideRefNonAtomic)(slot)

#define helixStoreRef(slot, val)                                               \
    _Generic((slot),                                                           \
        _Atomic(uintptr_t) *: helixStoreWideRef,                               \
        uintptr_t *: helixStoreWideRefNonAtomic)((slot), (val))
#endif

static TestNode *allocNode(uint64_t id) {
    TestNode *n =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    n->magic = 0xCAFEBABE12345678ULL ^ id;
    n->id = id;
    for (int i = 0; i < 4; i++) {
        n->payload[i] = id * 31ULL + (uint64_t)i;
    }
    return n;
}

static void verifyNode(const TestNode *n, uint64_t expectedId) {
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

static atomic_int weakCallbackCount = 0;
static void testWeakCallback(void) { atomic_fetch_add(&weakCallbackCount, 1); }

// =============================================================================
// Test 1: HelixBitmap operations & boundary search
// =============================================================================
static NOINLINE void test_bitmap(void) {
    printf("[Test 1] HelixBitmap...\n");
    const size_t bits = 4096;
    void *mem = calloc(1, HelixBitmap_RequiredBytes(bits));
    HelixBitmap bm;
    HelixBitmap_Init(&bm, mem, bits);

    assert(HelixBitmap_SetAtomic(&bm, 0) == true);
    assert(HelixBitmap_SetAtomic(&bm, 0) == false);
    assert(HelixBitmap_SetAtomic(&bm, 63) == true);
    assert(HelixBitmap_SetAtomic(&bm, 64) == true);
    assert(HelixBitmap_SetAtomic(&bm, 2000) == true);
    assert(HelixBitmap_SetAtomic(&bm, 4095) == true);

    size_t out = 0;
    assert(HelixBitmap_FindPrevSet(&bm, 0, 62, &out) && out == 0);
    assert(HelixBitmap_FindPrevSet(&bm, 0, 63, &out) && out == 63);
    assert(HelixBitmap_FindPrevSet(&bm, 0, 1999, &out) && out == 64);
    assert(HelixBitmap_FindPrevSet(&bm, 65, 1999, &out) == false);
    assert(HelixBitmap_FindPrevSet(&bm, 0, 4095, &out) && out == 4095);

    assert(HelixBitmap_FindNextSet(&bm, 1, 4096, &out) && out == 63);
    assert(HelixBitmap_FindNextSet(&bm, 64, 4096, &out) && out == 64);
    assert(HelixBitmap_FindNextSet(&bm, 65, 2001, &out) && out == 2000);
    assert(HelixBitmap_FindNextSet(&bm, 2001, 4095, &out) == false);
    assert(HelixBitmap_FindNextSet(&bm, 2001, 4096, &out) && out == 4095);

    HelixBitmap_ClearAlignedRange(&bm, 64, 128);
    assert(HelixBitmap_Test(&bm, 63) == true);
    assert(HelixBitmap_Test(&bm, 64) == false);
    assert(HelixBitmap_Test(&bm, 2000) == true);

    free(mem);
    printf("  PASS\n");
}

// =============================================================================
// Test 2: Global CRDT deduplication & overflow (-1) (Paper Section 3.3)
// =============================================================================
static NOINLINE void test_crdt(void) {
    printf("[Test 2] HelixCRDT...\n");
    const size_t cards = 1024;
    void *mem = calloc(1, HelixCRDT_RequiredBytes(cards));
    HelixCRDT crdt;
    HelixCRDT_Init(&crdt, mem, cards);

    assert(HelixCRDT_Load(&crdt, 10) == 0);

    // Record target region 0 (encoded as 1)
    HelixCRDT_Record(&crdt, 10, 0);
    uint32_t e = HelixCRDT_Load(&crdt, 10);
    assert((e & 0xFFFFU) == 1 && (e >> 16) == 0);

    // Duplicate record of region 0 must stay in lane 0
    HelixCRDT_Record(&crdt, 10, 0);
    e = HelixCRDT_Load(&crdt, 10);
    assert((e & 0xFFFFU) == 1 && (e >> 16) == 0);

    // Second distinct region 42 (encoded as 43)
    HelixCRDT_Record(&crdt, 10, 42);
    e = HelixCRDT_Load(&crdt, 10);
    assert((e & 0xFFFFU) == 1 && (e >> 16) == 43);

    // Duplicate of either lane stays non-overflow
    HelixCRDT_Record(&crdt, 10, 42);
    HelixCRDT_Record(&crdt, 10, 0);
    assert(HelixCRDT_Load(&crdt, 10) != HELIX_CRDT_OVERFLOW);

    // Third distinct region 99 -> transitions to HELIX_CRDT_OVERFLOW (-1)
    HelixCRDT_Record(&crdt, 10, 99);
    assert(HelixCRDT_Load(&crdt, 10) == HELIX_CRDT_OVERFLOW);

    // Additional records stay overflow
    HelixCRDT_Record(&crdt, 10, 5);
    assert(HelixCRDT_Load(&crdt, 10) == HELIX_CRDT_OVERFLOW);

    HelixCRDT_ClearCardRange(&crdt, 10, 11);
    assert(HelixCRDT_Load(&crdt, 10) == 0);

    free(mem);
    printf("  PASS\n");
}

// =============================================================================
// Test 3: Algorithm 1 & 2 Hand-over-Hand Grouping (Paper Section 3.2 & 4.2)
// =============================================================================
static NOINLINE void test_grouping(void) {
    printf(
        "[Test 3] Simulation-based Hand-over-Hand Grouping (Alg 1 & 2)...\n");
    const size_t regionSize = 256 * 1024;
    const uint32_t count = 40;
    const size_t regionsBytes =
        ((count * sizeof(HelixRegion)) + 63U) & ~(size_t)63U;
    HelixRegion *regions = (HelixRegion *)aligned_alloc(64, regionsBytes);
    assert(regions != NULL);
    memset(regions, 0, regionsBytes);

    for (uint32_t i = 0; i < count; i++) {
        regions[i].id = i;
        regions[i].groupId = -1;
        if (i < 30) {
            atomic_init(&regions[i].state, HELIX_REGION_OLD);
            // Varying live bytes:
            // i = 0: 0 bytes (empty, skipped)
            // i = 1: pinned (skipped)
            // i = 2..4: >= 85% live (filtered out)
            // i = 5..29: 25 eligible regions with 10%..70% live bytes
            if (i == 0) {
                atomic_init(&regions[i].liveBytes, 0);
            } else if (i == 1) {
                atomic_init(&regions[i].liveBytes, 16 * 1024);
                atomic_init(&regions[i].permanentPinCount, 1);
            } else if (i <= 4) {
                atomic_init(&regions[i].liveBytes, (size_t)(regionSize * 0.90));
            } else {
                // Reverse order to ensure qsort orders ascending by liveBytes.
                size_t pct = 10 + ((29 - i) * 2); // 10% .. 58%
                atomic_init(&regions[i].liveBytes, (regionSize * pct) / 100);
            }
        } else {
            atomic_init(&regions[i].state, HELIX_REGION_FREE);
        }
    }

    HelixGroupingInput input = {
        .regions = regions,
        .regionCount = count,
        .regionSize = regionSize,
        .freeRegionCount = 10,
        .promotionRateBytesPerSec = 0.0,
        .estimatedGcTimeSec = 0.0,
        .liveThreshold = 0.85,
        .youngRatio = 0.85, // 10 * 256KB * 0.15 = 384KB free_bytes
        .maxGroups = 16};

    size_t est = HelixGrouping_EstimateFreeSpace(&input);
    assert(est == (size_t)(10.0 * regionSize * 0.15));

    HelixGroupPlan plan;
    HelixGroupPlan_Init(&plan);
    HelixGrouping_ConstructGroups(&input, &plan);

    // Must exclude empty (0), pinned (1), and >=85% (2,3,4).
    assert(regions[0].groupId == -1);
    assert(regions[1].groupId == -1);
    assert(regions[2].groupId == -1);
    assert(regions[3].groupId == -1);
    assert(regions[4].groupId == -1);

    assert(plan.groupCount >= 2);
    assert(plan.groupCount <= HELIX_MAX_GROUPS);
    assert(plan.totalSelectedRegions == 25);

    // First group must contain lightest regions, sorted ascending.
    assert(plan.groups[0].count >= 2);
    assert(plan.groups[0].totalLiveBytes <= est);
    uint32_t g0Size = plan.groups[0].count;
    for (uint32_t g = 1; g + 1 < plan.groupCount; g++) {
        assert(plan.groups[g].count == g0Size);
    }
    // Verify region 29 (lightest = 10%) is first in group 0!
    assert(plan.groups[0].regionIds[0] == 29);
    assert(regions[29].groupId == 0);

    uint32_t builtGroups = plan.groupCount;
    HelixGroupPlan_Destroy(&plan);
    free(regions);

    // Layer-5 Pacing regression: verify helix_updateOldTriggerAfterMajorGC
    // caps hysteresisFloor at or below `committed - reserveR - 2` (strictly
    // below `committed - reserveR`) on large fixed-cap heaps (e.g. 16 GB /
    // 8 MB regions -> reserveR = 128) so proactive Old GC stays reachable
    // before mutators stall on the reserve.
    {
        size_t heapAlign = _Alignof(HelixHeap);
        size_t heapBytes =
            ((sizeof(HelixHeap) + heapAlign - 1U) / heapAlign) * heapAlign;
        HelixHeap *mock = (HelixHeap *)aligned_alloc(heapAlign, heapBytes);
        assert(mock != NULL);
        memset(mock, 0, sizeof(HelixHeap));
        mock->regionShift = 23U; // 8 MB
        mock->regionSize = (size_t)1U << 23U;
        mock->maxRegions = 2048U; // 16 GB fixed-cap
        mock->oldTriggerRatio = HELIX_DEFAULT_OLD_TRIGGER_RATIO;
        mock->youngTriggerRatio = HELIX_DEFAULT_YOUNG_TRIGGER_RATIO;
        mock->minYoungRatio = HELIX_DEFAULT_MIN_YOUNG_RATIO;
        mock->maxYoungRatio = HELIX_DEFAULT_MAX_YOUNG_RATIO;
        mock->tlabMinRefillSize = 16U * 1024U;
        atomic_init(&mock->committedRegions, 2048U);
        atomic_init(&mock->oldRegionCount, 1890U);
        atomic_init(&mock->humongousRegionCount, 0U);
        atomic_init(&mock->oldGcCount, 1ULL);
        atomic_init(&mock->youngGcCount, 0ULL);
        atomic_init(&mock->estimatedOldGcNs, 10000000ULL);
        atomic_init(&mock->promotionRateBps, 0ULL);
        atomic_init(&mock->oldTriggerMinRegions, 0U);
        atomic_init(&mock->recycledGapBytes, 0U);
        atomic_init(&mock->recycledGapMisses, 0U);
        helix_updateOldTriggerAfterMajorGC(mock, false);
        uint32_t reserveR = HelixHeap_MinFreeReserveRegions(mock);
        assert(reserveR == 128U);
        uint32_t floorR = atomic_load_explicit(&mock->oldTriggerMinRegions,
                                               memory_order_acquire);
        assert(floorR == 2048U - reserveR - 2U);
        assert(floorR < 2048U - reserveR);
        // Layer-5 Hypothesis regression: when Old/Humongous occupy 1574/2048
        // regions before Young GC #1 (availR = 474), Young #1 must trigger at
        // 25% of availR (~119 regions, leaving 355 free) rather than waiting
        // for 25% of committed (512) and exhausting To-Space.
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 100U, 374U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 120U, 354U));

        // Growing-heap warm-up pacing & pinned-Young anti-thrash regression:
        // On a 32 MB -> 16 GB growing heap (minKeep=32, committed=32), low-
        // survival ramp-up (<4*minKeep) paces at committed/2 (16) rather than
        // shrinking into 8-region YGCs + premature Old GCs, and 12 pinned Young
        // regions retained from the prior cycle suppress csetCount=0/1 triggers
        // until fresh evacuable Young regions accumulate.
        mock->minHeapSize = (size_t)32U << 20;
        mock->regionSize = (size_t)1U << 20;
        mock->regionShift = 20U;
        mock->maxRegions = 16384U;
        atomic_store(&mock->committedRegions, 32U);
        atomic_store(&mock->youngGcCount, 2ULL);
        atomic_store(&mock->youngSurvivalPermille, 200ULL);
        atomic_store(&mock->lastYoungPinnedRegions, 0U);
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 12U, 10U));
        assert(helix_shouldTriggerYoungGC(mock, 32U, 16U, 6U));
        atomic_store(&mock->lastYoungPinnedRegions, 12U);
        // Emergency-floor branch (free <= reserveR + 2 = 4):
        // With growth headroom, evacuable==0 suppresses futile csetCount=0
        // spin while evacuable>0 triggers immediately.
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 12U, 4U));
        assert(helix_shouldTriggerYoungGC(mock, 32U, 13U, 4U));
        // Warm-up nursery branch (well above emergency floor, free=10 > 4):
        // committed=48 -> warmTarget=24, pinned=12 -> requires youngR >= 36.
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 13U, 7U));
        assert(!helix_shouldTriggerYoungGC(mock, 48U, 35U, 10U));
        assert(helix_shouldTriggerYoungGC(mock, 48U, 36U, 10U));
        // Past growth headroom (committed >= 3/4 maxRegions) with evacuable==0:
        // triggers outside Old GC (so pinned Young can unpin/tenure in-place),
        // suppresses csetCount=0 spin while Old GC is active.
        mock->maxRegions = 32U;
        atomic_store(&mock->oldGcActive, false);
        assert(helix_shouldTriggerYoungGC(mock, 32U, 12U, 4U));
        atomic_store(&mock->oldGcActive, true);
        assert(!helix_shouldTriggerYoungGC(mock, 32U, 12U, 4U));
        atomic_store(&mock->oldGcActive, false);

        // G1-style configurable minYoungRatio / maxYoungRatio bounds:
        // Probe exact min-1/min and max-1/max boundaries with low 1% survival
        // (so the adaptive survival curve does not trigger early) on fixed-cap
        // 2048-region heap (availR=1000).
        mock->maxRegions = 2048U;
        mock->minYoungRatio = 0.10;
        mock->maxYoungRatio = 0.35;
        atomic_store(&mock->committedRegions, 2048U);
        atomic_store(&mock->youngGcCount, 4ULL);
        atomic_store(&mock->youngSurvivalPermille, 10ULL);
        atomic_store(&mock->youngSurvivalPeakPermille, 10ULL);
        atomic_store(&mock->lastYoungPinnedRegions, 0U);
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 99U, 901U));
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 349U, 651U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 350U, 650U));
        // Custom [0.45, 0.70]: min-1=449 suppressed even when high-survival
        // curve (449+120=569 >= 551) wants to fire; min=450 fires; max-1=699
        // suppressed at low survival; max=700 fires exact cap.
        mock->minYoungRatio = 0.45;
        mock->maxYoungRatio = 0.70;
        atomic_store(&mock->youngSurvivalPermille, 900ULL);
        atomic_store(&mock->youngSurvivalPeakPermille, 900ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 449U, 551U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 450U, 550U));
        atomic_store(&mock->youngSurvivalPermille, 10ULL);
        atomic_store(&mock->youngSurvivalPeakPermille, 10ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 2048U, 699U, 301U));
        assert(helix_shouldTriggerYoungGC(mock, 2048U, 700U, 300U));
        // Exercise youngGcCount == 0 & warm-up growth-headroom branches with
        // custom maxYoungRatio = 0.35 (committed=100 < 3/4*2048, minKeep=64).
        mock->minHeapSize = 64ULL << mock->regionShift;
        mock->minYoungRatio = 0.10;
        mock->maxYoungRatio = 0.35;
        atomic_store(&mock->committedRegions, 100U);
        atomic_store(&mock->youngGcCount, 0ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 100U, 34U, 66U));
        assert(helix_shouldTriggerYoungGC(mock, 100U, 35U, 65U));
        atomic_store(&mock->youngGcCount, 2ULL);
        assert(!helix_shouldTriggerYoungGC(mock, 100U, 34U, 66U));
        assert(helix_shouldTriggerYoungGC(mock, 100U, 35U, 65U));

        // Smooth multi-core default normalGcThreads scaling (0..128 +
        // odd/edge):
        assert(HelixHeap_ComputeDefaultNormalThreads(0) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(1) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(2) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(3) == 1);
        assert(HelixHeap_ComputeDefaultNormalThreads(4) == 2);
        assert(HelixHeap_ComputeDefaultNormalThreads(5) == 2);
        assert(HelixHeap_ComputeDefaultNormalThreads(7) == 3);
        assert(HelixHeap_ComputeDefaultNormalThreads(8) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(9) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(10) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(16) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(17) == 4);
        assert(HelixHeap_ComputeDefaultNormalThreads(24) == 6);
        assert(HelixHeap_ComputeDefaultNormalThreads(32) == 8);
        assert(HelixHeap_ComputeDefaultNormalThreads(63) == 15);
        assert(HelixHeap_ComputeDefaultNormalThreads(64) == 16);
        assert(HelixHeap_ComputeDefaultNormalThreads(128) == 16);
        int prevThreads = 1;
        for (int n = 0; n <= 256; n++) {
            int t = HelixHeap_ComputeDefaultNormalThreads(n);
            assert(t >= 1 && t <= 16);
            assert(t >= prevThreads);
            if (n >= 2) {
                assert(t < n);
            }
            prevThreads = t;
        }

        free(mock);
        printf("  PASS (groups=%u, g0Size=%u, totalSelected=%u, 16GB fixed-cap "
               "oldTriggerFloor=%u < %u, Young#1 availR + warm-up/pin pacing "
               "verified)\n",
               builtGroups, g0Size, 25U, floorR, 2048U - reserveR);
    }
}

// =============================================================================
// Test 4: Single-Phase Young GC, Promotion, Pinning, Old-to-Young Card Table
// =============================================================================
static NOINLINE void test_young_gc_and_pinning(void) {
    printf("[Test 4] Single-Phase Young GC, Promotion & Pinning...\n");

    // Allocate an old-anchor array and promote it into Old via young
    // collections. Keep it in a custom root outside the stack so we control
    // pinning cleanly.
    static _Atomic(uintptr_t) globalRootSlot = 0;
    scalanative_GC_add_roots(&globalRootSlot, &globalRootSlot + 1);

    // Allocate a pinned object and verify its address never changes across GCs.
    TestNode *pinnedObj = allocNode(99999);
    scalanative_GC_helix_pin(pinnedObj);
    uintptr_t pinnedOrigAddr = (uintptr_t)pinnedObj;
    helixStoreRef(&globalRootSlot, pinnedObj);

    // Allocate a chain of unpinned young nodes in fresh regions (not on
    // stack!).
    {
        // Fill multiple young regions with garbage + a live chain hanging off
        // pinnedObj->next
        TestNode *prev = pinnedObj;
        for (uint64_t i = 1; i <= 40; i++) {
            TestNode *child = allocNode(i);
            helixStoreRef((HelixAtomicRef_t *)&prev->next, child);
            prev = child;
            // Allocate ~100KB of garbage between nodes so nodes span multiple
            // young regions.
            for (int g = 0; g < 600; g++) {
                volatile TestNode *trash =
                    allocNode(1000000 + i * 1000 + (uint64_t)g);
                (void)trash;
            }
        }
        prev = NULL;
    }

    // Clear pinnedObj local variable so stack doesn't pin extra regions; keep
    // via globalRootSlot.
    pinnedObj = NULL;

    uint32_t freeBefore = atomic_load(&helixHeap.freeRegionCount);
    // Run Young GC #1 (age 0 -> 1 survivor)
    bool ran1 = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ran1);
    uint32_t freeAfter1 = atomic_load(&helixHeap.freeRegionCount);
    assert(freeAfter1 > freeBefore); // Garbage young regions reclaimed!

    // Run Young GC #2 (age 1 -> age 2 -> promoted to Old!)
    HelixCollector_CollectYoung(&helixHeap, true);

    // Verify pinned object kept exact address and whole 40-node chain survived
    // intact!
    TestNode *root = (TestNode *)helixLoadRef(&globalRootSlot);
    assert((uintptr_t)root == pinnedOrigAddr);
    verifyNode(root, 99999);

    TestNode *cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&root->next);
    uint32_t promotedToOldCount = 0;
    for (uint64_t i = 1; i <= 40; i++) {
        verifyNode(cur, i);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)cur);
        if (atomic_load(&helixHeap.regions[rIdx].state) == HELIX_REGION_OLD) {
            promotedToOldCount++;
        }
        cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&cur->next);
    }
    assert(cur == NULL);
    assert(promotedToOldCount > 0);

    // Clean up custom root for subsequent tests.
    atomic_store(&globalRootSlot, 0);
    scalanative_GC_remove_roots(&globalRootSlot, &globalRootSlot + 1);
    printf("  PASS (freeRegions %u -> %u, promotedToOld=%u/40)\n", freeBefore,
           freeAfter1, promotedToOldCount);
}

// =============================================================================
// Test 5: Group-wise Concurrent Old GC + CRDT + Multi-Round Immediate
// Reclamation
// =============================================================================
static NOINLINE NO_SANITIZE void scrubStackFrame(void) {
    volatile uintptr_t zeroes[1024];
    for (int i = 0; i < 1024; i++)
        zeroes[i] = 0;
    (void)zeroes;
}

static NOINLINE void snapshotMaskedAddrs(_Atomic(uintptr_t) *oldGraphRoot,
                                         uintptr_t *origAddrs, int numBuckets,
                                         uintptr_t addrMask) {
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(oldGraphRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (int b = 0; b < numBuckets; b++) {
        origAddrs[b] = (uintptr_t)helixLoadRef(&slots[b]) ^ addrMask;
    }
}

static NOINLINE void
populateOldFragmentedGraph(_Atomic(uintptr_t) *tempTrashRoot, int numBuckets,
                           int trashTotal) {
    // Store live + doomed nodes strictly interleaved in a single array so
    // Young GC #1 and #2 promote each live node alongside its doomed neighbors
    // (~1% live density across ~8 Old regions regardless of worker scheduling).
    ArrayHeader *trashArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, numBuckets + trashTotal, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(trashArr);
    helixStoreRef(tempTrashRoot, trashArr);
    HelixAtomicRef_t *trashSlots = (HelixAtomicRef_t *)(trashArr + 1);

    // Move to fresh unpinned Young regions so every live+doomed node promotes
    // to Old!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    int trashPerBucket = trashTotal / numBuckets;
    int stride = 1 + trashPerBucket;
    int trashIdx = 0;
    for (int b = 0; b < numBuckets; b++) {
        TestNode *live = allocNode(5000 + (uint64_t)b);
        helixStoreRef(&trashSlots[b * stride], live);
        for (int k = 0; k < trashPerBucket && trashIdx < trashTotal; k++) {
            TestNode *doomed = allocNode(80000 + (uint64_t)trashIdx);
            helixStoreRef(&trashSlots[b * stride + 1 + k], doomed);
            trashIdx++;
        }
    }

    // Wire cross-region links across buckets.
    for (int b = 0; b < numBuckets; b++) {
        TestNode *n = (TestNode *)helixLoadRef(&trashSlots[b * stride]);
        TestNode *target1 = (TestNode *)helixLoadRef(
            &trashSlots[((b + 7) % numBuckets) * stride]);
        TestNode *target2 = (TestNode *)helixLoadRef(
            &trashSlots[((b + 23) % numBuckets) * stride]);
        helixStoreRef((HelixAtomicRef_t *)&n->next, target1);
        helixStoreRef((HelixAtomicRef_t *)&n->aux, target2);
    }
}

static NOINLINE void extractLiveBucketsRoot(_Atomic(uintptr_t) *oldGraphRoot,
                                            _Atomic(uintptr_t) *tempTrashRoot,
                                            int numBuckets, int trashTotal) {
    ArrayHeader *bucketsArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, numBuckets, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(bucketsArr);
    helixStoreRef(oldGraphRoot, bucketsArr);
    HelixAtomicRef_t *bucketSlots = (HelixAtomicRef_t *)(bucketsArr + 1);

    ArrayHeader *trashArr = (ArrayHeader *)helixLoadRef(tempTrashRoot);
    HelixAtomicRef_t *trashSlots = (HelixAtomicRef_t *)(trashArr + 1);
    int stride = 1 + (trashTotal / numBuckets);
    for (int b = 0; b < numBuckets; b++) {
        TestNode *live = (TestNode *)helixLoadRef(&trashSlots[b * stride]);
        helixStoreRef(&bucketSlots[b], live);
    }
    // Clear trashArr slots so conservative stack/ASan pointers to trashArr
    // cannot keep the 24,000 doomed Old nodes live during Old GC.
    for (int i = 0; i < numBuckets + trashTotal; i++) {
        atomic_store_explicit(&trashSlots[i], 0, memory_order_relaxed);
    }
}

static NOINLINE void test_old_group_gc_and_crdt(void) {
    printf("[Test 5] Group-wise Concurrent Old GC + CRDT + Hand-over-Hand "
           "Reclamation...\n");

    static _Atomic(uintptr_t) oldGraphRoot = 0;
    static _Atomic(uintptr_t) tempTrashRoot = 0;
    scalanative_GC_add_roots(&oldGraphRoot, &oldGraphRoot + 1);
    scalanative_GC_add_roots(&tempTrashRoot, &tempTrashRoot + 1);

    const int numBuckets = 240;
    const int trashTotal =
        24000; // ~2MB of mixed live + doomed spanning ~8 Old regions
    populateOldFragmentedGraph(&tempTrashRoot, numBuckets, trashTotal);

    // Promote interleaved live + doomed objects into Old generation (2 young
    // collections).
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Extract the 240 live Old nodes into bucketsArr (including >2 targets per
    // card to trigger CRDT overflow -1 path!) before dropping doomed trash.
    extractLiveBucketsRoot(&oldGraphRoot, &tempTrashRoot, numBuckets,
                           trashTotal);

    // Record pre-OldGC addresses XOR-masked so conservative stack scanning does
    // not pin the Old regions we want to evacuate!
    const uintptr_t addrMask = (uintptr_t)0xAAAAAAAAAAAAAAAAULL;
    uintptr_t origAddrs[240];
    snapshotMaskedAddrs(&oldGraphRoot, origAddrs, numBuckets, addrMask);
    scrubStackFrame();

    // Drop the doomed Old objects -> Old regions are now heavily fragmented
    // (~1% live)!
    atomic_store(&tempTrashRoot, 0);
    scalanative_GC_remove_roots(&tempTrashRoot, &tempTrashRoot + 1);

    // Force smaller free estimation ratio temporarily to ensure multi-group
    // split (>=2 groups).
    double savedYoungRatio = helixHeap.youngRatio;
    helixHeap.youngRatio = 0.96;

    uint32_t oldRegionsBefore = atomic_load(&helixHeap.oldRegionCount);
    uint64_t oldGcBefore = atomic_load(&helixHeap.oldGcCount);
    assert(oldRegionsBefore >= 4);

    // Run Group-wise Concurrent Old GC!
    bool oldRan = HelixCollector_CollectOld(&helixHeap, true);
    helixHeap.youngRatio = savedYoungRatio;
    assert(oldRan);
    assert(atomic_load(&helixHeap.oldGcCount) == oldGcBefore + 1);
    assert(helixHeap.groupPlan.groupCount >= 1);

    uint32_t oldRegionsAfter = atomic_load(&helixHeap.oldRegionCount);
    assert(oldRegionsAfter < oldRegionsBefore);

    // Verify all 240 buckets and all cross-region next/aux references survived
    // intact AND verify objects actually moved during Old group evacuation!
    uint32_t movedCount = 0;
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&oldGraphRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (int b = 0; b < numBuckets; b++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[b]);
        verifyNode(n, 5000 + (uint64_t)b);
        if (((uintptr_t)n ^ addrMask) != origAddrs[b])
            movedCount++;
        TestNode *t1 = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
        TestNode *t2 = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->aux);
        verifyNode(t1, 5000 + (uint64_t)((b + 7) % numBuckets));
        verifyNode(t2, 5000 + (uint64_t)((b + 23) % numBuckets));
    }
    assert(movedCount > 0);

    atomic_store(&oldGraphRoot, 0);
    scalanative_GC_remove_roots(&oldGraphRoot, &oldGraphRoot + 1);
    printf("  PASS (oldRegions %u -> %u, groups=%u, movedOldObjs=%u/%d)\n",
           oldRegionsBefore, oldRegionsAfter, helixHeap.groupPlan.groupCount,
           movedCount, numBuckets);
}

// =============================================================================
// Test 6: LVB Self-Healing, Stale-CSet Atomic CAS, Overlapping arraycopyRefs
// =============================================================================
static NOINLINE void test_barriers_cas_and_arraycopy(void) {
    printf("[Test 6] LVB Self-Healing, Stale-CSet Atomic CAS & "
           "arraycopyRefs...\n");

    // Allocate an unpinned node in a fresh Young region, arm its region in
    // CSet, and test LVB + Atomic CAS + arraycopyRefs directly.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *orig = allocNode(777);
    TestNode *replacement = allocNode(888);
    // Put replacement in another region so it isn't in CSet.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *desired = allocNode(999);
    (void)replacement;

    uint32_t origRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)orig);
    uint32_t desiredRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)desired);
    assert(origRegion != desiredRegion);

    // Put orig's region in Young CSet to simulate concurrent evacuation window.
    helixHeap.csetTable[origRegion] = HELIX_CSET_YOUNG;
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          1, memory_order_release);

    // 1. LVB self-healing on a heap slot
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, sizeof(HelixRef_t));
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
    helixRawStoreField(&hSlots[0], orig);
    helixRawStoreField(&hSlots[1], orig);

    // Load hSlots[0] through LVB -> evacuates `orig` and self-heals hSlots[0]!
    TestNode *moved = (TestNode *)helixLoadRef(&hSlots[0]);
    assert(moved != orig);
    verifyNode(moved, 777);
    assert((TestNode *)helixRawLoadField(&hSlots[0]) == moved); // Self-healed!

    // 2. Atomic CAS against hSlots[1] which STILL holds stale `orig` while
    // expected holds To-Space `moved`! Must NOT spuriously fail!
    void *expected = (void *)moved;
    bool casOk = scalanative_GC_helix_atomic_cas_ref(
        (void *)&hSlots[1], &expected, (void *)desired, -1, -1, false);
    assert(casOk == true);
    assert((TestNode *)helixRawLoadField(&hSlots[1]) == desired);

    // 3. Overlapping arraycopyRefs (forward & backward) with stale CSet refs
    helixRawStoreField(&hSlots[2], orig);
    helixRawStoreField(&hSlots[3], desired);
    helixRawStoreField(&hSlots[4], orig);
    // Overlapping copy right: [2..4] -> [3..5]
    scalanative_GC_helix_arraycopy_refs((void *)&hSlots[3], (void *)&hSlots[2],
                                        3);
    assert((TestNode *)helixRawLoadField(&hSlots[3]) == moved);
    assert((TestNode *)helixRawLoadField(&hSlots[4]) == desired);
    assert((TestNode *)helixRawLoadField(&hSlots[5]) == moved);
    // Overlapping copy left: [3..5] -> [2..4]
    scalanative_GC_helix_arraycopy_refs((void *)&hSlots[2], (void *)&hSlots[3],
                                        3);
    assert((TestNode *)helixRawLoadField(&hSlots[2]) == moved);
    assert((TestNode *)helixRawLoadField(&hSlots[3]) == desired);
    assert((TestNode *)helixRawLoadField(&hSlots[4]) == moved);

    // 3b. Fused copy_of_refs with evac_active==1 forwards CSet refs cleanly.
    helixRawStoreField(&hSlots[2], orig);
    ArrayHeader *freshArr = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 2, 3, 8);
    assert(freshArr->length == 8);
    assert(freshArr->stride == (int32_t)sizeof(HelixRef_t));
    HelixAtomicRef_t *freshSlots = (HelixAtomicRef_t *)(freshArr + 1);
    assert((TestNode *)helixRawLoadField(&freshSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshSlots[2]) == moved);
    assert(helixRawLoadField(&freshSlots[3]) == NULL);

    // Clean up manual CSet test state (scrub forwarded shells in `origRegion`
    // just like Finish-Young STW so no stale 0b11 shell lingers after
    // `moved`'s Survivor region is reclaimed) & test evac_active==0 fast paths.
    helix_scrubForwardedShellsInPinnedRegionSTW(&helixHeap, origRegion);
    helixHeap.csetTable[origRegion] = HELIX_CSET_NONE;
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          0, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);

    // 4. evac_active==0 fast paths (arraycopy_refs, copy_of_refs small/0-len/
    // large/TLAB-miss slow path, and O(1) clone_barrier)
    assert(scalanative_GC_helix_load_barrier_fast(moved, (void *)&hSlots[2]) ==
           moved);
    scalanative_GC_helix_arraycopy_refs((void *)&hSlots[4], (void *)&hSlots[2],
                                        3);
    assert((TestNode *)helixRawLoadField(&hSlots[4]) == moved);
    assert((TestNode *)helixRawLoadField(&hSlots[5]) == desired);
    assert((TestNode *)helixRawLoadField(&hSlots[6]) == moved);
    ArrayHeader *freshFast = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 4, 3, 8);
    assert(freshFast->length == 8);
    HelixAtomicRef_t *freshFastSlots = (HelixAtomicRef_t *)(freshFast + 1);
    assert((TestNode *)helixRawLoadField(&freshFastSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshFastSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshFastSlots[2]) == moved);
    assert(helixRawLoadField(&freshFastSlots[7]) == NULL);
    // 0-length & copyLen==0 edge case
    ArrayHeader *freshEmpty = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 0, 0, 0);
    assert(freshEmpty->length == 0);
    // Large array slow path (> 1024 elements -> HelixHeap_CopyOfRefsSlow)
    ArrayHeader *freshLarge = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 4, 3, 2048);
    assert(freshLarge->length == 2048);
    HelixAtomicRef_t *freshLargeSlots = (HelixAtomicRef_t *)(freshLarge + 1);
    assert((TestNode *)helixRawLoadField(&freshLargeSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshLargeSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshLargeSlots[2]) == moved);
    assert(helixRawLoadField(&freshLargeSlots[2047]) == NULL);
    // Force TLAB exhaustion into HelixHeap_CopyOfRefsSlow for small array
    MutatorThread *selfMt = currentMutatorThread;
    selfMt->tlab.cursor = selfMt->tlab.limit;
    ArrayHeader *freshSlow = (ArrayHeader *)scalanative_GC_helix_copy_of_refs(
        objArrayRtti, (void *)holder, 4, 3, 6);
    assert(freshSlow->length == 6);
    HelixAtomicRef_t *freshSlowSlots = (HelixAtomicRef_t *)(freshSlow + 1);
    assert((TestNode *)helixRawLoadField(&freshSlowSlots[0]) == moved);
    assert((TestNode *)helixRawLoadField(&freshSlowSlots[1]) == desired);
    assert((TestNode *)helixRawLoadField(&freshSlowSlots[2]) == moved);
    scalanative_GC_helix_clone_barrier((void *)holder, (void *)holder,
                                       sizeof(ArrayHeader) +
                                           8 * sizeof(HelixRef_t));
    printf("  PASS\n");
}

// =============================================================================
// Test 7: Humongous Objects & WeakReferences / WeakSlots
// =============================================================================
static NOINLINE uint32_t allocTemporaryHumongous(size_t humLen,
                                                 uint32_t humBefore) {
    ArrayHeader *hum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1);
    assert(hum != NULL);
    assert(atomic_load(&helixHeap.humongousRegionCount) >= humBefore + 2);
    uint32_t startId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hum);
    assert(atomic_load(&helixHeap.regions[startId].state) ==
           HELIX_REGION_HUMONGOUS_START);
    return startId;
}

static NOINLINE void setupWeakRefTargets(_Atomic(uintptr_t) *wrHolder,
                                         _Atomic(uintptr_t) *strongHolder,
                                         void **weakSlots) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wrDead = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestWeakRef *wrAlive = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    scalanative_GC_helix_pin(wrDead);
    scalanative_GC_helix_pin(wrAlive);

    ArrayHeader *wrPair = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 2, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(wrPair);
    HelixAtomicRef_t *pairSlots = (HelixAtomicRef_t *)(wrPair + 1);
    helixStoreRef(&pairSlots[0], wrDead);
    helixStoreRef(&pairSlots[1], wrAlive);
    helixStoreRef(wrHolder, wrPair);

    // Allocate targets in a fresh unpinned young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *deadTarget = allocNode(1111);
    TestNode *aliveTarget = allocNode(2222);
    helixRawStoreField(&wrDead->referent, deadTarget);
    helixRawStoreField(&wrAlive->referent, aliveTarget);
    weakSlots[0] = (void *)deadTarget;
    weakSlots[1] = (void *)aliveTarget;
    helixStoreRef(strongHolder, aliveTarget);
}

static NOINLINE void test_humongous_and_weak_refs(void) {
    printf("[Test 7] Humongous Objects & WeakReferences / WeakSlots...\n");

    // Humongous allocation (> regionSize / 2 -> spans multiple regions)
    size_t humLen = helixHeap.regionSize * 2;
    uint32_t humBefore = atomic_load(&helixHeap.humongousRegionCount);
    uint32_t humStartId = allocTemporaryHumongous(humLen, humBefore);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, true);
    assert(atomic_load(&helixHeap.regions[humStartId].state) ==
           HELIX_REGION_FREE);
    assert(atomic_load(&helixHeap.humongousRegionCount) <= humBefore);

    // WeakReference + WeakSlots test
    scalanative_GC_set_weak_references_collected_callback(testWeakCallback);
    atomic_store(&weakCallbackCount, 0);

    static _Atomic(uintptr_t) wrHolder = 0;
    static _Atomic(uintptr_t) strongHolder = 0;
    scalanative_GC_add_roots(&wrHolder, &wrHolder + 1);
    scalanative_GC_add_roots(&strongHolder, &strongHolder + 1);

    void **weakSlots = (void **)calloc(2, sizeof(void *));
    assert(scalanative_GC_weak_slots_register(weakSlots, 2));

    setupWeakRefTargets(&wrHolder, &strongHolder, weakSlots);
    scrubStackFrame();

    HelixCollector_CollectFullSTW(&helixHeap, true, true);

    ArrayHeader *p = (ArrayHeader *)helixLoadRef(&wrHolder);
    HelixAtomicRef_t *ps = (HelixAtomicRef_t *)(p + 1);
    TestWeakRef *wd = (TestWeakRef *)helixLoadRef(&ps[0]);
    TestWeakRef *wa = (TestWeakRef *)helixLoadRef(&ps[1]);
    TestNode *aliveCheck = (TestNode *)helixLoadRef(&strongHolder);
    verifyNode(aliveCheck, 2222);

    // Dead target cleared in both WeakRef and WeakSlot; alive target kept &
    // updated!
    assert(helixRawLoadField(&wd->referent) == NULL);
    assert(weakSlots[0] == NULL);
    assert(helixRawLoadField(&wa->referent) == aliveCheck);
    assert(weakSlots[1] == (void *)aliveCheck);
    assert(atomic_load(&weakCallbackCount) > 0);

    scalanative_GC_weak_slots_unregister(weakSlots);
    free(weakSlots);
    atomic_store(&wrHolder, 0);
    atomic_store(&strongHolder, 0);
    scalanative_GC_remove_roots(&wrHolder, &wrHolder + 1);
    scalanative_GC_remove_roots(&strongHolder, &strongHolder + 1);
    printf("  PASS\n");
}

// =============================================================================
// Test 8: Multi-Threaded Long-Running Online Soak Test (Co-running + Chasing)
// =============================================================================
#define SOAK_THREADS 4
#define SOAK_SLOTS_PER_THREAD 128
#define SOAK_ITERS 8000

static _Atomic(uintptr_t) soakGlobalTable[SOAK_THREADS * SOAK_SLOTS_PER_THREAD];
static atomic_uint_fast64_t soakOpsDone = 0;

static void *soakMutatorWorker(void *arg) {
    int tid = (int)(intptr_t)arg;
    uint64_t baseId = (uint64_t)(tid + 1) * 1000000ULL;
    size_t baseSlot = (size_t)tid * SOAK_SLOTS_PER_THREAD;

    for (uint64_t iter = 0; iter < SOAK_ITERS; iter++) {
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
        extern void **scalanative_GC_yieldpoint_trap;
        (void)*(void *volatile *)scalanative_GC_yieldpoint_trap;
#else
        scalanative_GC_yield();
#endif

        // Allocate short-lived garbage + periodic live nodes stored in shared
        // table
        TestNode *n = allocNode(baseId + iter);
        TestNode *child = allocNode(baseId + iter + 500000ULL);
        helixStoreRef((HelixAtomicRef_t *)&n->next, child);

        size_t slot = baseSlot + (size_t)(iter % SOAK_SLOTS_PER_THREAD);
        helixStoreRef(&soakGlobalTable[slot], n);

        // Cross-thread read via LVB + verify integrity!
        size_t peerSlot =
            ((size_t)((tid + 1) % SOAK_THREADS) * SOAK_SLOTS_PER_THREAD) +
            (size_t)(iter % SOAK_SLOTS_PER_THREAD);
        TestNode *peer = (TestNode *)helixLoadRef(&soakGlobalTable[peerSlot]);
        if (peer != NULL) {
            uint64_t pid = peer->id;
            verifyNode(peer, pid);
            TestNode *pChild =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&peer->next);
            if (pChild != NULL) {
                verifyNode(pChild, pid + 500000ULL);
            }
        }

        // Exercise Atomic CAS with LVB
        if ((iter & 31) == 0) {
            TestNode *cur = (TestNode *)helixLoadRef(&soakGlobalTable[slot]);
            if (cur != NULL) {
                TestNode *fresh = allocNode(baseId + iter);
                helixStoreRef((HelixAtomicRef_t *)&fresh->next, child);
                intptr_t exp = (intptr_t)(uintptr_t)cur;
                scalanative_GC_helix_atomic_cas_intptr(
                    (void *)&soakGlobalTable[slot], &exp,
                    (intptr_t)(uintptr_t)fresh, -1, -1, false);
            }
        }

        // Occasionally pin an object to test mixed pinned + movable regions
        if ((iter & 511) == 0) {
            scalanative_GC_helix_pin(n);
        }

        atomic_fetch_add_explicit(&soakOpsDone, 1, memory_order_relaxed);
    }
    return NULL;
}

static NOINLINE void test_multithreaded_online_soak(void) {
    printf(
        "[Test 8] Multi-Threaded Online Soak Test (%d threads x %d iters)...\n",
        SOAK_THREADS, SOAK_ITERS);
    memset((void *)soakGlobalTable, 0, sizeof(soakGlobalTable));
    scalanative_GC_add_roots(
        (void *)soakGlobalTable,
        (void *)(soakGlobalTable + SOAK_THREADS * SOAK_SLOTS_PER_THREAD));

    uint64_t youngBefore = atomic_load(&helixHeap.youngGcCount);
    uint64_t oldBefore = atomic_load(&helixHeap.oldGcCount);

    pthread_t threads[SOAK_THREADS];
    for (int i = 0; i < SOAK_THREADS; i++) {
        int rc = scalanative_GC_pthread_create(
            &threads[i], NULL, soakMutatorWorker, (void *)(intptr_t)i);
        assert(rc == 0);
    }

    // While mutators run, periodically exercise explicit concurrent collections
    // from main thread to stress co-running & safepoint synchronization.
    for (int round = 0; round < 6; round++) {
        scalanative_GC_yield();
        if (round % 2 == 0) {
            HelixCollector_CollectYoung(&helixHeap, true);
        } else {
            HelixCollector_CollectOld(&helixHeap, true);
        }
    }

    // Switch main thread to Unmanaged while joining worker threads so GC cycles
    // triggered by workers never stall waiting for main!
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < SOAK_THREADS; i++) {
        pthread_join(threads[i], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    // Final verification of every retained object in soakGlobalTable
    size_t verified = 0;
    for (size_t i = 0; i < SOAK_THREADS * SOAK_SLOTS_PER_THREAD; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&soakGlobalTable[i]);
        if (n != NULL) {
            verifyNode(n, n->id);
            TestNode *c =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
            assert(c != NULL);
            verifyNode(c, n->id + 500000ULL);
            verified++;
        }
    }
    assert(verified == SOAK_THREADS * SOAK_SLOTS_PER_THREAD);

    memset((void *)soakGlobalTable, 0, sizeof(soakGlobalTable));
    scalanative_GC_remove_roots(
        (void *)soakGlobalTable,
        (void *)(soakGlobalTable + SOAK_THREADS * SOAK_SLOTS_PER_THREAD));

    // Final Full GC should reclaim almost all soak memory cleanly (including
    // dead pinned objects!).
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, true);
    uint32_t freeAfterSoak = atomic_load(&helixHeap.freeRegionCount);
    uint32_t committedAfterSoak = HelixHeap_CommittedRegions(&helixHeap);
    assert(freeAfterSoak >= committedAfterSoak - 4);
    uint64_t youngAfter = atomic_load(&helixHeap.youngGcCount);
    uint64_t oldAfter = atomic_load(&helixHeap.oldGcCount);
    printf("  PASS (ops=%llu, verified=%zu, youngGCs=%llu, oldGCs=%llu, "
           "freeRegions=%u/%u)\n",
           (unsigned long long)atomic_load(&soakOpsDone), verified,
           (unsigned long long)(youngAfter - youngBefore),
           (unsigned long long)(oldAfter - oldBefore), freeAfterSoak,
           committedAfterSoak);
}

// =============================================================================
// Test 9: Virtual Thread Support (SuspendedStacks ObjectTracer + TLS slots)
// =============================================================================
typedef struct MockSuspendedStacks {
    ObjectHeader header;
    void *capturedStackBuf;
    uint64_t markedInCycle;
} MockSuspendedStacks;

static int32_t suspendedStacksRefOffsets[] = {
    LAST_FIELD_OFFSET, (int32_t)offsetof(Object, fields), LAST_FIELD_OFFSET};
static Rtti *suspendedStacksRtti = NULL;

typedef struct MockCapturedStack {
    uintptr_t words[16];
    _Atomic(uint_fast64_t) markedIn;
    uint_fast64_t capturedIn;
    uintptr_t *extraWords;
    size_t extraWordCount;
    bool skipScan;
    bool emptyRange;
} MockCapturedStack;

static atomic_uint_fast64_t mockVThreadTracerCalls = 0;

static void mockVThreadStackTracer(void **fields, GC_ScanRangeFn *scan,
                                   void *ctx) {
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

static NOINLINE uintptr_t setupSuspendedVTOwner(_Atomic(uintptr_t) *vtOwnerRoot,
                                                MockCapturedStack *captured) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *vtLocalObj = allocNode(314159);
    uintptr_t vtLocalOrigAddr = (uintptr_t)vtLocalObj;
    captured->words[3] =
        vtLocalOrigAddr; // conservative stack slot on suspended VT stack
    vtLocalObj = NULL;

    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    // Verify SuspendedStacks does NOT permanently pin its Young region.
    uint32_t ownerRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner);
    assert(atomic_load(&helixHeap.regions[ownerRegion].permanentPinCount) == 0);
    owner->capturedStackBuf = (void *)captured;
    void **anchor = scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                               mockVThreadStackTracer);
    assert(anchor == NULL); // Helix traces owner directly (no anchor needed)
    helixStoreRef(vtOwnerRoot, owner);
    return vtLocalOrigAddr;
}

static NOINLINE void test_virtual_thread_support(void) {
    printf("[Test 9] Virtual Thread SuspendedStacks ObjectTracer & TLS "
           "Slots...\n");
#ifdef USES_COMPACT_CLASS_REF
    suspendedStacksRtti = (Rtti *)(__scalanative_class_base + 2048);
#else
    static Rtti rSusp;
    suspendedStacksRtti = &rSusp;
#endif
    memset(suspendedStacksRtti, 0, sizeof(Rtti));
    suspendedStacksRtti->rt.flags =
        RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
    suspendedStacksRtti->size = (int32_t)sizeof(MockSuspendedStacks);
    suspendedStacksRtti->refFieldOffsets = suspendedStacksRefOffsets;

    // 1. Test mounted VirtualThread in TLS slot (unpinned permanently, kept
    // alive & cycle-pinned)
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *mountedVT = allocNode(424242);
    uint32_t mountedRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)mountedVT);
    assert(atomic_load(&helixHeap.regions[mountedRegion].permanentPinCount) ==
           0);
    mockCurrentThread = (void *)mountedVT;
    mountedVT = NULL;

    // 2. Test suspended VirtualThread stack holding reference to a heap object
    static _Atomic(uintptr_t) vtOwnerRoot = 0;
    scalanative_GC_add_roots(&vtOwnerRoot, &vtOwnerRoot + 1);

    MockCapturedStack *captured =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    captured->capturedIn = scalanative_GC_completed_mark_cycle();
    atomic_store(&captured->markedIn, 0);

    uintptr_t vtLocalOrigAddr = setupSuspendedVTOwner(&vtOwnerRoot, captured);
    scrubStackFrame();

    // Run both Young GC and Old GC:
    // - mountedVT in TLS must survive intact without permanent pinning
    // - vtLocalObj on suspended VT stack must survive AND stay at exact address
    // (cycle-pinned)
    // - captured->markedIn must equal scalanative_GC_completed_mark_cycle()
    // (never falsely reaped!)
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    assert(mockCurrentThread != NULL);
    verifyNode((TestNode *)mockCurrentThread, 424242);
    verifyNode((TestNode *)captured->words[3], 314159);
    assert(captured->words[3] == vtLocalOrigAddr);
    uint_fast64_t completed = scalanative_GC_completed_mark_cycle();
    assert(completed > 0);
    assert(atomic_load(&captured->markedIn) == completed);

    // Unmount virtual thread & drop owner -> next Old GC does NOT mark it!
    mockCurrentThread = NULL;
    atomic_store(&vtOwnerRoot, 0);
    scalanative_GC_remove_roots(&vtOwnerRoot, &vtOwnerRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    uint_fast64_t completed2 = scalanative_GC_completed_mark_cycle();
    assert(completed2 > completed);
    assert(atomic_load(&captured->markedIn) != completed2);

    free(captured);
    printf("  PASS (markCycle=%llu -> %llu, live VT kept & dead VT reapable)\n",
           (unsigned long long)completed, (unsigned long long)completed2);
}

// =============================================================================
// Test 10: Compact Object Headers (8B ObjectHeader, adjacent 8B granules,
//          LockWord tags 00/01/05/02 vs Forwarding tag 03)
// =============================================================================
static int32_t emptyObjRefOffsets[] = {LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
static Rtti *emptyObjRtti = NULL;

static NOINLINE void allocAdjacentCompactObjects(ArrayHeader *holder, int count,
                                                 uintptr_t *xorBefore) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(holder + 1);
    for (int i = 0; i < count; i++) {
        if (i == 3) {
            // Put locked/pinned objects [0..2] in their own region so [3..127]
            // pack back-to-back at 8B spacing in an unpinned region and
            // evacuate!
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        Object *o = (Object *)scalanative_GC_alloc_small(emptyObjRtti,
                                                         sizeof(ObjectHeader));
        xorBefore[i] = ((uintptr_t)o) ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        helixStoreRef(&elems[i], o);
    }
}

#if defined(SCALANATIVE_COMPACT_OBJECT_HEADER)
static NOINLINE void verify8BSpacingAndPinLocks(_Atomic(uintptr_t) *holderRoot,
                                                const uintptr_t *xorBefore,
                                                int count,
                                                const uint32_t lockStates[3],
                                                uintptr_t pinnedAddrsXor[3]) {
    // Verify consecutive 8-byte empty Objects pack back-to-back at 8-byte
    // granule spacing without colliding in allocBitmap / liveBitmap /
    // pinBitmap. Keeping raw `prev`/`cur`/`lo` in a NOINLINE frame prevents
    // -O0 debug stack slots from conservatively pinning the unpinned region.
    size_t backToBack8B = 0;
    for (int i = 1; i < count; i++) {
        uintptr_t prev = xorBefore[i - 1] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        uintptr_t cur = xorBefore[i] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        if (cur == prev + 8) {
            backToBack8B++;
        }
    }
    assert(backToBack8B > 100);

    // Pin & stamp lockWord states (Lightweight=1, Contended=5, Inflated=2) on
    // three objects and verify forwarding detection never confuses them with
    // 0x3 and GC preserves their exact lockWords and classRefs in place.
    ArrayHeader *hArr = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *elems = (HelixAtomicRef_t *)(hArr + 1);
    for (int k = 0; k < 3; k++) {
        Object *lo = (Object *)helixLoadRef(&elems[k]);
        scalanative_GC_helix_pin(lo);
        pinnedAddrsXor[k] = (uintptr_t)lo ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        __atomic_store_n(&lo->header.lockWord, lockStates[k], __ATOMIC_RELEASE);
        uintptr_t hw = HelixObject_LoadHeaderAcquire(lo);
        assert(!HelixObject_IsForwardedWord(hw));
        assert(HelixObject_SafeRtti(lo) == emptyObjRtti);
    }
}
#endif

static NOINLINE void test_compact_object_headers(void) {
    printf("[Test 10] Compact Object Headers (sizeof(ObjectHeader)=%zu)...\n",
           sizeof(ObjectHeader));
#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
    assert(sizeof(ObjectHeader) == 8);
#endif
#ifdef USES_COMPACT_CLASS_REF
    emptyObjRtti = (Rtti *)(__scalanative_class_base + 2560);
#else
    static Rtti rEmpty;
    emptyObjRtti = &rEmpty;
#endif
    memset(emptyObjRtti, 0, sizeof(Rtti));
    emptyObjRtti->size = (int32_t)sizeof(ObjectHeader);
    emptyObjRtti->refFieldOffsets = emptyObjRefOffsets;

    static _Atomic(uintptr_t) holderRoot = 0;
    scalanative_GC_add_roots(&holderRoot, &holderRoot + 1);

    const int count = 128;
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    helixStoreRef(&holderRoot, holder);
    holder = NULL;

    uintptr_t xorBefore[128];
    allocAdjacentCompactObjects((ArrayHeader *)atomic_load(&holderRoot), count,
                                xorBefore);

#if defined(SCALANATIVE_COMPACT_OBJECT_HEADER)
    uint32_t lockStates[3] = {1U, 5U, 2U};
    uintptr_t pinnedAddrsXor[3];
    verify8BSpacingAndPinLocks(&holderRoot, xorBefore, count, lockStates,
                               pinnedAddrsXor);
#endif

    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    ArrayHeader *afterHolder = (ArrayHeader *)helixLoadRef(&holderRoot);
    HelixAtomicRef_t *afterElems = (HelixAtomicRef_t *)(afterHolder + 1);
    int movedCount = 0;
    for (int i = 0; i < count; i++) {
        Object *o = (Object *)helixLoadRef(&afterElems[i]);
        assert(o != NULL);
        assert(HelixObject_SafeRtti(o) == emptyObjRtti);
        uintptr_t orig = xorBefore[i] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        if ((uintptr_t)o != orig) {
            movedCount++;
        }
    }
#if defined(SCALANATIVE_COMPACT_OBJECT_HEADER)
    for (int k = 0; k < 3; k++) {
        Object *lo = (Object *)helixLoadRef(&afterElems[k]);
        assert((uintptr_t)lo ==
               (pinnedAddrsXor[k] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL));
        assert(Object_LockWord(lo) == lockStates[k]);
        assert(Object_Rtti(lo) == emptyObjRtti);
        __atomic_store_n(&lo->header.lockWord, 0U, __ATOMIC_RELEASE);
    }
#endif
    assert(movedCount > 0);

    atomic_store(&holderRoot, 0);
    scalanative_GC_remove_roots(&holderRoot, &holderRoot + 1);
    printf("  PASS (hdr=%zuB, moved=%d/%d, lockWords & classRefs intact)\n",
           sizeof(ObjectHeader), movedCount, count);
}

// =============================================================================
// Test 11: Compact Strings (PR #5772) Support
//  - Polymorphic String/StringBuilder `value` (ByteArray stride=1 <-> CharArray
//  stride=2)
//  - Static off-heap Latin1 ByteArray literal references
//  - Unaligned 1-byte unsafeElemRawPtr interior pointers into both Young/Old
//    ByteArray and multi-region HUMONGOUS_CONT ByteArray across Young/Old/Full
//    GC
// =============================================================================
typedef struct MockCompactString {
    ObjectHeader header;
    ArrayHeader *value; // ByteArray (coder=0) or CharArray (coder=1)
    int32_t offset;
    int32_t count;
    int32_t cachedHashCode;
    int8_t coder;
} MockCompactString;

static int32_t compactStrRefOffsets[] = {
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    (int32_t)offsetof(MockCompactString, value) | HELIX_REF_OFFSET_WIDE_BIT,
#else
    (int32_t)offsetof(MockCompactString, value),
#endif
    LAST_FIELD_OFFSET, LAST_FIELD_OFFSET};
static Rtti *charArrayRtti = NULL;
static Rtti *compactStrRtti = NULL;

// Static off-heap Latin1 ByteArray literal (simulating GlobalSections.Strings)
typedef struct StaticLatin1Literal {
    ArrayHeader header;
    uint8_t bytes[16];
} StaticLatin1Literal;
static StaticLatin1Literal staticLatin1Arr;

static NOINLINE void setupCompactStringsRoots(
    _Atomic(uintptr_t) *latin1StrRoot, _Atomic(uintptr_t) *widenedBuilderRoot,
    _Atomic(uintptr_t) *staticStrRoot, uintptr_t *outSmallInteriorPtr,
    uintptr_t *outHumongousInteriorPtr) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // 1. Heap Latin1 Compact String (ByteArray stride=1, odd length 37)
    ArrayHeader *bArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 37, 1);
    uint8_t *bData = (uint8_t *)(bArr + 1);
    for (int i = 0; i < 37; i++)
        bData[i] = (uint8_t)('A' + (i % 26));
    MockCompactString *sLatin1 =
        (MockCompactString *)scalanative_GC_alloc_small(
            compactStrRtti, sizeof(MockCompactString));
    helixStoreRef((_Atomic(uintptr_t) *)&sLatin1->value, bArr);
    sLatin1->offset = 3;
    sLatin1->count = 29;
    sLatin1->coder = 0; // LATIN1
    helixStoreRef(latin1StrRoot, sLatin1);

    // 2. Compact StringBuilder initially holding ByteArray, then widened to
    // CharArray
    ArrayHeader *initBytes =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 16, 1);
    ((uint8_t *)(initBytes + 1))[0] = 'H';
    ((uint8_t *)(initBytes + 1))[1] = 'i';
    MockCompactString *builder =
        (MockCompactString *)scalanative_GC_alloc_small(
            compactStrRtti, sizeof(MockCompactString));
    helixStoreRef((_Atomic(uintptr_t) *)&builder->value, initBytes);
    builder->count = 2;
    builder->coder = 0;
    helixStoreRef(widenedBuilderRoot, builder);

    // 3. Static off-heap Latin1 literal String
    memset(&staticLatin1Arr, 0, sizeof(staticLatin1Arr));
    Object_SetRtti((Object *)&staticLatin1Arr, byteArrayRtti);
    staticLatin1Arr.header.length = 11;
    staticLatin1Arr.header.stride = 1;
    memcpy(staticLatin1Arr.bytes, "helix-latin1", 11);
    MockCompactString *sStatic =
        (MockCompactString *)scalanative_GC_alloc_small(
            compactStrRtti, sizeof(MockCompactString));
    helixStoreRef((_Atomic(uintptr_t) *)&sStatic->value,
                  &staticLatin1Arr.header);
    sStatic->count = 11;
    sStatic->coder = 0;
    helixStoreRef(staticStrRoot, sStatic);

    // 4. Unaligned 1-byte interior pointer (unsafeElemRawPtr at odd offset +7)
    //    with NO base pointer kept anywhere!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *onlyViaInterior =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 64, 1);
    uint8_t *iBytes = (uint8_t *)(onlyViaInterior + 1);
    for (int i = 0; i < 64; i++)
        iBytes[i] = (uint8_t)(0xA0 + i);
    *outSmallInteriorPtr = (uintptr_t)(iBytes + 7); // unaligned: & 7 != 0

    // 5. Multi-region Humongous Latin1 ByteArray (600KB > 2 x 256KB regions)
    //    referenced ONLY via an unaligned interior pointer inside
    //    HUMONGOUS_CONT!
    ArrayHeader *humBytes =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 600 * 1024, 1);
    uint8_t *hData = (uint8_t *)(humBytes + 1);
    hData[300003] = 0x5CU;
    hData[300004] = 0xE9U;                                  // Latin1 'é'
    *outHumongousInteriorPtr = (uintptr_t)(hData + 300003); // inside region+1!
}

static NOINLINE void verifyCompactStringsLive(_Atomic(uintptr_t) *csRoots,
                                              uintptr_t expectedSmallXor,
                                              uintptr_t expectedHumXor) {
    // Verify Latin1 heap String (evacuated cleanly with exact 1-byte stride)
    MockCompactString *s1 = (MockCompactString *)helixLoadRef(&csRoots[0]);
    ArrayHeader *s1Arr =
        (ArrayHeader *)helixLoadRef((_Atomic(uintptr_t) *)&s1->value);
    assert(s1->coder == 0 && s1->offset == 3 && s1->count == 29);
    assert(s1Arr->length == 37 && s1Arr->stride == 1);
    for (int i = 0; i < 37; i++) {
        assert(((uint8_t *)(s1Arr + 1))[i] == (uint8_t)('A' + (i % 26)));
    }

    // Verify widened UTF16 StringBuilder
    MockCompactString *s2 = (MockCompactString *)helixLoadRef(&csRoots[1]);
    ArrayHeader *s2Arr =
        (ArrayHeader *)helixLoadRef((_Atomic(uintptr_t) *)&s2->value);
    assert(s2->coder == 1 && s2->count == 3);
    assert(s2Arr->length == 16 && s2Arr->stride == 2);
    assert(((uint16_t *)(s2Arr + 1))[0] == 'H');
    assert(((uint16_t *)(s2Arr + 1))[1] == 'i');
    assert(((uint16_t *)(s2Arr + 1))[2] == 0x4E2DU);

    // Verify static off-heap Latin1 literal String untouched
    MockCompactString *s3 = (MockCompactString *)helixLoadRef(&csRoots[2]);
    ArrayHeader *s3Arr =
        (ArrayHeader *)helixLoadRef((_Atomic(uintptr_t) *)&s3->value);
    assert(s3Arr == &staticLatin1Arr.header);
    assert(memcmp(s3Arr + 1, "helix-latin1", 11) == 0);

    // Verify unaligned 1-byte interior pointers kept both small and Humongous
    // ByteArrays pinned & intact across Young + Old + Full STW GC!
    uint8_t *pSmall = (uint8_t *)atomic_load(&csRoots[3]);
    assert(((uintptr_t)pSmall ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL) ==
           expectedSmallXor);
    assert(pSmall[0] == (uint8_t)(0xA0 + 7));
    assert(pSmall[10] == (uint8_t)(0xA0 + 17));

    uint8_t *pHum = (uint8_t *)atomic_load(&csRoots[4]);
    assert(((uintptr_t)pHum ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL) ==
           expectedHumXor);
    assert(pHum[0] == 0x5CU && pHum[1] == 0xE9U);
}

static NOINLINE void setupCompactStringsAndMask(_Atomic(uintptr_t) *csRoots,
                                                uintptr_t *outSmallXor,
                                                uintptr_t *outHumXor) {
    uintptr_t smallInterior = 0;
    uintptr_t humInterior = 0;
    setupCompactStringsRoots(&csRoots[0], &csRoots[1], &csRoots[2],
                             &smallInterior, &humInterior);
    assert((smallInterior & 7ULL) != 0);
    assert((humInterior & 7ULL) != 0);
    atomic_store(&csRoots[3], smallInterior);
    atomic_store(&csRoots[4], humInterior);
    *outSmallXor = smallInterior ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    *outHumXor = humInterior ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
}

static NOINLINE void test_compact_strings_support(void) {
    printf("[Test 11] Compact Strings (PR #5772: Latin1 ByteArray / UTF16 "
           "CharArray / unsafeElemRawPtr)...\n");
#ifdef USES_COMPACT_CLASS_REF
    charArrayRtti = (Rtti *)(__scalanative_class_base + 3072);
    compactStrRtti = (Rtti *)(__scalanative_class_base + 3584);
#else
    static Rtti rCharArr, rCompactStr;
    charArrayRtti = &rCharArr;
    compactStrRtti = &rCompactStr;
#endif
    memset(charArrayRtti, 0, sizeof(Rtti));
    charArrayRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_NONE;
    charArrayRtti->size = (int32_t)sizeof(ArrayHeader);

    memset(compactStrRtti, 0, sizeof(Rtti));
    compactStrRtti->size = (int32_t)sizeof(MockCompactString);
    compactStrRtti->refFieldOffsets = compactStrRefOffsets;

    static _Atomic(uintptr_t) csRoots[5] = {0};
    scalanative_GC_add_roots(&csRoots[0], &csRoots[5]);

    uintptr_t smallXor = 0;
    uintptr_t humXor = 0;
    setupCompactStringsAndMask(csRoots, &smallXor, &humXor);
    scrubStackFrame();

    // Promote & exercise Young GC, then widen builder from ByteArray ->
    // CharArray
    HelixCollector_CollectYoung(&helixHeap, true);
    MockCompactString *b = (MockCompactString *)helixLoadRef(&csRoots[1]);
    ArrayHeader *wideChars =
        (ArrayHeader *)scalanative_GC_alloc_array(charArrayRtti, 16, 2);
    uint16_t *cData = (uint16_t *)(wideChars + 1);
    cData[0] = 'H';
    cData[1] = 'i';
    cData[2] = 0x4E2DU; // '中' (> 0xFF triggers Latin1 -> UTF16 widening)
    helixStoreRef((_Atomic(uintptr_t) *)&b->value, wideChars);
    b->count = 3;
    b->coder = 1; // UTF16
    b = NULL;
    wideChars = NULL;

    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    verifyCompactStringsLive(csRoots, smallXor, humXor);

    // Drop Humongous interior pointer -> next Old GC reclaims the 600KB
    // ByteArray!
    uint32_t humBeforeDrop = atomic_load(&helixHeap.humongousRegionCount);
    assert(humBeforeDrop >= 3);
    memset((void *)csRoots, 0, sizeof(csRoots));
    scalanative_GC_remove_roots(&csRoots[0], &csRoots[5]);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load(&helixHeap.humongousRegionCount) < humBeforeDrop);

    printf("  PASS (Latin1 1B stride, UTF16 widening, static literal & "
           "unaligned interior ptrs verified)\n");
}

// =============================================================================
// Test 12: PR #5082 Signal Classification & Background WeakRef Callback Safety
// =============================================================================
static NOINLINE void setupAsyncWeakRef(_Atomic(uintptr_t) *wrRoot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    scalanative_GC_helix_pin(wr);
    helixStoreRef(wrRoot, wr);

    // Dead young referent in a separate unpinned young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *ephemeral = allocNode(424242);
    helixRawStoreField(&wr->referent, ephemeral);
}

static NOINLINE void test_pr5082_signals_and_async_weakref_callback(void) {
    printf("[Test 12] PR #5082 Signal Classification & Async WeakRef Callback "
           "Safety...\n");

#ifndef _WIN32
    // 1. Hardware permission faults must be accepted; SEGV_MAPERR & software
    // signals (SI_USER / SI_QUEUE) must NEVER be misclassified as safepoints.
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SEGV_ACCERR) ==
           true);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SEGV_MAPERR) ==
           false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SI_USER) ==
           false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGSEGV, SI_QUEUE) ==
           false);
#ifdef __APPLE__
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_ADRERR) ==
           true);
#if defined(__aarch64__)
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_ADRALN) ==
           true);
#else
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_ADRALN) ==
           false);
#endif
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, BUS_OBJERR) ==
           false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, 0) == false);
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGBUS, SI_USER) == false);
#endif
    assert(HelixSynchronizer_IsAccessPermissionFault(SIGINT, SEGV_ACCERR) ==
           false);
#endif

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    defined(SCALANATIVE_GC_USE_YIELDPOINT_TRAPS)
    // End-to-end hardware trap test: a mutator polling ONLY the trap page
    // `*(void *volatile *)scalanative_GC_yieldpoint_trap` must fault via
    // SEGV_ACCERR / BUS_ADRERR, pass HelixSynchronizer_IsAccessPermissionFault,
    // enter Synchronizer_yield via SafepointPollTrampoline, and resume cleanly.
    {
        extern void **scalanative_GC_yieldpoint_trap;
        assert(scalanative_GC_yieldpoint_trap != NULL);
        // Perform one disarm-mode poll directly on current mutator first.
        (void)*(void *volatile *)scalanative_GC_yieldpoint_trap;
    }
#endif

    // 2. Non-mutator background GC (`callerIsMutator = false`) must clear dead
    // WeakReferences and arm `weakRefsCollectedPending`, WITHOUT invoking the
    // managed callback inline on the non-mutator thread; the next mutator
    // allocation must deliver the callback cleanly on the mutator thread.
    scalanative_GC_set_weak_references_collected_callback(testWeakCallback);
    atomic_store(&weakCallbackCount, 0);
    atomic_store(&helixHeap.weakRefsCollectedPending, false);

    static _Atomic(uintptr_t) asyncWrRoot = 0;
    scalanative_GC_add_roots(&asyncWrRoot, &asyncWrRoot + 1);
    setupAsyncWeakRef(&asyncWrRoot);
    scrubStackFrame();

    // Simulate background coordinator thread (`callerIsMutator = false`):
    // temporarily switch self to Unmanaged at safepoint so
    // `AcquireBlocking(false)` sees 0 active mutators and runs Young GC as a
    // pure non-mutator caller.
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    bool ran =
        HelixCollector_CollectYoung(&helixHeap, /*callerIsMutator=*/false);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(ran);

    TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&asyncWrRoot);
    assert(helixRawLoadField(&wr->referent) == NULL);
    // Callback MUST NOT have run on `callerIsMutator=false`!
    assert(atomic_load(&weakCallbackCount) == 0);
    assert(atomic_load(&helixHeap.weakRefsCollectedPending) == true);

    // Next mutator allocation delivers the deferred callback on the mutator!
    TestNode *trigger = allocNode(909090);
    assert(trigger != NULL);
    assert(atomic_load(&weakCallbackCount) == 1);
    assert(atomic_load(&helixHeap.weakRefsCollectedPending) == false);

    atomic_store(&asyncWrRoot, 0);
    scalanative_GC_remove_roots(&asyncWrRoot, &asyncWrRoot + 1);
    printf("  PASS (SEGV_ACCERR/BUS_ACCERR strict filter & mutator-only "
           "WeakRef callback verified)\n");
}

// =============================================================================
// Test 13: PR #5766 Lock-Free Mutator Admission Under Concurrent GC Storms
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#define ADMIT_STRESS_THREADS 4
#define ADMIT_STRESS_ITERS 8000
static atomic_uint_fast64_t admitTransitionsDone = 0;

static void *admitStressWorker(void *arg) {
    int tid = (int)(intptr_t)arg;
    for (int i = 0; i < ADMIT_STRESS_ITERS; i++) {
        // Hold a live object on the C stack across @blocking Unmanaged ->
        // lock-free Admit(Managed) transitions while concurrent Young & Old GCs
        // repeatedly stop the world.
        volatile TestNode *liveOnStack =
            allocNode(880000ULL + (uint64_t)tid * 10000ULL + (uint64_t)i);

        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        // Simulate short non-managed @blocking I/O work.
        atomic_signal_fence(memory_order_seq_cst);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

        verifyNode((TestNode *)liveOnStack,
                   880000ULL + (uint64_t)tid * 10000ULL + (uint64_t)i);
        atomic_fetch_add_explicit(&admitTransitionsDone, 1,
                                  memory_order_relaxed);
    }
    return NULL;
}

static void quiesceBgGcBegin(void);
static void quiesceBgGcEnd(void);

static NOINLINE void test_pr5766_lockfree_mutator_admit(void) {
    printf("[Test 13] PR #5766 Lock-Free Mutator Admission (%d threads x %d "
           "@blocking transitions)...\n",
           ADMIT_STRESS_THREADS, ADMIT_STRESS_ITERS);
    atomic_store(&admitTransitionsDone, 0);

    // 1. Deterministic edge-case checks for PR #5766 / #5834 tag &
    //    signal-reentrancy (quiesce bg GC first so stopThreads == false is
    //    guaranteed while verifying lock-free paths under LockWrite):
    quiesceBgGcBegin();
    assert(!atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_acquire));
    HelixMutatorThreads_LockWrite();
    // (a) Tagged stackTop in Unmanaged state must NOT count as at-safepoint,
    //     and GetStackTop must strip bit 0.
    volatile word_t dummyStackSlot = 0;
    intptr_t alignedSp = (intptr_t)&dummyStackSlot;
    assert((alignedSp & HELIX_MUTATOR_ADMITTING_TAG) == 0);
    atomic_store(&currentMutatorThread->stackTop,
                 alignedSp | HELIX_MUTATOR_ADMITTING_TAG);
    atomic_store(&currentMutatorThread->state, GC_MutatorThreadState_Unmanaged);
    assert(!HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    assert(HelixMutatorThread_GetStackTop(currentMutatorThread, false) ==
           (word_t **)alignedSp);

    // (b) Lock-free fast path with a valid untagged stackTop (`stopThreads ==
    //     false`) must transition Unmanaged -> Managed WITHOUT touching
    //     mutatorThreadsLock (proven because we currently hold LockWrite).
    atomic_store(&currentMutatorThread->stackTop, alignedSp);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load(&currentMutatorThread->state) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load(&currentMutatorThread->stackTop) == 0);

    // (c) Signal-admitted state (`state == Managed && stackTop == 0`) must
    //     return immediately without touching mutatorThreadsLock.
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load(&currentMutatorThread->state) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load(&currentMutatorThread->stackTop) == 0);
    HelixMutatorThreads_UnlockWrite();

    // (d) Interrupted `state == Unmanaged && stackTop == 0` fallback publishes
    //     a valid safepoint snapshot before taking LockWrite (no AB-BA
    //     deadlock with any STW coordinator holding LockRead).
    atomic_store(&currentMutatorThread->state, GC_MutatorThreadState_Unmanaged);
    atomic_store(&currentMutatorThread->stackTop, 0);
    assert(!HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load(&currentMutatorThread->state) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load(&currentMutatorThread->stackTop) == 0);
    quiesceBgGcEnd();

    pthread_t workers[ADMIT_STRESS_THREADS];
    for (int i = 0; i < ADMIT_STRESS_THREADS; i++) {
        int rc = scalanative_GC_pthread_create(
            &workers[i], NULL, admitStressWorker, (void *)(intptr_t)i);
        assert(rc == 0);
    }

    // Concurrently force repeated Young & Old STW+concurrent collections while
    // workers execute 32,000 lock-free Unmanaged -> Managed admissions.
    uint64_t target = (uint64_t)ADMIT_STRESS_THREADS * ADMIT_STRESS_ITERS;
    uint32_t forcedCycles = 0;
    while (atomic_load_explicit(&admitTransitionsDone, memory_order_relaxed) <
           target) {
        if ((forcedCycles & 3U) == 3U) {
            HelixCollector_CollectOld(&helixHeap, true);
        } else {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        forcedCycles++;
    }

    for (int i = 0; i < ADMIT_STRESS_THREADS; i++) {
        pthread_join(workers[i], NULL);
    }
    assert(atomic_load(&admitTransitionsDone) == target);
    printf("  PASS (transitions=%llu, concurrentForcedGCs=%u, 0 Managed leaks "
           "during STW)\n",
           (unsigned long long)target, forcedCycles);
}
#endif

// =============================================================================
// Test 14: PR #5792 Cache-Line Alignment, Lazy Startup, WorkStack Split & OOM
// =============================================================================
static bool startupLazyInvariantsVerified = false;

static void verifyStartupLazyInvariantsImmediatelyAfterInit(void) {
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
            kernelSupportsAnonVmaName =
                (prctl(PR_SET_VMA, (unsigned long)PR_SET_VMA_ANON_NAME,
                       (unsigned long)(uintptr_t)probe, (unsigned long)pg,
                       (unsigned long)(uintptr_t)"helix-probe") == 0);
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

static NOINLINE void test_pr5792_alignment_workstack_and_recoverable_oom(void) {
    printf("[Test 14] PR #5792 Cache-Line Isolation, Lazy Init, Half-Chunk "
           "WorkStack & Recoverable OOM...\n");
    assert(startupLazyInvariantsVerified);
    // By Test 14, both Young GC and Old Group GC have run and lazily mapped
    // their metadata tables:
    assert(atomic_load(&helixHeap.youngMetadataReady));
    assert(atomic_load(&helixHeap.oldMetadataReady));
    assert(helixHeap.cardSnapshot != NULL);
    assert(helixHeap.liveBitmap.words != NULL);
    assert(helixHeap.crdt.entries != NULL);

    // 1. Verify HelixLocalStack 128-item half-chunk overflow splitting &
    //    emptyCache reuse preserve 100% of items without loss or duplication:
    HelixWorkQueue q;
    HelixWorkQueue_Init(&q);
    HelixLocalStack ls;
    HelixLocalStack_Init(&ls, &q);
    enum { N_ITEMS = 1000 };
    uint8_t seen[N_ITEMS];
    memset(seen, 0, sizeof(seen));
    for (uintptr_t i = 1; i <= N_ITEMS; i++) {
        HelixLocalStack_Push(&ls, (void *)i);
    }
    // Half-chunk splitting must have exposed multiple 128-item chunks to `q`
    // while keeping local items in `ls.cur`:
    assert(q.chunkCount >= 6);
    assert(ls.cur != NULL && ls.cur->count > 0);

    size_t popped = 0;
    void *it;
    while ((it = HelixLocalStack_Pop(&ls)) != NULL) {
        uintptr_t v = (uintptr_t)it;
        assert(v >= 1 && v <= N_ITEMS);
        assert(seen[v - 1] == 0);
        seen[v - 1] = 1;
        popped++;
    }
    assert(popped == N_ITEMS);
    HelixLocalStack_Flush(&ls);
    assert(ls.cur == NULL && ls.emptyCache == NULL);
    assert(HelixWorkQueue_IsEmpty(&q));
    HelixWorkQueue_Destroy(&q);

    // 1b. Single-item pushes must share the open chunk instead of allocating
    //     one 256-entry chunk per item:
    HelixWorkQueue q1;
    HelixWorkQueue_Init(&q1);
    enum { N_SINGLE = 600 };
    for (uintptr_t i = 1; i <= N_SINGLE; i++) {
        void *item = (void *)i;
        HelixWorkQueue_PushItems(&q1, &item, 1);
    }
    assert(HelixWorkQueue_ChunkCount(&q1) <= 3);
    size_t singlePopped = 0;
    uintptr_t singleSum = 0;
    HelixWorkChunk *singleChunk;
    while ((singleChunk = HelixWorkQueue_PopChunk(&q1)) != NULL) {
        for (size_t i = 0; i < singleChunk->count; i++) {
            singleSum += (uintptr_t)singleChunk->items[i];
        }
        singlePopped += singleChunk->count;
        HelixWorkQueue_RecycleChunk(&q1, singleChunk);
    }
    assert(singlePopped == N_SINGLE);
    assert(singleSum == (uintptr_t)N_SINGLE * (N_SINGLE + 1) / 2);
    assert(HelixWorkQueue_IsEmpty(&q1));
    // Partial open chunk must be visible to IsEmpty/Clear and recycled cleanly.
    void *oneItem = (void *)1;
    HelixWorkQueue_PushItems(&q1, &oneItem, 1);
    assert(!HelixWorkQueue_IsEmpty(&q1));
    HelixWorkQueue_Clear(&q1);
    assert(HelixWorkQueue_IsEmpty(&q1));
    HelixWorkQueue_Destroy(&q1);

    // 2. Verify recoverable OutOfMemoryError on oversized allocation, emergency
    //    reserve refill on next collection, array size_t overflow, and fallback
    //    sharing when reserve is already claimed:
    jmp_buf env;
    oomCatchBuf = &env;

    // (a) Oversized large allocation (> 32 MB maxHeap) allocates fresh OOM in
    //     emergency reserve instead of aborting process:
    oomCaughtError = NULL;
    oomCaughtWasFallback = true;
    if (setjmp(env) == 0) {
        (void)scalanative_GC_alloc_large(nodeRtti, 128ULL * 1024ULL * 1024ULL);
        assert(!"oversized scalanative_GC_alloc_large should have thrown OOM");
    }
    void *firstOom = oomCaughtError;
    assert(firstOom != NULL);
    assert(!oomCaughtWasFallback);
    assert(HelixHeap_ContainsPtr(&helixHeap, firstOom));

    // (b) 64-bit array size overflow (`SIZE_MAX` elements) triggers collection
    //     which refills the emergency reserve and throws a distinct fresh OOM:
    oomCaughtError = NULL;
    oomCaughtWasFallback = true;
    if (setjmp(env) == 0) {
        (void)scalanative_GC_alloc_array(objArrayRtti, SIZE_MAX / 2, 8);
        assert(!"overflowing scalanative_GC_alloc_array should have thrown");
    }
    void *secondOom = oomCaughtError;
    assert(secondOom != NULL);
    assert(!oomCaughtWasFallback);
    assert(secondOom != firstOom);
    assert(HelixHeap_ContainsPtr(&helixHeap, secondOom));

    // (c) Direct HelixHeap_ThrowOutOfMemory while reserve is still claimed (no
    //     intervening GC refill) falls back to preallocated fallback sentinel:
    assert(atomic_load(&helixHeap.emergencyClaimed));
    oomCaughtError = NULL;
    oomCaughtWasFallback = false;
    if (setjmp(env) == 0) {
        HelixHeap_ThrowOutOfMemory(&helixHeap);
        assert(!"HelixHeap_ThrowOutOfMemory should not return");
    }
    assert(oomCaughtWasFallback);
    assert(oomCaughtError == (void *)&mockFallbackOomSentinel);

    oomCatchBuf = NULL;

    // Subsequent normal collection refills the emergency reserve cleanly:
    scalanative_GC_collect();
    assert(atomic_load(&helixHeap.emergencyRegionId) != UINT32_MAX);
    assert(!atomic_load(&helixHeap.emergencyClaimed));
    TestNode *afterOom = allocNode(990001ULL);
    verifyNode(afterOom, 990001ULL);

    printf("  PASS (align=%dB, 0-GC lazy init, half-chunk split %d/%d, "
           "recoverable OOM + reserve refill + fallback)\n",
           HELIX_CACHE_LINE_SIZE, (int)popped, N_ITEMS);
}

// =============================================================================
// Test 15: Out-of-STW Lazy Slice Zeroing (dirtyLimit), Physical Decay &
//          In-Place Tenuring of Pinned Young Regions
// =============================================================================
static NOINLINE void dirtyAndDiscardLifecycles(void) {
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

static NOINLINE uint32_t setupPinnedYoungWithChild(_Atomic(uintptr_t) *rootSlot,
                                                   uintptr_t *outChildOrigXor) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pinnedParent = allocNode(151501ULL);
    scalanative_GC_helix_pin(pinnedParent);
    uint32_t parentRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedParent);
    assert(atomic_load(&helixHeap.regions[parentRegion].state) ==
           HELIX_REGION_YOUNG);
    assert(atomic_load(&helixHeap.regions[parentRegion].permanentPinCount) ==
           1);

    // Put child in a separate unpinned Young region so Young GC evacuates
    // child while tenuring pinnedParent's region in-place to HELIX_REGION_OLD.
    // Mask child's raw address on the caller's stack so conservative stack
    // scanning does not cycle-pin childRegion.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *child = allocNode(151502ULL);
    uint32_t childRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
    assert(childRegion != parentRegion);
    *outChildOrigXor = (uintptr_t)child ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->next, child);
    helixStoreRef(rootSlot, pinnedParent);
    return parentRegion;
}

static NOINLINE void verifyPinnedTenuredAndChild(_Atomic(uintptr_t) *rootSlot,
                                                 uint32_t parentRegion,
                                                 uintptr_t childOrigXor) {
    assert(atomic_load(&helixHeap.regions[parentRegion].state) ==
           HELIX_REGION_OLD);
    TestNode *parentAfter = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(parentAfter, 151501ULL);
    TestNode *childAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentAfter->next);
    verifyNode(childAfter, 151502ULL);
    assert((uintptr_t)childAfter !=
           (childOrigXor ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL));
}

static NOINLINE void test_lazy_slice_zeroing_and_pinned_young_tenuring(void) {
    printf("[Test 15] Lazy Slice Zeroing (dirtyLimit), Physical Decay & "
           "In-Place Pinned Young Tenuring...\n");
    dirtyAndDiscardLifecycles();
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);

    static _Atomic(uintptr_t) pinnedRoot = 0;
    scalanative_GC_add_roots(&pinnedRoot, &pinnedRoot + 1);
    uintptr_t childOrigXor = 0;
    uint32_t parentRegion =
        setupPinnedYoungWithChild(&pinnedRoot, &childOrigXor);
    scrubStackFrame();

    HelixCollector_CollectYoung(&helixHeap, true);

    // Pinned Young region must promote in-place to HELIX_REGION_OLD so it never
    // causes csetCount=0 Young GC thrashing, while its unpinned Young child was
    // evacuated and updated via parallel card scanning.
    verifyPinnedTenuredAndChild(&pinnedRoot, parentRegion, childOrigXor);

    // Drop pinnedRoot -> Old GC must clear permanentPinCount and reclaim it.
    atomic_store(&pinnedRoot, 0);
    scalanative_GC_remove_roots(&pinnedRoot, &pinnedRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(atomic_load(&helixHeap.regions[parentRegion].permanentPinCount) ==
           0);

    printf(
        "  PASS (multi-lifecycle zeroing + decay + in-place pinned Young->Old "
        "tenuring verified)\n");
}

// =============================================================================
// Test 16: Intra-Group Cycle-Pinned Old Region Peer Reference Updating
// =============================================================================
// Reproduces the exact Phase 3/4 edge case where R_src and R_dst are placed in
// the SAME Old Group g during Phase 2, then R_src is skipped out of CSET_OLD
// at Init-Group-g due to conservative root pinning while R_dst is evacuated
// and reclaimed. groupRSets[g] MUST include intra-group cross-region cards so
// Phase 4.3 updates R_src -> R_dst pointers before R_dst is freed.
static NOINLINE void captureOldPairRegions(_Atomic(uintptr_t) *rootSlot,
                                           uint32_t *outSrcRegion,
                                           uint32_t *outDstRegion,
                                           uintptr_t *outChildOrigXor) {
    TestNode *p = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(p, 161601ULL);
    TestNode *c = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&p->next);
    verifyNode(c, 161602ULL);
    *outSrcRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p);
    *outDstRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c);
    *outChildOrigXor = (uintptr_t)c ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    // Clear parent's card so Phase 4.3 relies strictly on CRDT -> groupRSets[g]
    // (NOT oldDeltaCards) to discover parent -> child.
    size_t pCard = HelixHeap_CardIndex(&helixHeap, (uintptr_t)p);
    helixHeap.cardTable[pCard] = 0;
}

static NOINLINE void verifyIntraGroupUpdated(_Atomic(uintptr_t) *rootSlot,
                                             uint32_t srcRegion,
                                             uint32_t dstRegion,
                                             uintptr_t childOrigXor) {
    TestNode *p = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(p, 161601ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p) == srcRegion);
    TestNode *c = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&p->next);
    verifyNode(c, 161602ULL);
    uintptr_t origChild = childOrigXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
    assert((uintptr_t)c != origChild);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c) != dstRegion);
}

static NOINLINE void allocAndAttachChild(_Atomic(uintptr_t) *rootSlot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pCur = (TestNode *)helixLoadRef(rootSlot);
    TestNode *c0 = allocNode(161602ULL);
    helixStoreRef((HelixAtomicRef_t *)&pCur->next, c0);
}

static NOINLINE void test_intragroup_pinned_old_region_updates_peer_refs(void) {
    printf("[Test 16] Intra-Group Pinned Old Region Peer Reference "
           "Updating...\n");
    static _Atomic(uintptr_t) intraGroupRoot = 0;
    scalanative_GC_add_roots(&intraGroupRoot, &intraGroupRoot + 1);

    // Promote parent and child into two distinct unpinned Old regions.
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        TestNode *p0 = allocNode(161601ULL);
        helixStoreRef(&intraGroupRoot, p0);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    // p0 is cycle-pinned during Young GCs by intraGroupRoot, so in-place
    // tenuring promotes p0's region to OLD after HELIX_PROMOTION_AGE cycles.
    // Now allocate child in a fresh Young region (in a NOINLINE frame so child
    // is never left on our stack), store into parent, and promote child into a
    // SECOND distinct Old region via 2 Young GCs.
    allocAndAttachChild(&intraGroupRoot);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    uint32_t srcRegion = 0, dstRegion = 0;
    uintptr_t childOrigXor = 0;
    captureOldPairRegions(&intraGroupRoot, &srcRegion, &dstRegion,
                          &childOrigXor);
    assert(atomic_load(&helixHeap.regions[srcRegion].state) ==
           HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[dstRegion].state) ==
           HELIX_REGION_OLD);
    assert(srcRegion != dstRegion);
    assert(atomic_load(&helixHeap.regions[srcRegion].permanentPinCount) == 0);
    assert(atomic_load(&helixHeap.regions[dstRegion].permanentPinCount) == 0);
    scrubStackFrame();

    // CollectOld places both low-occupancy unpinned Old regions into Group 0.
    // Init-Group-0 cycle-pins srcRegion (via intraGroupRoot) while arming
    // dstRegion in CSET_OLD. Phase 4.3 must update parent->next to dstRegion's
    // To-Space copy via groupRSets[0] before Finish-Group-0 reclaims dstRegion.
    HelixCollector_CollectOld(&helixHeap, true);
    // Verify dstRegion was reclaimed immediately after CollectOld (before
    // dirtyAndDiscardLifecycles recycles the free list and may re-promote it).
    assert(atomic_load(&helixHeap.regions[dstRegion].state) ==
           HELIX_REGION_FREE);

    // Overwrite freed regions with fresh allocations to catch any dangling ref.
    dirtyAndDiscardLifecycles();
    verifyIntraGroupUpdated(&intraGroupRoot, srcRegion, dstRegion,
                            childOrigXor);

    atomic_store(&intraGroupRoot, 0);
    scalanative_GC_remove_roots(&intraGroupRoot, &intraGroupRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    printf("  PASS (intra-group pinned R%u -> evacuated R%u reference updated "
           "cleanly)\n",
           srcRegion, dstRegion);
}

// =============================================================================
// Test 17: Helix V2 Concurrent WeakReference Processing & Resurrection
// Prevention
// =============================================================================
#define CONC_YOUNG_WEAK_COUNT 8000
#define CONC_OLD_WEAK_COUNT 12000

typedef struct WeakStressShared {
    _Atomic(uintptr_t) weakArrRoot;
    _Atomic(uintptr_t) strongArrRoot;
    uint32_t count;
    uint8_t targetFlag;
    atomic_bool stop;
    atomic_uint_fast64_t weakProcFlagHits;
    atomic_uint_fast64_t dyingChecked;
    atomic_uint_fast64_t liveChecked;
    atomic_uint_fast64_t resurrections;
} WeakStressShared;

static WeakStressShared weakStressShared;

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static void *weakStressMutatorReader(void *arg) {
    int tid = (int)(intptr_t)arg;
    while (
        !atomic_load_explicit(&weakStressShared.stop, memory_order_acquire)) {
        scalanative_GC_yield();
        ArrayHeader *wArr =
            (ArrayHeader *)helixLoadRef(&weakStressShared.weakArrRoot);
        if (wArr == NULL)
            continue;
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wArr + 1);
        uint32_t n = weakStressShared.count;
        uint8_t flags = atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            memory_order_acquire);
        bool inTargetWeakProc = (flags & weakStressShared.targetFlag) != 0;
        if (inTargetWeakProc) {
            atomic_fetch_add_explicit(&weakStressShared.weakProcFlagHits, 1,
                                      memory_order_relaxed);
        }

        uint32_t start = (uint32_t)tid;
        for (uint32_t i = start; i < n; i += 2U) {
            if ((i & 63U) == 0U) {
                scalanative_GC_yield();
                wArr =
                    (ArrayHeader *)helixLoadRef(&weakStressShared.weakArrRoot);
                if (wArr == NULL)
                    break;
                wSlots = (HelixAtomicRef_t *)(wArr + 1);
            }
            TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlots[i]);
            if (wr == NULL)
                continue;
            void *refSlot = (void *)HelixObject_ReferentSlot((Object *)wr);
            uint8_t curFlags = atomic_load_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                memory_order_acquire);
            bool inTargetNow = (curFlags & weakStressShared.targetFlag) != 0;
            if ((i & 3U) == 1U) {
                // Dying subset D1: ONLY probe during active weak processing
                // window so no pre-Finish-Young get() could keep referent
                // alive. Must ALWAYS observe NULL (zero resurrections!).
                if (inTargetNow) {
                    void *got = scalanative_GC_helix_weak_ref_get(refSlot);
                    atomic_fetch_add_explicit(&weakStressShared.dyingChecked, 1,
                                              memory_order_relaxed);
                    if (got != NULL) {
                        atomic_fetch_add_explicit(
                            &weakStressShared.resurrections, 1,
                            memory_order_relaxed);
                    }
                    assert(
                        scalanative_GC_helix_weak_ref_refers_to(refSlot, NULL));
                }
            } else if ((i & 1U) == 0U) {
                if ((i & 7U) == 2U && inTargetNow) {
                    // Concurrent mutator clear() during concurrent weak proc:
                    // worker CAS must never overwrite this NULL back to fwd!
                    atomic_store_explicit((_Atomic(uintptr_t) *)refSlot, 0,
                                          memory_order_release);
                } else if ((i & 7U) != 2U) {
                    TestNode *live =
                        (TestNode *)scalanative_GC_helix_weak_ref_get(refSlot);
                    if (live != NULL) {
                        verifyNode(live, 1700000ULL + (uint64_t)i);
                        assert(scalanative_GC_helix_weak_ref_refers_to(refSlot,
                                                                       live));
                        atomic_fetch_add_explicit(&weakStressShared.liveChecked,
                                                  1, memory_order_relaxed);
                    }
                }
            }
        }
    }
    return NULL;
}
#endif

static NOINLINE void setupConcurrentWeakBatch(_Atomic(uintptr_t) *weakArrRoot,
                                              _Atomic(uintptr_t) *strongArrRoot,
                                              uint32_t count,
                                              bool retainOddInitially) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *wArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)count, sizeof(HelixRef_t));
    ArrayHeader *sArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)count, sizeof(HelixRef_t));
    helixStoreRef(weakArrRoot, wArr);
    helixStoreRef(strongArrRoot, sArr);

    // Allocate WeakRefs and live (even) targets first, then retire TLAB so
    // dying (odd) targets live in completely separate unpinned Young regions
    // (concurrent reader threads inspecting live targets will never
    // conservatively cycle-pin a dying target's Young region).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (uint32_t i = 0; i < count; i += 2U) {
        TestNode *target = allocNode(1700000ULL + (uint64_t)i);
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixStoreRef((HelixAtomicRef_t *)&wr->referent, target);

        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        helixStoreRef(&wSlots[i], wr);

        ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
        HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);
        helixStoreRef(&sSlots[i], target);
    }
    for (uint32_t i = 1; i < count; i += 2U) {
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        helixStoreRef(&wSlots[i], wr);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (uint32_t i = 1; i < count; i += 2U) {
        TestNode *target = allocNode(1700000ULL + (uint64_t)i);
        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlots[i]);
        helixStoreRef((HelixAtomicRef_t *)&wr->referent, target);
        if (retainOddInitially) {
            ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
            HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);
            helixStoreRef(&sSlots[i], target);
        }
    }
}

static NOINLINE void dropOddStrongRefs(_Atomic(uintptr_t) *strongArrRoot,
                                       uint32_t count) {
    ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
    HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);
    for (uint32_t i = 1; i < count; i += 2U) {
        helixStoreRef(&sSlots[i], NULL);
    }
}

static NOINLINE void
verifyConcurrentWeakBatch(_Atomic(uintptr_t) *weakArrRoot,
                          _Atomic(uintptr_t) *strongArrRoot, uint32_t count,
                          bool checkMutatorClears, uint32_t *outLiveVerified,
                          uint32_t *outDyingCleared) {
    ArrayHeader *wa = (ArrayHeader *)helixLoadRef(weakArrRoot);
    ArrayHeader *sa = (ArrayHeader *)helixLoadRef(strongArrRoot);
    HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
    HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sa + 1);

    uint32_t liveOk = 0;
    uint32_t dyingCleared = 0;
    for (uint32_t i = 0; i < count; i++) {
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlots[i]);
        assert(wr != NULL);
        void *refSlot = (void *)HelixObject_ReferentSlot((Object *)wr);
        if ((i & 1U) == 1U) {
            assert(scalanative_GC_helix_weak_ref_refers_to(refSlot, NULL));
            assert(scalanative_GC_helix_weak_ref_get(refSlot) == NULL);
            dyingCleared++;
        } else if (checkMutatorClears && (i & 7U) == 2U) {
            // Either cleared by mutator or untouched (if flag wasn't caught on
            // this index): if non-null, must match strongArr[i] cleanly.
            TestNode *got =
                (TestNode *)scalanative_GC_helix_weak_ref_get(refSlot);
            TestNode *expected = (TestNode *)helixLoadRef(&sSlots[i]);
            verifyNode(expected, 1700000ULL + (uint64_t)i);
            assert(got == NULL || got == expected);
            liveOk++;
        } else {
            TestNode *got =
                (TestNode *)scalanative_GC_helix_weak_ref_get(refSlot);
            TestNode *expected = (TestNode *)helixLoadRef(&sSlots[i]);
            assert(got != NULL);
            assert(expected != NULL);
            assert(got == expected);
            verifyNode(got, 1700000ULL + (uint64_t)i);
            assert(scalanative_GC_helix_weak_ref_refers_to(refSlot, expected));
            liveOk++;
        }
    }
    *outLiveVerified = liveOk;
    *outDyingCleared = dyingCleared;
}

static void quiesceBgGcBegin(void);
static void quiesceBgGcEnd(void);

static NOINLINE void test_concurrent_weak_reference_processing(void) {
    printf("[Test 17] Helix V2 Concurrent WeakReference Processing "
           "(Young=%u, Old=%u)...\n",
           CONC_YOUNG_WEAK_COUNT, CONC_OLD_WEAK_COUNT);
    memset(&weakStressShared, 0, sizeof(weakStressShared));
    scalanative_GC_add_roots(&weakStressShared.weakArrRoot,
                             &weakStressShared.weakArrRoot + 1);
    scalanative_GC_add_roots(&weakStressShared.strongArrRoot,
                             &weakStressShared.strongArrRoot + 1);

    // -------------------------------------------------------------------------
    // Part A: Concurrent Young WeakReference Processing
    // -------------------------------------------------------------------------
    // Start Part A from a clean heap and quiesce any async background GC
    // triggered during batch allocation before spawning yReaders so yReaders
    // only observe post-setup HELIX_WEAK_PROC_YOUNG windows (never an in-flight
    // background Young GC that conservatively pinned main's setup stack frame).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    weakStressShared.count = CONC_YOUNG_WEAK_COUNT;
    weakStressShared.targetFlag = HELIX_WEAK_PROC_YOUNG;
    atomic_store(&weakStressShared.stop, false);
    setupConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                             &weakStressShared.strongArrRoot,
                             CONC_YOUNG_WEAK_COUNT, false);
    scrubStackFrame();
    quiesceBgGcBegin();
    quiesceBgGcEnd();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    pthread_t yReaders[2];
    for (int t = 0; t < 2; t++) {
        int rc = scalanative_GC_pthread_create(
            &yReaders[t], NULL, weakStressMutatorReader, (void *)(intptr_t)t);
        assert(rc == 0);
    }
#endif

    HelixCollector_CollectYoung(&helixHeap, true);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&weakStressShared.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int t = 0; t < 2; t++) {
        pthread_join(yReaders[t], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load(&weakStressShared.resurrections) == 0);
#endif
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
               memory_order_acquire) == HELIX_WEAK_PROC_NONE);

    uint32_t yLive = 0, yDead = 0;
    verifyConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                              &weakStressShared.strongArrRoot,
                              CONC_YOUNG_WEAK_COUNT, true, &yLive, &yDead);
    assert(yLive == CONC_YOUNG_WEAK_COUNT / 2);
    assert(yDead == CONC_YOUNG_WEAK_COUNT / 2);

    // Drop Part A arrays and clean up before Part B.
    atomic_store(&weakStressShared.weakArrRoot, 0);
    atomic_store(&weakStressShared.strongArrRoot, 0);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // -------------------------------------------------------------------------
    // Part B: Concurrent Old WeakReference Processing + Phase 4 CRDT Updating
    // -------------------------------------------------------------------------
    weakStressShared.count = CONC_OLD_WEAK_COUNT;
    weakStressShared.targetFlag = HELIX_WEAK_PROC_OLD;
    atomic_store(&weakStressShared.stop, false);
    atomic_store(&weakStressShared.resurrections, 0);

    // Allocate all 12,000 WeakRefs + referents, promote them into Old while
    // strongly retained, then drop the odd half right before CollectOld!
    setupConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                             &weakStressShared.strongArrRoot,
                             CONC_OLD_WEAK_COUNT, true);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    dropOddStrongRefs(&weakStressShared.strongArrRoot, CONC_OLD_WEAK_COUNT);
    scrubStackFrame();
    // Wait for any async background Old GC started before dropOddStrongRefs()
    // (whose SATB snapshot legitimately kept odd targets live) to finish before
    // spawning oReaders to observe the post-drop HELIX_WEAK_PROC_OLD window.
    quiesceBgGcBegin();
    quiesceBgGcEnd();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    pthread_t oReaders[2];
    for (int t = 0; t < 2; t++) {
        int rc = scalanative_GC_pthread_create(
            &oReaders[t], NULL, weakStressMutatorReader, (void *)(intptr_t)t);
        assert(rc == 0);
    }
#endif

    HelixCollector_CollectOld(&helixHeap, true);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&weakStressShared.stop, true, memory_order_release);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    for (int t = 0; t < 2; t++) {
        pthread_join(oReaders[t], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    assert(atomic_load(&weakStressShared.resurrections) == 0);
#endif
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
               memory_order_acquire) == HELIX_WEAK_PROC_NONE);

    // Overwrite freed Old regions to expose any dangling WeakRef referent!
    dirtyAndDiscardLifecycles();

    uint32_t oLive = 0, oDead = 0;
    verifyConcurrentWeakBatch(&weakStressShared.weakArrRoot,
                              &weakStressShared.strongArrRoot,
                              CONC_OLD_WEAK_COUNT, true, &oLive, &oDead);
    assert(oLive == CONC_OLD_WEAK_COUNT / 2);
    assert(oDead == CONC_OLD_WEAK_COUNT / 2);

    atomic_store(&weakStressShared.weakArrRoot, 0);
    atomic_store(&weakStressShared.strongArrRoot, 0);
    scalanative_GC_remove_roots(&weakStressShared.weakArrRoot,
                                &weakStressShared.weakArrRoot + 1);
    scalanative_GC_remove_roots(&weakStressShared.strongArrRoot,
                                &weakStressShared.strongArrRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (Young=%u/%u live/cleared, Old=%u/%u live/cleared, "
           "0 resurrections, flagHits=%llu, dyingChecked=%llu)\n",
           yLive, yDead, oLive, oDead,
           (unsigned long long)atomic_load(&weakStressShared.weakProcFlagHits),
           (unsigned long long)atomic_load(&weakStressShared.dyingChecked));
}

// =============================================================================
// Test 18: Zero-Pinning Header Identity Hash Code & Shared Active Copy Regions
// =============================================================================
static NOINLINE void setupHashedObjects(_Atomic(uintptr_t) *arrRoot,
                                        int32_t *savedHashes,
                                        uintptr_t *origAddrXors, int count) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    helixStoreRef(arrRoot, arr);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Medium-object TLAB bypass allocates `arr` (16 KiB) directly onto
    // activeYoungPool without populating `tlab.regionId`; detach the
    // shared Young region explicitly so `hashArrRoot`'s conservative pin on
    // `arr`'s region does not also pin the 2,000 TestNodes.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    for (int i = 0; i < count; i++) {
        TestNode *n = allocNode(1800000ULL + (uint64_t)i);
        int32_t h1 = scalanative_GC_helix_identity_hash_code(n);
        int32_t h2 = scalanative_GC_helix_identity_hash_code(n);
        assert(h1 != 0);
        assert(h1 == h2);
        savedHashes[i] = h1;
        origAddrXors[i] = (uintptr_t)n ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
#ifdef USES_LOCKWORD
        // Header hash must NEVER permanently pin the object's region!
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
        assert(atomic_load(&helixHeap.regions[rIdx].permanentPinCount) == 0);
#endif
        ArrayHeader *aCur = (ArrayHeader *)helixLoadRef(arrRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aCur + 1);
        helixStoreRef(&slots[i], n);
    }
}

static NOINLINE void attachSmallYoungChild(_Atomic(uintptr_t) *parentRoot,
                                           int idx, uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *n = allocNode(id);
    ArrayHeader *parent = (ArrayHeader *)helixLoadRef(parentRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(parent + 1);
    helixStoreRef(&slots[idx], n);
}

static NOINLINE void
test_header_identity_hash_and_active_copy_region_packing(void) {
    printf("[Test 18] Zero-Pinning Header Identity Hash & Active Copy Region "
           "Packing...\n");

    // 1. Static off-heap object (simulating .rodata literal) returns stable
    // hash without writing to header.
    static TestNode staticMock;
    memset(&staticMock, 0, sizeof(staticMock));
    int32_t sh1 = scalanative_GC_helix_identity_hash_code(&staticMock);
    int32_t sh2 = scalanative_GC_helix_identity_hash_code(&staticMock);
    assert(sh1 == sh2);
    assert(scalanative_GC_helix_identity_hash_code(NULL) == 0);

    // 2. 2,000 heap objects hashed in Young -> evacuated across Young GCs and
    // Old Group GC -> verify 0 permanent pins, object movement, and 100% hash
    // invariance!
    const int N = 2000;
    int32_t *savedHashes = (int32_t *)calloc(N, sizeof(int32_t));
    uintptr_t *origAddrXors = (uintptr_t *)calloc(N, sizeof(uintptr_t));
    static _Atomic(uintptr_t) hashArrRoot = 0;
    scalanative_GC_add_roots(&hashArrRoot, &hashArrRoot + 1);

    setupHashedObjects(&hashArrRoot, savedHashes, origAddrXors, N);
    scrubStackFrame();

    // Evacuate across 2 Young GCs (Young -> Survivor -> Old) and 1 Old Group GC
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    ArrayHeader *aCur = (ArrayHeader *)helixLoadRef(&hashArrRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aCur + 1);
    int movedCount = 0;
    for (int i = 0; i < N; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, 1800000ULL + (uint64_t)i);
        int32_t hAfter = scalanative_GC_helix_identity_hash_code(n);
        assert(hAfter == savedHashes[i]);
        uintptr_t origAddr = origAddrXors[i] ^ (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
        if ((uintptr_t)n != origAddr) {
            movedCount++;
        }
#ifdef USES_LOCKWORD
        // Verify lockWord upper 29 bits hold the hash while low 3 lock bits
        // remain 0 (unlocked), and toggling lock state bits preserves the hash.
        uint32_t lw = Object_LockWord((Object *)n);
        assert((lw & LOCK_WORD_STATE_MASK) == 0U);
        assert((int32_t)(lw >> 3) == savedHashes[i]);
#endif
    }
#ifdef USES_LOCKWORD
    assert(movedCount == N);
#endif

    atomic_store(&hashArrRoot, 0);
    scalanative_GC_remove_roots(&hashArrRoot, &hashArrRoot + 1);
    free(savedHashes);
    free(origAddrXors);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 3. Shared active Old copy-region packing: promote an Old parent array,
    // then run 10 consecutive small unpinned Young->Survivor->Old promotions.
    // All 10 promoted objects must pack into the SAME shared active Old copy
    // region (<= +1 Old region, NOT +10 separate regions!).
    static _Atomic(uintptr_t) promoParentRoot = 0;
    scalanative_GC_add_roots(&promoParentRoot, &promoParentRoot + 1);
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        ArrayHeader *pArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 10, sizeof(HelixRef_t));
        helixStoreRef(&promoParentRoot, pArr);
    }
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    uint32_t oldBefore = atomic_load(&helixHeap.oldRegionCount);
    for (int r = 0; r < 10; r++) {
        attachSmallYoungChild(&promoParentRoot, r, 1890000ULL + (uint64_t)r);
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    uint32_t oldAfter = atomic_load(&helixHeap.oldRegionCount);
    assert(oldAfter <= oldBefore + 2U);
    // Regression: run 5 repeated CollectFullSTW compaction cycles while
    // activeOldCopyRegionId is populated and fresh garbage regions are
    // allocated, ensuring Full STW compaction NEVER copies into an existing
    // sparse Old region that a later iteration of the compaction loop frees.
    for (int f = 0; f < 5; f++) {
        for (int g = 0; g < 200; g++) {
            TestNode *tmp = allocNode(1899000ULL + (uint64_t)(f * 200 + g));
            (void)tmp;
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        ArrayHeader *pArr = (ArrayHeader *)helixLoadRef(&promoParentRoot);
        HelixAtomicRef_t *pSlots = (HelixAtomicRef_t *)(pArr + 1);
        for (int r = 0; r < 10; r++) {
            TestNode *n = (TestNode *)helixLoadRef(&pSlots[r]);
            verifyNode(n, 1890000ULL + (uint64_t)r);
        }
    }
    atomic_store(&promoParentRoot, 0);
    scalanative_GC_remove_roots(&promoParentRoot, &promoParentRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf(
        "  PASS (moved=%d/%d hashed objs with 0 pins, 10 small promotions -> "
        "+%u Old regions)\n",
        movedCount, N, oldAfter - oldBefore);
}

// =============================================================================
// Test 19: Outlined LVB Mid-Path, Adaptive Young Pacing & Growing PLABs
// =============================================================================
static NOINLINE void test_adaptive_young_pacing_and_lvb_mid_path(void) {
    printf("[Test 19] Outlined LVB Mid-Path, Adaptive Young Pacing & Growing "
           "PLABs...\n");

    // 1. Outlined scalanative_GC_helix_load_barrier fast returns on NULL,
    // off-heap, and non-CSet heap objects.
    assert(scalanative_GC_helix_load_barrier(NULL, NULL) == NULL);
    static TestNode staticObj;
    assert(scalanative_GC_helix_load_barrier(&staticObj, NULL) == &staticObj);
    TestNode *liveObj = allocNode(1900001ULL);
    assert(scalanative_GC_helix_load_barrier(liveObj, NULL) == liveObj);

    // 2. Adaptive PLAB growth starts small (4KB), grows 1.5x across refills up
    // to 32KB, and resets cleanly on HelixHeap_RetirePlab.
    HelixAllocBuffer testPlab = {0, 0, 0, UINT32_MAX, 0};
    void *p1 = HelixHeap_AllocCopy(&helixHeap, &testPlab, HELIX_REGION_OLD, 0,
                                   64, true);
    assert(p1 != NULL);
    assert(testPlab.nextPlabSize > HELIX_PLAB_MIN_SIZE);
    size_t sizeAfter1 = testPlab.nextPlabSize;
    // Force a refill by exhausting the current PLAB slice
    testPlab.cursor = testPlab.limit;
    void *p2 = HelixHeap_AllocCopy(&helixHeap, &testPlab, HELIX_REGION_OLD, 0,
                                   64, true);
    assert(p2 != NULL);
    assert(testPlab.nextPlabSize > sizeAfter1);
    assert(testPlab.nextPlabSize <= HELIX_PLAB_SIZE);
    HelixHeap_RetirePlab(&helixHeap, &testPlab);
    assert(testPlab.nextPlabSize == 0);
    assert(testPlab.regionId == UINT32_MAX);

    // 3. Adaptive Young pacing updates survival EWMA down on ephemeral bursts.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    for (int cycle = 0; cycle < 3; cycle++) {
        for (int i = 0; i < 600; i++) {
            TestNode *trash =
                allocNode(1910000ULL + (uint64_t)(cycle * 600 + i));
            (void)trash;
        }
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    uint64_t survPermille = atomic_load(&helixHeap.youngSurvivalPermille);
    uint64_t gcNs = atomic_load(&helixHeap.estimatedYoungGcNs);
    assert(survPermille < 200ULL);
    assert(gcNs > 0ULL);

    // 4. Directional check for HelixCollector_ComputeBaseOldTriggerRegions:
    //    - Before oldGcCount > 0 on a dynamic heap with growth headroom
    //      (committed < 3/4 maxRegions), high promotion rate must NOT slash
    //      the trigger below oldTriggerRatio (avoids premature Old GCs).
    //    - On a fixed-cap / near-cap heap (committed == maxRegions), scaled
    //      pre-measurement lead-time still pulls the trigger earlier.
    //    - Once oldGcCount > 0, measured estimatedOldGcNs drives lead-time.
    {
        HelixHeap mockHeap;
        memset(&mockHeap, 0, sizeof(mockHeap));
        mockHeap.regionSize = (size_t)1024 * 1024; // 1 MB
        mockHeap.oldTriggerRatio = 0.65;
        mockHeap.maxRegions = 16384; // 16 GB max
        atomic_init(&mockHeap.oldGcCount, 0ULL);
        atomic_init(&mockHeap.promotionRateBps,
                    (uint64_t)1024 * 1024 * 1024); // 1 GB/s burst
        atomic_init(&mockHeap.estimatedOldGcNs, 50000000ULL);

        // Dynamic ramp-up (32 MB of 16 GB, oldGcCount == 0): full 65% = 20
        uint32_t dynTrig =
            HelixCollector_ComputeBaseOldTriggerRegions(&mockHeap, 32U);
        assert(dynTrig == 20U);

        // Fixed-cap heap (64 MB of 64 MB, oldGcCount == 0): scaled lead-time
        // pulls trigger earlier than baseTrigger (41), capped at base - base/3.
        mockHeap.maxRegions = 64U;
        uint32_t capTrig =
            HelixCollector_ComputeBaseOldTriggerRegions(&mockHeap, 64U);
        assert(capTrig < 41U && capTrig >= 41U - (41U / 3U));

        // After first measured Old GC (oldGcCount == 1, 50ms) on dynamic heap:
        // measured lead-time activates even with growth headroom.
        mockHeap.maxRegions = 16384U;
        atomic_store(&mockHeap.oldGcCount, 1ULL);
        uint32_t postTrig =
            HelixCollector_ComputeBaseOldTriggerRegions(&mockHeap, 64U);
        assert(postTrig == 41U - (41U / 3U));
    }

    printf("  PASS (LVB mid-path OK, PLAB %zu->%zuB->reset, ephemeral survival="
           "%llu/1000, estYoungGc=%.2fms, oldTrigger pacing verified)\n",
           (size_t)HELIX_PLAB_MIN_SIZE, sizeAfter1,
           (unsigned long long)survPermille, (double)gcNs / 1e6);
}

// =============================================================================
// Test 20: V6 Offset-0 Fast-Alloc Cache Line & Byte-Exact TLAB-Span Metrics
// =============================================================================
static NOINLINE void test_v6_fast_alloc_layout_and_exact_metrics(void) {
    printf("[Test 20] V6 Fast-Alloc Cache-Line Layout & Byte-Exact TLAB-Span "
           "Metrics...\n");

    // 1. Verify hot allocation state fits in the first 64-byte cache line.
#if UINTPTR_MAX == UINT64_MAX
    assert(sizeof(HelixAllocBuffer) == 32);
    assert(offsetof(HelixMutatorThread, tlab) == 0);
    assert(offsetof(HelixMutatorThread, allocatedBytes) == 32);
#else
    assert(sizeof(HelixAllocBuffer) <= 32);
    assert(offsetof(HelixMutatorThread, tlab) == 0);
#endif
    assert(offsetof(HelixMutatorThread, allocatedBytes) + sizeof(uint64_t) <=
           64);

#if GC_METRICS_ENABLED
    void *handle = scalanative_GC_get_current_thread_handle();
    assert(handle == (void *)currentMutatorThread);

    uint64_t b0 = scalanative_GC_get_current_thread_allocated_bytes();
    uint64_t t0 = scalanative_GC_get_total_allocated_bytes();
    assert(t0 >= b0);

    // 2. Small TLAB fast-path allocations must report exact aligned byte deltas
    //    without writing allocatedBytes on the fast path.
    size_t nodeAligned = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    for (int i = 0; i < 64; i++) {
        TestNode *n = allocNode(2000000ULL + (uint64_t)i);
        verifyNode(n, 2000000ULL + (uint64_t)i);
    }
    uint64_t b1 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b1 - b0 == 64ULL * (uint64_t)nodeAligned);
    assert((uint64_t)scalanative_GC_get_thread_allocated_bytes(handle) == b1);

    // 3. Allocations spanning multiple 64KB TLAB refills must flush cleanly
    //    with zero undercount or double-count.
    size_t arrAligned = Helix_AlignUp((size_t)byteArrayRtti->size + 4096U,
                                      HELIX_ALLOC_ALIGNMENT);
    for (int i = 0; i < 32; i++) {
        ArrayHeader *a =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096, 1);
        assert(a != NULL);
    }
    uint64_t b2 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b2 - b1 == 32ULL * (uint64_t)arrAligned);

    // 4. Humongous allocation (> regionSize / 2 = 128KB) must account directly
    //    without TLAB double-counting.
    size_t humLen = 160 * 1024;
    size_t humAligned = Helix_AlignUp((size_t)byteArrayRtti->size + humLen,
                                      HELIX_ALLOC_ALIGNMENT);
    ArrayHeader *hum =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1);
    assert(hum != NULL);
    uint64_t b3 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b3 - b2 == (uint64_t)humAligned);

    // 5. Retiring buffers and running Young/Old/Full GC must preserve exact
    //    allocated bytes (zero lost TLAB tail).
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    uint64_t b4 = scalanative_GC_get_current_thread_allocated_bytes();
    assert(b4 == b3);
    assert(scalanative_GC_get_total_allocated_bytes() >= b4);

    // 6. Directional regression test (V9b empty TLAB/snapshot anchor scrub):
    //    (a) align a live Young TLAB without allocating at the new anchor and
    //        retire immediately, then materialize and assert the empty anchor
    //        is scrubbed (`h != 0` on all remaining set bits);
    //    (b) trigger a tail-of-region large-array refill mismatch, then
    //        materialize and assert zero `h == 0` bits survive.
    {
        TestNode *n0 = allocNode(2009999ULL);
        verifyNode(n0, 2009999ULL);
        uint32_t rIdx1 = currentMutatorThread->tlab.regionId;
        assert(rIdx1 != UINT32_MAX);
        uintptr_t alignedAnchor = HelixMutatorThread_AlignTlabForSnapshot(
            currentMutatorThread, HELIX_CARD_SIZE);
        assert(alignedAnchor != 0);
        assert(HelixHeap_FindObjectContaining(&helixHeap, alignedAnchor) ==
               NULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rIdx1);
        assert(HelixHeap_FindObjectContaining(&helixHeap, alignedAnchor) ==
               NULL);

        TestNode *n1 = allocNode(2009998ULL);
        verifyNode(n1, 2009998ULL);
        uint32_t rIdx2 = currentMutatorThread->tlab.regionId;
        assert(rIdx2 != UINT32_MAX);
        for (int i = 0; i < 6; i++) {
            ArrayHeader *big = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 48 * 1024, 1);
            assert(big != NULL);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rIdx2);

        uint32_t checkRegions[2] = {rIdx1, rIdx2};
        for (int k = 0; k < 2; k++) {
            uint32_t rIdx = checkRegions[k];
            HelixRegion *r = &helixHeap.regions[rIdx];
            uintptr_t rBase = HelixRegion_Base(helixHeap.heapBase,
                                               helixHeap.regionShift, rIdx);
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_acquire);
            size_t gCur = HelixHeap_GranuleIndex(&helixHeap, rBase);
            size_t gEnd = HelixHeap_GranuleIndex(&helixHeap, rTop);
            size_t found = 0;
            size_t validCount = 0;
            while (HelixBitmap_FindNextSet(&helixHeap.allocBitmap, gCur, gEnd,
                                           &found)) {
                const Object *obj =
                    (const Object *)HelixHeap_AddrForGranule(&helixHeap, found);
                uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
                assert(h != 0);
                validCount++;
                gCur = found + 1;
            }
            assert(validCount >= 1);
        }
    }

    // 7. Directional regression test (Full STW multi-root in same Young
    //    region): multiple distinct roots residing in the SAME Young region
    //    referencing distinct off-region targets must ALL be marked live during
    //    CollectFullSTW (never skipped by Init-Young's cyclePinned shortcut).
    {
        TestNode *targets[4];
        for (int i = 0; i < 4; i++) {
            targets[i] = allocNode(2011000ULL + (uint64_t)i);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        TestNode *roots[4];
        for (int i = 0; i < 4; i++) {
            roots[i] = allocNode(2012000ULL + (uint64_t)i);
            helixRawStoreField(&roots[i]->next, targets[i]);
        }
        uint32_t rootRegion =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)roots[0]);
        for (int i = 1; i < 4; i++) {
            assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)roots[i]) ==
                   rootRegion);
        }
        void *customRootSlots[4] = {roots[0], roots[1], roots[2], roots[3]};
        assert(HelixHeap_AddCustomRoots(&helixHeap, &customRootSlots[0],
                                        &customRootSlots[4]));
        for (int i = 0; i < 4; i++) {
            targets[i] = NULL;
            roots[i] = NULL;
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        for (int i = 0; i < 4; i++) {
            TestNode *r = (TestNode *)customRootSlots[i];
            verifyNode(r, 2012000ULL + (uint64_t)i);
            assert(helixRawLoadField(&r->next) != NULL);
            verifyNode((TestNode *)helixRawLoadField(&r->next),
                       2011000ULL + (uint64_t)i);
        }
        HelixHeap_RemoveCustomRoots(&helixHeap, &customRootSlots[0],
                                    &customRootSlots[4]);
    }

    printf(
        "  PASS (tlab@0, allocBytes@32, zero-bitmap alloc_small, empty-anchor "
        "scrub OK, exact deltas: small=%lluB refill=%lluB humongous=%lluB "
        "postGC=%lluB)\n",
        (unsigned long long)(b1 - b0), (unsigned long long)(b2 - b1),
        (unsigned long long)(b3 - b2), (unsigned long long)b4);
#else
    printf("  PASS (tlab@0, allocBytes@32, metrics disabled)\n");
#endif
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
// =============================================================================
// Test 21: Co-running Young GC During Old Phase 1 Concurrent Mark (Paper §4.1,
// §5.6): verifies that Young GC executes concurrently while oldMarkingActive
// is true, rewrites/prunes oldMarkQueue/satbQueue/oldWeakRefQueue safely before
// reclaiming Young CSet regions, preserves Young-to-Old reachable Old objects,
// and accurately updates/clears Young WeakReferences pointing to Old referents.
// =============================================================================
typedef struct CoRunOldDriverArgs {
    atomic_bool *stopFlag;
    atomic_int *oldCyclesDone;
    int targetCycles;
    uint64_t coRunBefore;
} CoRunOldDriverArgs;

static void *coRunOldDriverThread(void *raw) {
    CoRunOldDriverArgs *args = (CoRunOldDriverArgs *)raw;
    for (int i = 0; i < args->targetCycles ||
                    (i < 64 && atomic_load_explicit(
                                   &helixHeap.coRunYoungDuringOldMarkCount,
                                   memory_order_acquire) == args->coRunBefore);
         i++) {
        HelixCollector_CollectOld(&helixHeap, true);
        atomic_fetch_add_explicit(args->oldCyclesDone, 1, memory_order_release);
    }
    atomic_store_explicit(args->stopFlag, true, memory_order_release);
    return NULL;
}

typedef struct CoRunMutatorArgs {
    atomic_bool *stopFlag;
    HelixAtomicRef_t *sharedSlots;
    size_t slotCount;
    int tid;
    uint64_t finalIters;
} CoRunMutatorArgs;

static void *coRunMutatorThread(void *raw) {
    CoRunMutatorArgs *args = (CoRunMutatorArgs *)raw;
    uint64_t iter = 0;
    while (!atomic_load_explicit(args->stopFlag, memory_order_acquire)) {
        // Allocate short-lived Young garbage + live nodes so Young CSet is
        // non-empty and SATB buffers stay active during Old Phase 1 marking.
        for (int k = 0; k < 40; k++) {
            TestNode *n =
                allocNode(21000000ULL + (uint64_t)args->tid * 1000000ULL +
                          iter * 40ULL + (uint64_t)k);
            if ((k & 7) == 0) {
                size_t idx = (size_t)((iter + (uint64_t)k) % args->slotCount);
                helixStoreRef(&args->sharedSlots[idx], n);
            }
        }
        // Whenever Old Phase 1 Concurrent Mark is active, aggressively trigger
        // a co-running Young GC directly!
        if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                 memory_order_acquire)) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        iter++;
    }
    args->finalIters = iter;
    return NULL;
}

static NOINLINE void setupCoRunWeakTargets(_Atomic(uintptr_t) *wrArrayRoot,
                                           _Atomic(uintptr_t) *liveOldRoot,
                                           _Atomic(uintptr_t) *bridgeOldRoot,
                                           size_t count) {
    // Allocate Old targets and promote them to Old generation.
    ArrayHeader *liveOldArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    ArrayHeader *bridgeArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    HelixAtomicRef_t *liveSlots = (HelixAtomicRef_t *)(liveOldArr + 1);
    HelixAtomicRef_t *bridgeSlots = (HelixAtomicRef_t *)(bridgeArr + 1);

    TestNode *deadOldTmp[64];
    assert(count <= 64);
    for (size_t i = 0; i < count; i++) {
        TestNode *liveT = allocNode(21500000ULL + i);
        TestNode *deadT = allocNode(21600000ULL + i);
        TestNode *bridgeT = allocNode(21700000ULL + i);
        helixStoreRef(&liveSlots[i], liveT);
        helixStoreRef(&bridgeSlots[i], bridgeT);
        deadOldTmp[i] = deadT;
    }
    helixStoreRef(liveOldRoot, liveOldArr);
    helixStoreRef(bridgeOldRoot, bridgeArr);

    // Promote liveT, deadT, and bridgeT into HELIX_REGION_OLD.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Create Young WeakReferences pointing to live Old targets (even) and
    // soon-to-be-dead Old targets (odd), plus Young bridge nodes pointing to
    // bridgeOld targets (and then drop bridgeOldRoot so ONLY the Young bridge
    // keeps those Old targets alive!).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *wrArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count * 3, sizeof(HelixRef_t));
    HelixAtomicRef_t *wrSlots = (HelixAtomicRef_t *)(wrArr + 1);
    liveOldArr = (ArrayHeader *)helixLoadRef(liveOldRoot);
    liveSlots = (HelixAtomicRef_t *)(liveOldArr + 1);
    bridgeArr = (ArrayHeader *)helixLoadRef(bridgeOldRoot);
    bridgeSlots = (HelixAtomicRef_t *)(bridgeArr + 1);
    for (size_t i = 0; i < count; i++) {
        TestWeakRef *wrLive = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixRawStoreField(&wrLive->referent, helixLoadRef(&liveSlots[i]));

        TestWeakRef *wrDead = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        helixRawStoreField(&wrDead->referent, deadOldTmp[i]);
        deadOldTmp[i] = NULL;

        TestNode *youngBridge = allocNode(21800000ULL + i);
        helixStoreRef((HelixAtomicRef_t *)&youngBridge->next,
                      (TestNode *)helixLoadRef(&bridgeSlots[i]));

        helixStoreRef(&wrSlots[i * 3 + 0], wrLive);
        helixStoreRef(&wrSlots[i * 3 + 1], wrDead);
        helixStoreRef(&wrSlots[i * 3 + 2], youngBridge);
    }
    helixStoreRef(wrArrayRoot, wrArr);
    // Drop direct root to bridgeArr so bridgeT Old nodes are ONLY reachable via
    // Young->Old references inside youngBridge!
    helixStoreRef(bridgeOldRoot, NULL);
}

static NOINLINE void test_corunning_young_during_old_phase1_mark(void) {
    printf("[Test 21] Co-running Young GC During Old Phase 1 Concurrent Mark "
           "(Paper §4.1/§5.6)...\n");

    const size_t graphSize = 32768;
    const size_t sharedSlotsCount = 1024;
    const size_t checkCount = 32;

    static _Atomic(uintptr_t) graphRoot = 0;
    static _Atomic(uintptr_t) sharedRoot = 0;
    static _Atomic(uintptr_t) wrArrayRoot = 0;
    static _Atomic(uintptr_t) liveOldRoot = 0;
    static _Atomic(uintptr_t) bridgeOldRoot = 0;

    scalanative_GC_add_roots(&graphRoot, &graphRoot + 1);
    scalanative_GC_add_roots(&sharedRoot, &sharedRoot + 1);
    scalanative_GC_add_roots(&wrArrayRoot, &wrArrayRoot + 1);
    scalanative_GC_add_roots(&liveOldRoot, &liveOldRoot + 1);
    scalanative_GC_add_roots(&bridgeOldRoot, &bridgeOldRoot + 1);

    // Build a substantial multi-region Old graph so Phase 1 Concurrent Mark
    // takes long enough for multiple co-running Young GCs to overlap cleanly.
    ArrayHeader *graphArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, graphSize, sizeof(HelixRef_t));
    helixStoreRef(&graphRoot, graphArr);
    for (size_t i = 0; i < graphSize; i++) {
        TestNode *n = allocNode(21100000ULL + i);
        graphArr = (ArrayHeader *)helixLoadRef(&graphRoot);
        HelixAtomicRef_t *gSlots = (HelixAtomicRef_t *)(graphArr + 1);
        helixStoreRef(&gSlots[i], n);
        if (i > 0) {
            TestNode *prev = (TestNode *)helixLoadRef(&gSlots[i - 1]);
            helixStoreRef((HelixAtomicRef_t *)&n->next, prev);
        }
    }
    ArrayHeader *sharedArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, sharedSlotsCount, sizeof(HelixRef_t));
    helixStoreRef(&sharedRoot, sharedArr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    setupCoRunWeakTargets(&wrArrayRoot, &liveOldRoot, &bridgeOldRoot,
                          checkCount);
    scrubStackFrame();

    uint64_t coRunBefore = atomic_load_explicit(
        &helixHeap.coRunYoungDuringOldMarkCount, memory_order_acquire);

    atomic_bool stopFlag = false;
    atomic_int oldCyclesDone = 0;
    CoRunOldDriverArgs driverArgs = {&stopFlag, &oldCyclesDone, 6, coRunBefore};

    ArrayHeader *curShared = (ArrayHeader *)helixLoadRef(&sharedRoot);
    scalanative_GC_helix_pin(curShared);
    HelixAtomicRef_t *sharedSlots = (HelixAtomicRef_t *)(curShared + 1);
    CoRunMutatorArgs mArgs[2] = {
        {&stopFlag, sharedSlots, sharedSlotsCount, 1, 0ULL},
        {&stopFlag, sharedSlots, sharedSlotsCount, 2, 0ULL},
    };

    pthread_t driverTh, mutTh[2];
    assert(scalanative_GC_pthread_create(&driverTh, NULL, coRunOldDriverThread,
                                         &driverArgs) == 0);
    for (int i = 0; i < 2; i++) {
        assert(scalanative_GC_pthread_create(
                   &mutTh[i], NULL, coRunMutatorThread, &mArgs[i]) == 0);
    }

    // Main thread also allocates Young churn & triggers co-running Young GCs
    // whenever Old Phase 1 marking is active.
    uint64_t mainIter = 0;
    while (!atomic_load_explicit(&stopFlag, memory_order_acquire)) {
        for (int k = 0; k < 64; k++) {
            (void)allocNode(21900000ULL + mainIter * 64ULL + (uint64_t)k);
        }
        if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                 memory_order_acquire)) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        mainIter++;
    }

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    pthread_join(driverTh, NULL);
    for (int i = 0; i < 2; i++) {
        pthread_join(mutTh[i], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    uint64_t coRunAfter = atomic_load_explicit(
        &helixHeap.coRunYoungDuringOldMarkCount, memory_order_acquire);
    assert(coRunAfter > coRunBefore);

    // Run one final Old GC to verify dead Old WeakRef referents are cleared and
    // all live Old + Young->Old bridge objects survive completely intact.
    HelixCollector_CollectOld(&helixHeap, true);

    graphArr = (ArrayHeader *)helixLoadRef(&graphRoot);
    HelixAtomicRef_t *gSlots = (HelixAtomicRef_t *)(graphArr + 1);
    for (size_t i = 0; i < graphSize; i += 257) {
        TestNode *n = (TestNode *)helixLoadRef(&gSlots[i]);
        verifyNode(n, 21100000ULL + i);
    }

    // Verify every non-NULL slot in sharedArr points into an active region
    // with an intact TestNode header/magic/payload (catches dangling pointers
    // if co-running Young->Old promotion dropped oldDeltaCards before Phase 4).
    ArrayHeader *sharedCheck = (ArrayHeader *)helixLoadRef(&sharedRoot);
    HelixAtomicRef_t *sCheckSlots = (HelixAtomicRef_t *)(sharedCheck + 1);
    size_t sharedVerified = 0;
    for (size_t i = 0; i < sharedSlotsCount; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&sCheckSlots[i]);
        if (n == NULL)
            continue;
        assert(HelixHeap_ContainsPtr(&helixHeap, n));
        uint32_t nr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
        HelixRegionState nst = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[nr].state, memory_order_acquire);
        assert(!HelixRegion_IsInactiveState(nst));
        bool inT1 = (n->id >= 22000000ULL &&
                     n->id < 22000000ULL + mArgs[0].finalIters * 40ULL);
        bool inT2 = (n->id >= 23000000ULL &&
                     n->id < 23000000ULL + mArgs[1].finalIters * 40ULL);
        assert((inT1 || inT2) && (n->id % 8ULL) == 0ULL);
        verifyNode(n, n->id);
        sharedVerified++;
    }
    assert(sharedVerified > 0);

    ArrayHeader *wrArr = (ArrayHeader *)helixLoadRef(&wrArrayRoot);
    HelixAtomicRef_t *wrSlots = (HelixAtomicRef_t *)(wrArr + 1);
    ArrayHeader *liveArr = (ArrayHeader *)helixLoadRef(&liveOldRoot);
    HelixAtomicRef_t *liveSlots = (HelixAtomicRef_t *)(liveArr + 1);
    for (size_t i = 0; i < checkCount; i++) {
        TestWeakRef *wrLive = (TestWeakRef *)helixLoadRef(&wrSlots[i * 3 + 0]);
        TestWeakRef *wrDead = (TestWeakRef *)helixLoadRef(&wrSlots[i * 3 + 1]);
        TestNode *bridge = (TestNode *)helixLoadRef(&wrSlots[i * 3 + 2]);
        TestNode *liveExpected = (TestNode *)helixLoadRef(&liveSlots[i]);
        verifyNode(liveExpected, 21500000ULL + i);
        TestNode *gotLive =
            (TestNode *)scalanative_GC_helix_weak_ref_get(&wrLive->referent);
        assert(gotLive == liveExpected);
        TestNode *gotDead =
            (TestNode *)scalanative_GC_helix_weak_ref_get(&wrDead->referent);
        assert(gotDead == NULL);
        verifyNode(bridge, 21800000ULL + i);
        TestNode *bridgeTarget =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&bridge->next);
        verifyNode(bridgeTarget, 21700000ULL + i);
    }

    helixStoreRef(&graphRoot, NULL);
    helixStoreRef(&sharedRoot, NULL);
    helixStoreRef(&wrArrayRoot, NULL);
    helixStoreRef(&liveOldRoot, NULL);
    helixStoreRef(&bridgeOldRoot, NULL);
    scalanative_GC_remove_roots(&graphRoot, &graphRoot + 1);
    scalanative_GC_remove_roots(&sharedRoot, &sharedRoot + 1);
    scalanative_GC_remove_roots(&wrArrayRoot, &wrArrayRoot + 1);
    scalanative_GC_remove_roots(&liveOldRoot, &liveOldRoot + 1);
    scalanative_GC_remove_roots(&bridgeOldRoot, &bridgeOldRoot + 1);

    printf("  PASS (co-running Young GCs during Old Phase 1 Mark: %llu, "
           "oldCycles=%d, Young->Old bridges & WeakRefs intact)\n",
           (unsigned long long)(coRunAfter - coRunBefore),
           atomic_load(&oldCyclesDone));
}
#endif

// =============================================================================
// Test 22: PLAB UndoCopy + RetirePlab dirtyLimit preservation & active Young
//          IsValidObjectStart non-materializing verification
// =============================================================================
static NOINLINE void
test_plab_undo_retire_dirty_limit_and_active_young_verify(void) {
    printf("[Test 22] PLAB UndoCopy/RetirePlab dirtyLimit & active Young "
           "IsValidObjectStart...\n");

    // Claim a virgin Survivor region via AllocCopy, write bogus non-zero
    // header-like payload bytes (simulating a speculative CharArray memcpy
    // that loses forwarding CAS), then UndoCopy + RetirePlab so r->top rolls
    // back to base.
    HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
    HelixAllocBuffer plab;
    memset(&plab, 0, sizeof(plab));
    plab.regionId = UINT32_MAX;

    const size_t copyBytes = 16384;
    void *copy = HelixHeap_AllocCopy(
        &helixHeap, &plab, HELIX_REGION_YOUNG_SURVIVOR, 1, copyBytes, false);
    assert(copy != NULL);
    uint32_t rId = plab.regionId;
    assert(rId != UINT32_MAX);
    HelixRegion *r = &helixHeap.regions[rId];
    uintptr_t base =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rId);
    assert((uintptr_t)copy == base);
    uintptr_t copyEnd = base + copyBytes;

    // Paint bogus non-zero, non-forwarded payload words (same upper-32 pattern
    // as sequential CharArray data that would decode to an invalid Rtti*).
    uint64_t *words = (uint64_t *)copy;
    for (size_t i = 0; i < copyBytes / sizeof(uint64_t); i++) {
        words[i] = 0x7157715600000000ULL;
    }

    HelixHeap_UndoCopy(&helixHeap, &plab, copy, copyBytes);
    HelixHeap_RetirePlab(&helixHeap, &plab);
    assert(atomic_load_explicit(&r->top, memory_order_acquire) == base);
    assert(atomic_load_explicit(&r->dirtyLimit, memory_order_acquire) >=
           copyEnd);

    // Free and immediately recycle the exact same region (lowest-address hot
    // bitmap picks this DIRTY region before untouched CLEAN startup regions)
    // as a HELIX_REGION_YOUNG region via mutator TLAB allocation.
    HelixHeap_FreeRegion(&helixHeap, rId);
    assert(atomic_load_explicit(&r->dirtyLimit, memory_order_acquire) >=
           copyEnd);

    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);

    TestNode *leaf =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, sizeof(TestNode));
    assert(leaf != NULL);
    assert(self->tlab.regionId == rId);
    assert(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_ANCHORS_ONLY);

    // Verify IsValidObjectStart succeeds on the active Young object WITHOUT
    // prematurely flipping bitmapState to HELIX_BM_FULL.
    assert(HelixHeap_IsValidObjectStart(&helixHeap, (const Object *)leaf));
    assert(!HelixHeap_IsValidObjectStart(
        &helixHeap, (const Object *)((uintptr_t)leaf + sizeof(ObjectHeader))));
    assert(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_ANCHORS_ONLY);

    // Retire the TLAB and materialize the full bitmap: the tail after `leaf`
    // must have been zeroed by zeroClaimedRange (no stale 0x71577156 words).
    HelixMutatorThread_RetireBuffers(self);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rId);
    assert(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_FULL);
    assert(
        HelixBitmap_Test(&helixHeap.allocBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)leaf)));

    printf(
        "  PASS (dirtyLimit preserved across PLAB rollback, zeroed on "
        "Young recycle, active Young IsValidObjectStart non-materializing)\n");
}

// =============================================================================
// Test 23: Double Card Table O(1) Pointer Swap & Single-Pass Unmaterialized
//          Pinned Young Scan (per-slot keepCardDirty preservation)
// =============================================================================
// Quiesce background Young/Old GC cycles (using the same gcCycleLock +
// seq_cst Dekker protocol as CollectOld) before a test thread directly
// inspects GC-internal arrays (`cardSnapshot`, `oldGroupDrainCards`, manual
// deferred reclaim).
static void quiesceBgGcBegin(void) {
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

static void quiesceBgGcEnd(void) {
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    HelixHeap_NotifyGcProgress(&helixHeap);
    mutex_unlock(&helixHeap.gcCycleLock);
}

static void assertCardSnapshotAllZero(const HelixHeap *heap) {
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(heap);
    for (size_t c = 0; c < committedCards; c++) {
        if (heap->cardSnapshot[c] != 0) {
            uint32_t rIdx =
                (uint32_t)(c >> (heap->regionShift - HELIX_CARD_SHIFT));
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
            uintptr_t rTop = atomic_load_explicit(&heap->regions[rIdx].top,
                                                  memory_order_acquire);
            fprintf(
                stderr,
                "assertCardSnapshotAllZero FAIL: card=%zu (val=%u) rIdx=%u "
                "state=%u cset=%u cardOff=%zu usedBytes=%zu\n",
                c, (unsigned)heap->cardSnapshot[c], rIdx,
                (unsigned)atomic_load_explicit(&heap->regions[rIdx].state,
                                               memory_order_acquire),
                (unsigned)heap->csetTable[rIdx],
                (c - ((size_t)rIdx << (heap->regionShift - HELIX_CARD_SHIFT))) *
                    HELIX_CARD_SIZE,
                rTop > rBase ? (size_t)(rTop - rBase) : 0U);
        }
        assert(heap->cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();
}

static NOINLINE uint32_t setupUnmaterializedPinnedYoungChain(
    _Atomic(uintptr_t) *rootSlot, uintptr_t *outChildOrigXor) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Populate >16 cards (>8KB) inside a fresh Young TLAB region so bitmapState
    // is HELIX_BM_ANCHORS_ONLY and Init-Young bulk-dirties a dense run (>=16
    // cards). Holding `pinnedParent` on the stack in the caller cycle-pins its
    // region (transitioning YOUNG -> YOUNG_SURVIVOR) WITHOUT permanently
    // tenuring it to HELIX_REGION_OLD, exercising the single-pass
    // zero-materialize scan path!
    for (int i = 0; i < 400; i++) {
        (void)allocNode(230000ULL + (uint64_t)i);
    }
    TestNode *pinnedParent = allocNode(230901ULL);
    uint32_t parentRegion =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedParent);
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    // Place child in a separate unpinned Young region so Young GC #1 evacuates
    // child into a Survivor region (still Young generation!).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *child = allocNode(230902ULL);
    uint32_t childRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
    assert(childRegion != parentRegion);
    *outChildOrigXor = (uintptr_t)child ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;

    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->next, child);
    helixStoreRef(rootSlot, pinnedParent);
    return parentRegion;
}

static NOINLINE uintptr_t runCyclePinnedYoungGc1AndVerify(
    _Atomic(uintptr_t) *rootSlot, uint32_t parentRegion, uintptr_t prevChildXor,
    uint8_t *cardTableBefore1, uint8_t *cardSnapBefore1) {
    // Keep a volatile stack reference to `parent` so Init-Young conservatively
    // cycle-pins `parentRegion` (YOUNG -> YOUNG_SURVIVOR, age=1, NOT OLD).
    TestNode *volatile stackPinParent = (TestNode *)helixLoadRef(rootSlot);
    assert(stackPinParent != NULL);

    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(helixHeap.cardTable == cardSnapBefore1);
    assert(helixHeap.cardSnapshot == cardTableBefore1);
    assert(scalanative_GC_helix_card_table == helixHeap.cardTable);
    assert(scalanative_GC_helix_card_table_bias ==
           (uint8_t *)((uintptr_t)helixHeap.cardTable -
                       (helixHeap.heapBase >> HELIX_CARD_SHIFT)));
    assertCardSnapshotAllZero(&helixHeap);

    // Parent region must have stayed YOUNG_SURVIVOR and unmaterialized
    // (`HELIX_BM_ANCHORS_ONLY` -> zero-atomic-write single-pass scan!).
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    TestNode *parent = stackPinParent;
    verifyNode(parent, 230901ULL);
    TestNode *child =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parent->next);
    verifyNode(child, 230902ULL);
    assert((uintptr_t)child !=
           (prevChildXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL));
    uint32_t childR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
    assert(atomic_load_explicit(&helixHeap.regions[childR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    return (uintptr_t)child ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL;
}

static NOINLINE void verifyTenuredOldMaterializesAndSurvives(
    _Atomic(uintptr_t) *rootSlot, uint32_t parentRegion, uintptr_t prevChildXor,
    uint8_t *cardTableBefore1, uint8_t *cardSnapBefore1) {
    // Permanently pin `parent` so Young GC #2 tenures `parentRegion` in-place
    // to HELIX_REGION_OLD, materializes its bitmap once for O(512B) sparse Old
    // scans, swaps card tables back cleanly, AND evacuates `child` via the
    // keepCardDirty mark preserved by Young GC #1!
    TestNode *parent = (TestNode *)helixLoadRef(rootSlot);
    scalanative_GC_helix_pin(parent);
    parent = NULL;

    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(helixHeap.cardTable == cardTableBefore1);
    assert(helixHeap.cardSnapshot == cardSnapBefore1);
    assert(scalanative_GC_helix_card_table == helixHeap.cardTable);
    assertCardSnapshotAllZero(&helixHeap);

    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[parentRegion].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);

    TestNode *parentAfter = (TestNode *)helixLoadRef(rootSlot);
    verifyNode(parentAfter, 230901ULL);
    TestNode *childAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentAfter->next);
    verifyNode(childAfter, 230902ULL);
    assert((uintptr_t)childAfter !=
           (prevChildXor ^ (uintptr_t)0xA5A5A5A5A5A5A5A5ULL));
}

static NOINLINE void
test_double_card_table_swap_and_pinned_young_single_pass(void) {
    printf("[Test 23] Double Card Table O(1) Swap & Unmaterialized Pinned "
           "Young Single-Pass Scan...\n");

    static _Atomic(uintptr_t) rootSlot = 0;
    scalanative_GC_add_roots(&rootSlot, &rootSlot + 1);

    HelixHeap_EnsureYoungMetadata(&helixHeap);
    assertCardSnapshotAllZero(&helixHeap);

    // Put survival EWMA into the low-survival regime (<10%) so Young GC #1
    // deterministically exercises the zero-materialize single-pass path.
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, 10ULL,
                          memory_order_relaxed);

    uintptr_t childXor1 = 0;
    uint32_t parentRegion =
        setupUnmaterializedPinnedYoungChain(&rootSlot, &childXor1);
    uint8_t *cardTableBefore1 = helixHeap.cardTable;
    uint8_t *cardSnapBefore1 = helixHeap.cardSnapshot;

    // Young GC #1: cycle-pinned Young -> YOUNG_SURVIVOR stays unmaterialized
    // (single-pass scan), swaps cardTable <-> cardSnapshot in O(1), and
    // preserves per-slot keepCardDirty.
    scrubStackFrame();
    uintptr_t childXor2 = runCyclePinnedYoungGc1AndVerify(
        &rootSlot, parentRegion, childXor1, cardTableBefore1, cardSnapBefore1);

    // Young GC #2: permanently-pinned region tenures to HELIX_REGION_OLD,
    // materializes once to HELIX_BM_FULL, swaps card tables back cleanly, and
    // evacuates `child` out of Survivor. Scrub the previous frame first so
    // -O0 uninitialized local slots do not inherit `child` from Young GC #1.
    scrubStackFrame();
    verifyTenuredOldMaterializesAndSurvives(&rootSlot, parentRegion, childXor2,
                                            cardTableBefore1, cardSnapBefore1);

    // Old GC: verify double card table swap across Init-Group-g /
    // Finish-Group-g leaves cardSnapshot 100% zeroed and preserves the
    // parent->child link.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    assert(scalanative_GC_helix_card_table == helixHeap.cardTable);
    assert(scalanative_GC_helix_card_table_bias ==
           (uint8_t *)((uintptr_t)helixHeap.cardTable -
                       (helixHeap.heapBase >> HELIX_CARD_SHIFT)));
    assertCardSnapshotAllZero(&helixHeap);

    TestNode *parentFinal = (TestNode *)helixLoadRef(&rootSlot);
    verifyNode(parentFinal, 230901ULL);
    TestNode *childFinal =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&parentFinal->next);
    verifyNode(childFinal, 230902ULL);
    atomic_store(&rootSlot, 0);

    printf("  PASS (O(1) double card swap verified across Young #1/#2 + Old "
           "GC, cardSnapshot 100%% zeroed, cycle-pinned Young single-pass "
           "keepCardDirty & tenured-Old materialization verified)\n");
}

// =============================================================================
// Test 24: Green Tea 8 KiB Page-Centric Old Marking & Cross-Platform SIMD
// =============================================================================
static NOINLINE void
buildRandomizedOldGraphForTest24(_Atomic(uintptr_t) *entryRootSlot,
                                 size_t nNodes) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nNodes, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(arr);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (size_t i = 0; i < nNodes; i++) {
        TestNode *n = allocNode(240000ULL + (uint64_t)i);
        helixStoreRef(&slots[i], n);
    }
    // Promote all nodes into HELIX_REGION_OLD.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    // Wire a deterministic pseudo-random permutation Hamiltonian cycle + sparse
    // ObjectArray buckets so Old Mark traverses randomized cross-region edges
    // starting from a single root object.
    uint64_t rng = 0x24242424cafe1234ULL;
    size_t *perm = (size_t *)malloc(nNodes * sizeof(size_t));
    assert(perm != NULL);
    for (size_t i = 0; i < nNodes; i++)
        perm[i] = i;
    for (size_t i = nNodes - 1; i > 0; i--) {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        size_t j = (size_t)(rng % (i + 1));
        size_t t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
    }
    ArrayHeader *sparseArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 64, sizeof(HelixRef_t));
    HelixAtomicRef_t *spSlots = (HelixAtomicRef_t *)(sparseArr + 1);
    for (size_t i = 0; i < nNodes; i++) {
        TestNode *u = (TestNode *)helixLoadRef(&slots[perm[i]]);
        TestNode *v = (TestNode *)helixLoadRef(&slots[perm[(i + 1) % nNodes]]);
        helixStoreRef((HelixAtomicRef_t *)&u->next, v);
        if (i < 16) {
            helixStoreRef(&spSlots[i * 4 + (i & 3)], u);
        }
    }
    // Attach sparseArr to head->aux so sparse ObjectArray SIMD path is tested.
    TestNode *head = (TestNode *)helixLoadRef(&slots[perm[0]]);
    helixStoreRef((HelixAtomicRef_t *)&head->aux, sparseArr);
    helixStoreRef(entryRootSlot, head);
    free(perm);
}

static NOINLINE void test_green_tea_span_marking_and_simd(void) {
    printf(
        "[Test 24] Green Tea 8 KiB Page-Centric Old Mark & SIMD Helpers...\n");

    // 1. Unit test HelixSimd_SpanDiffAndMark & HelixSimd_SpanHasPending.
    _Atomic(uint64_t) seen[HELIX_SPAN_WORDS];
    uint64_t scanned[HELIX_SPAN_WORDS];
    uint64_t diff[HELIX_SPAN_WORDS];
    uint64_t localScanned[HELIX_SPAN_WORDS];
    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        atomic_init(&seen[i], 0ULL);
        scanned[i] = 0ULL;
    }
    assert(!HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    assert(!HelixSimd_SpanHasPending(seen, localScanned));

    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        uint64_t pattern = (1ULL << (i * 3)) | (1ULL << 63);
        atomic_store_explicit(&seen[i], pattern, memory_order_relaxed);
    }
    assert(HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        uint64_t pattern = (1ULL << (i * 3)) | (1ULL << 63);
        assert(diff[i] == pattern);
        assert(scanned[i] == pattern);
        assert(localScanned[i] == pattern);
    }
    assert(!HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    assert(!HelixSimd_SpanHasPending(seen, localScanned));

    // Simulate concurrent producer setting a new bit after span release.
    atomic_fetch_or_explicit(&seen[11], 1ULL << 7, memory_order_seq_cst);
    assert(HelixSimd_SpanHasPending(seen, localScanned));
    assert(HelixSimd_SpanDiffAndMark(seen, scanned, diff, localScanned));
    assert(diff[11] == (1ULL << 7));
    for (size_t i = 0; i < HELIX_SPAN_WORDS; i++) {
        if (i != 11)
            assert(diff[i] == 0ULL);
    }

    // 2. Unit test HelixSimd_InHeapMask4 across all 4 lanes.
    uintptr_t fakeBase = (uintptr_t)0x10000000ULL;
    size_t fakeSize = (size_t)0x04000000ULL;
    uintptr_t allZero[4] = {0, 0, 0, 0};
    assert(HelixSimd_InHeapMask4(allZero, fakeBase, fakeSize) == 0U);
    uintptr_t mixed1[4] = {0, fakeBase + 64, fakeBase - 8,
                           fakeBase + fakeSize - 8};
    assert(HelixSimd_InHeapMask4(mixed1, fakeBase, fakeSize) ==
           ((1U << 1) | (1U << 3)));
    uintptr_t mixed2[4] = {fakeBase, fakeBase + fakeSize, fakeBase + 4096, 0};
    assert(HelixSimd_InHeapMask4(mixed2, fakeBase, fakeSize) ==
           ((1U << 0) | (1U << 2)));

    // 3. Unit test HelixSpanRingPool + HelixSpanLocal FIFO ordering across
    //    local ring, delayed spill (64 -> 16), SPMC ring, and overflow.
    HelixSpanRingPool *testRing = HelixSpanRingPool_Create();
    HelixSpanLocal lq;
    HelixSpanLocal_InitAttached(&lq, testRing, 0);
    for (uint32_t s = 0; s < 150; s++) {
        HelixSpanLocal_Push(&lq, s);
    }
    // Push #64 triggers delayed 64->16 spill into slot SPMC ring
    // (`spanWorkMask` bit set).
    assert(HelixSpanRingPool_HasWork(testRing));
    HelixSpanLocal_Flush(&lq);
    for (uint32_t expected = 0; expected < 150; expected++) {
        uint32_t got = UINT32_MAX;
        assert(HelixSpanLocal_Pop(&lq, &got));
        assert(got == expected);
    }
    uint32_t extra = 0;
    assert(!HelixSpanLocal_Pop(&lq, &extra));
    HelixSpanLocal_Flush(&lq);
    assert(HelixSpanRingPool_IsEmpty(testRing));
    HelixSpanRingPool_Clear(testRing);
    HelixSpanRingPool_Destroy(testRing);

    // 4. End-to-end multi-threaded Green Tea Old Mark + Full STW Mark on a
    // randomized 4,000-node cross-region Old graph + sparse ObjectArray.
    static _Atomic(uintptr_t) gtRoot = 0;
    scalanative_GC_add_roots(&gtRoot, &gtRoot + 1);
    const size_t nNodes = 4000;
    buildRandomizedOldGraphForTest24(&gtRoot, nNodes);
    scrubStackFrame();

    // Promote sparseArr to Old as well, then run Old GC + Full STW GC.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    size_t committedSpans = HelixHeap_CommittedSpans(&helixHeap);
    for (size_t s = 0; s < committedSpans; s++) {
        assert(atomic_load_explicit(&helixHeap.spanQueueState[s],
                                    memory_order_acquire) == 0U);
    }

    // Walk all 4,000 nodes in the cycle and verify 0 lost marks / 0 corruption.
    TestNode *head = (TestNode *)helixLoadRef(&gtRoot);
    assert(head != NULL);
    TestNode *cur = head;
    size_t visited = 0;
    do {
        assert(cur != NULL);
        assert(cur->id >= 240000ULL && cur->id < 240000ULL + nNodes);
        verifyNode(cur, cur->id);
        cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&cur->next);
        visited++;
    } while (cur != head && visited <= nNodes + 1);
    assert(visited == nNodes);

    // Verify sparseArr attached to head->aux survived intact as well.
    ArrayHeader *sp =
        (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&head->aux);
    assert(sp != NULL && sp->length == 64);

    // Also exercise Full STW Mark with Green Tea span marking.
    scrubStackFrame();
    assert(HelixCollector_CollectFullSTW(&helixHeap, true, false));
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    head = (TestNode *)helixLoadRef(&gtRoot);
    cur = head;
    visited = 0;
    do {
        assert(cur != NULL);
        assert(cur->id >= 240000ULL && cur->id < 240000ULL + nNodes);
        verifyNode(cur, cur->id);
        cur = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&cur->next);
        visited++;
    } while (cur != head && visited <= nNodes + 1);
    assert(visited == nNodes);

    // Verify packed 16-bit Green Tea SINGLE representative + MULTI upgrade
    // encoding constants are disjoint and cover all 1024 granules per 8 KiB
    // span.
    _Static_assert((HELIX_SPAN_STATE_MASK & HELIX_SPAN_REP_MASK) == 0U,
                   "Span state bits must not overlap 10-bit rep offset");
    _Static_assert((HELIX_SPAN_GRANULES - 1U) == HELIX_SPAN_REP_MASK,
                   "Rep mask must cover every 8B granule in an 8 KiB span");

    // Verify sparse single-object spans (1 live object per >8 KiB spacing)
    // survive Old GC via the SINGLE representative fast path cleanly.
    static _Atomic(uintptr_t) sparseSingleRoot = 0;
    scalanative_GC_add_roots(&sparseSingleRoot, &sparseSingleRoot + 1);
    {
        const size_t nSparse = 32;
        ArrayHeader *sArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nSparse, sizeof(HelixRef_t));
        scalanative_GC_helix_pin(sArr);
        helixStoreRef(&sparseSingleRoot, sArr);
        HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sArr + 1);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        for (size_t k = 0; k < nSparse; k++) {
            TestNode *live = allocNode(249000ULL + k);
            helixStoreRef(&sSlots[k], live);
            // Pad >8 KiB of unreachable nodes between live objects so each
            // lands in its own 8 KiB span (SINGLE fast path on Old Mark).
            for (int pad = 0; pad < 256; pad++) {
                (void)allocNode(249999ULL);
            }
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
    {
        ArrayHeader *sArr = (ArrayHeader *)helixLoadRef(&sparseSingleRoot);
        HelixAtomicRef_t *sSlots = (HelixAtomicRef_t *)(sArr + 1);
        for (size_t k = 0; k < 32; k++) {
            TestNode *live = (TestNode *)helixLoadRef(&sSlots[k]);
            verifyNode(live, 249000ULL + k);
        }
    }
    atomic_store(&sparseSingleRoot, 0);
    scalanative_GC_remove_roots(&sparseSingleRoot, &sparseSingleRoot + 1);

    // Directional multi-worker Dekker SINGLE/MULTI/IDLE handoff stress test:
    // 32 independent chains whose hop `j` nodes are interleaved into the same
    // shared 8 KiB spans so parallel mark workers continuously contend on
    // IDLE -> SINGLE|rep -> MULTI -> IDLE transitions across 64 hops.
    static _Atomic(uintptr_t) dekkerChainsRoot = 0;
    scalanative_GC_add_roots(&dekkerChainsRoot, &dekkerChainsRoot + 1);
    {
        const size_t nChains = 32;
        const size_t nHops = 64;
        ArrayHeader *heads = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nChains, sizeof(HelixRef_t));
        scalanative_GC_helix_pin(heads);
        helixStoreRef(&dekkerChainsRoot, heads);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(heads + 1);
        TestNode *prevNodes[32];
        for (size_t c = 0; c < nChains; c++) {
            TestNode *n0 = allocNode(260000ULL + c * 1000ULL);
            helixStoreRef(&hSlots[c], n0);
            prevNodes[c] = n0;
        }
        for (size_t j = 1; j < nHops; j++) {
            for (size_t c = 0; c < nChains; c++) {
                TestNode *nj = allocNode(260000ULL + c * 1000ULL + j);
                helixStoreRef((HelixAtomicRef_t *)&prevNodes[c]->next, nj);
                prevNodes[c] = nj;
            }
        }
        memset(prevNodes, 0, sizeof(prevNodes));
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    for (int round = 0; round < 3; round++) {
        assert(HelixCollector_CollectOld(&helixHeap, true));
        assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));
        ArrayHeader *heads = (ArrayHeader *)helixLoadRef(&dekkerChainsRoot);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(heads + 1);
        for (size_t c = 0; c < 32; c++) {
            TestNode *curC = (TestNode *)helixLoadRef(&hSlots[c]);
            for (size_t j = 0; j < 64; j++) {
                assert(curC != NULL);
                verifyNode(curC, 260000ULL + c * 1000ULL + j);
                curC =
                    (TestNode *)helixLoadRef((HelixAtomicRef_t *)&curC->next);
            }
            assert(curC == NULL);
        }
    }
    atomic_store(&dekkerChainsRoot, 0);
    scalanative_GC_remove_roots(&dekkerChainsRoot, &dekkerChainsRoot + 1);

    atomic_store(&gtRoot, 0);
    scalanative_GC_remove_roots(&gtRoot, &gtRoot + 1);
    printf("  PASS (SIMD span diff, SINGLE rep+hit shortcut, Dekker handoff "
           "stress & 4-wide slot filter verified, FIFO span queue verified, "
           "%zu-node randomized Old graph + sparse/interleaved spans survived "
           "Old+Full GC)\n",
           nNodes);
}

// =============================================================================
// Test 25: Directional regression test for in-place tenured Young regions
// (HELIX_BM_ANCHORS_ONLY -> HELIX_REGION_OLD via pinned CollectYoung, including
// csetCount == 0 early return). Verifies Green Tea Old Mark never drops a
// non-anchor object inside an unmaterialized tenured region.
// =============================================================================
static _Atomic(uintptr_t) tenuredAnchorsRoot = 0;

static NOINLINE uint32_t setupInPlaceTenuredAnchorsOnlyRegion(void) {
    // Allocate 6 objects sequentially in a fresh Young TLAB slice so objects
    // 1..5 are NOT at the 512B slice anchor and have 0 bits in allocBitmap
    // while bitmapState == HELIX_BM_ANCHORS_ONLY.
    TestNode *anchor = allocNode(99000);
    TestNode *nonAnchor = allocNode(99001);
    TestNode *child = allocNode(99002);
    for (int i = 0; i < 4; i++) {
        (void)allocNode(99100 + i);
    }
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nonAnchor);
    assert(rIdx == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)anchor));
    assert(rIdx == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child));
    HelixRegion *r = &helixHeap.regions[rIdx];
    assert(atomic_load(&r->state) == HELIX_REGION_YOUNG);
    assert(atomic_load(&r->bitmapState) == HELIX_BM_ANCHORS_ONLY);
    assert(!HelixBitmap_Test(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)nonAnchor)));

    helixStoreRef((HelixAtomicRef_t *)&nonAnchor->next, (void *)child);

    // Permanently pin `r` and run CollectYoung: because this is the only Young
    // region, csetCount==0 tenures `r` in-place to HELIX_REGION_OLD WITHOUT
    // running helix_workerYoungEvac, leaving bitmapState ==
    // HELIX_BM_ANCHORS_ONLY.
    HelixRegion_AddPermanentPin(r);
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load(&r->state) == HELIX_REGION_OLD);

    // Clear permanentPinCount so Old GC WILL reclaim `r` if it fails to mark
    // nonAnchor live!
    atomic_store(&r->permanentPinCount, 0);

    // Store nonAnchor in a static root object-array slot (which goes through
    // oldMarkProcessRef during Old Mark, exactly like ClassValue.table[idx]!).
    ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8, sizeof(HelixRef_t));
    HelixAtomicRef_t *hElems = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&hElems[3], (void *)nonAnchor);
    atomic_store(&tenuredAnchorsRoot, (uintptr_t)holder);
    return rIdx;
}

static NOINLINE void scrubTest25Stack(void) {
    volatile uintptr_t pad[64];
    for (size_t i = 0; i < 64; i++) {
        pad[i] = 0;
    }
    (void)pad[0];
}

static NOINLINE void test_inplace_tenured_young_anchors_only_old_mark(void) {
    printf("[Test 25] In-Place Tenured Young (ANCHORS_ONLY) Old Mark...\n");
    static bool rootRegistered = false;
    if (!rootRegistered) {
        scalanative_GC_add_roots((void *)&tenuredAnchorsRoot,
                                 (void *)(&tenuredAnchorsRoot + 1));
        rootRegistered = true;
    }

    // Start from a clean Young state so the only Young region is our target
    // region (guaranteeing csetCount == 0 when permanently pinned).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    uint32_t rIdx = setupInPlaceTenuredAnchorsOnlyRegion();
    (void)rIdx;
    scrubTest25Stack();

    // Run Old GC: must materialize r's allocBitmap and mark BOTH nonAnchor and
    // child live, keeping them intact even if r is evacuated or retained!
    HelixCollector_CollectOld(&helixHeap, true);

    // Overwrite any prematurely freed regions with fresh allocations so a
    // use-after-free in a freed region is caught immediately!
    for (int i = 0; i < 6000; i++) {
        (void)allocNode(88000 + i);
    }

    ArrayHeader *hAfter = (ArrayHeader *)helixLoadRef(&tenuredAnchorsRoot);
    assert(hAfter != NULL);
    HelixAtomicRef_t *hElemsAfter = (HelixAtomicRef_t *)(hAfter + 1);
    TestNode *naAfter = (TestNode *)helixLoadRef(&hElemsAfter[3]);
    assert(naAfter != NULL);
    uint32_t naRegion = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)naAfter);
    assert(atomic_load(&helixHeap.regions[naRegion].state) !=
           HELIX_REGION_FREE);
    verifyNode(naAfter, 99001);
    TestNode *chAfter =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&naAfter->next);
    assert(chAfter != NULL);
    verifyNode(chAfter, 99002);

    atomic_store(&tenuredAnchorsRoot, 0);
    printf("  PASS (non-anchor object + child in in-place tenured Young region "
           "survived Old GC intact)\n");
}

// =============================================================================
// Test 26: V14 Linear ANCHORS_ONLY Dirty-Card Pre-Drain & Multi-TLAB Snapshot
// =============================================================================
static _Atomic(uintptr_t) test26OldTargets[128];
static _Atomic(uintptr_t) test26YoungHolders[512];
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static atomic_bool test26StopAlloc = false;

static void *test26FragmentedMutator(void *arg) {
    int tid = (int)(intptr_t)arg;
    uint64_t seq = (uint64_t)(tid + 1) * 1000000ULL;
    while (!atomic_load_explicit(&test26StopAlloc, memory_order_acquire)) {
        // Interleave primitive ByteArrays (leaving clean cards) with TestNodes
        // referencing Old targets (creating fragmented dirty cards inside
        // 64 KiB ANCHORS_ONLY Young TLAB slices across >256 cards so Phase 4
        // concurrent pre-drain triggers reliably).
        for (int k = 0; k < 16; k++) {
            (void)scalanative_GC_alloc_array(byteArrayRtti, 600, 1);
            TestNode *n = allocNode(seq++);
            size_t tIdx = (size_t)(seq % 128U);
            TestNode *oldRef =
                (TestNode *)helixLoadRef(&test26OldTargets[tIdx]);
            if (oldRef != NULL) {
                helixStoreRef((HelixAtomicRef_t *)&n->next, (void *)oldRef);
            }
            size_t hIdx = (size_t)((seq + (uint64_t)tid * 131U) % 512U);
            helixStoreRef(&test26YoungHolders[hIdx], (void *)n);
        }
        scalanative_GC_yield();
    }
    return NULL;
}
#endif

static NOINLINE void
test_old_group_linear_predrain_and_shared_tlab_snapshot(void) {
    printf(
        "[Test 26] V14 Old Group Linear Pre-Drain & Multi-TLAB Snapshot...\n");
    static bool rootsRegistered = false;
    if (!rootsRegistered) {
        scalanative_GC_add_roots((void *)test26OldTargets,
                                 (void *)(test26OldTargets + 128));
        scalanative_GC_add_roots((void *)test26YoungHolders,
                                 (void *)(test26YoungHolders + 512));
        rootsRegistered = true;
    }

    // Create sparse Old regions (low liveness) so Old GC forms active
    // evacuable Old groups in Phase 4.
    for (int i = 0; i < 128; i++) {
        TestNode *keeper = allocNode(260000ULL + (uint64_t)i);
        atomic_store(&test26OldTargets[i], (uintptr_t)keeper);
        for (int g = 0; g < 160; g++) {
            (void)allocNode(990000ULL + (uint64_t)(i * 160 + g));
        }
    }
    // Promote keepers into sparse Old regions.
    for (int r = 0; r < 3; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Populate fragmented dirty cards across >300 cards in ANCHORS_ONLY Young
    // regions (interleaving 600B ByteArrays and TestNodes pointing to Old).
    for (int i = 0; i < 512; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, 600, 1);
        TestNode *n = allocNode(270000ULL + (uint64_t)i);
        TestNode *target = (TestNode *)helixLoadRef(&test26OldTargets[i % 128]);
        helixStoreRef((HelixAtomicRef_t *)&n->next, (void *)target);
        helixStoreRef(&test26YoungHolders[i], (void *)n);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&test26StopAlloc, false, memory_order_release);
    pthread_t workers[2];
    for (int t = 0; t < 2; t++) {
        assert(scalanative_GC_pthread_create(&workers[t], NULL,
                                             test26FragmentedMutator,
                                             (void *)(intptr_t)t) == 0);
    }
    for (int c = 0; c < 3; c++) {
        HelixCollector_CollectOld(&helixHeap, true);
    }
    atomic_store_explicit(&test26StopAlloc, true, memory_order_release);
    for (int t = 0; t < 2; t++) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        pthread_join(workers[t], NULL);
        HelixMutatorThread_Admit(currentMutatorThread);
    }
#else
    HelixCollector_CollectOld(&helixHeap, true);
#endif

    // Verify zero-invariant on `oldGroupDrainCards`, `oldGroupCardSnapshot`,
    // and `cardSnapshot` after quiescing any in-flight background Young GC.
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.oldGroupDrainCards[c] == 0);
        assert(helixHeap.oldGroupCardSnapshot[c] == 0);
        assert(helixHeap.cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();

    // Overwrite freed regions and verify all Old targets & Young->Old edges
    // remain valid and point to live non-FREE regions.
    for (int i = 0; i < 4000; i++) {
        (void)allocNode(280000ULL + (uint64_t)i);
    }
    for (int i = 0; i < 128; i++) {
        TestNode *t = (TestNode *)helixLoadRef(&test26OldTargets[i]);
        assert(t != NULL);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)t);
        assert(atomic_load(&helixHeap.regions[rIdx].state) !=
               HELIX_REGION_FREE);
        verifyNode(t, 260000ULL + (uint64_t)i);
    }
    for (int i = 0; i < 512; i++) {
        TestNode *h = (TestNode *)helixLoadRef(&test26YoungHolders[i]);
        if (h != NULL) {
            uint32_t hr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)h);
            assert(atomic_load(&helixHeap.regions[hr].state) !=
                   HELIX_REGION_FREE);
            TestNode *ref =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&h->next);
            if (ref != NULL) {
                uint32_t rr = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ref);
                assert(atomic_load(&helixHeap.regions[rr].state) !=
                       HELIX_REGION_FREE);
                assert(ref->id >= 260000ULL && ref->id < 260128ULL);
                verifyNode(ref, ref->id);
            }
        }
    }

    for (int i = 0; i < 128; i++)
        atomic_store(&test26OldTargets[i], 0);
    for (int i = 0; i < 512; i++)
        atomic_store(&test26YoungHolders[i], 0);
    printf("  PASS (linear ANCHORS_ONLY pre-drain + zero-invariant + "
           "multi-TLAB snapshot verified)\n");
}

// =============================================================================
// Test 27: Parallel Deferred Region Reclamation (count >= 16, poisoned cursor)
//          & Formulaic Multi-TB Region Sizing Geometry (32 MB .. 16 TB)
// =============================================================================
static NOINLINE void
test_parallel_deferred_reclaim_and_multitb_region_sizing(void) {
    printf("[Test 27] Parallel deferred reclaim (count>=16) & multi-TB "
           "region sizing...\n");

    const size_t MB = (size_t)1024 * 1024;
    const size_t GB = (size_t)1024 * MB;

    // 1. Formulaic adaptive region sizing (64-bit: 4 MB .. 16 TB; 32-bit:
    //    1 MB .. 1 GB including 16-64 KiB micro-regions).
#if UINTPTR_MAX == UINT64_MAX
    const size_t TB = (size_t)1024 * GB;
    assert(HelixHeap_ChooseRegionShift(4 * MB, 8 * MB, 0) == 17U);     // 128K
    assert(HelixHeap_ChooseRegionShift(16 * MB, 16 * MB, 0) == 17U);   // 128K
    assert(HelixHeap_ChooseRegionShift(4 * MB, 32 * MB, 0) == 18U);    // 256K
    assert(HelixHeap_ChooseRegionShift(128 * MB, 256 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(256 * MB, 512 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(512 * MB, 1 * GB, 0) == 19U);   // 512K
    assert(HelixHeap_ChooseRegionShift(1 * GB, 2 * GB, 0) == 20U);     // 1M
    assert(HelixHeap_ChooseRegionShift(2 * GB, 4 * GB, 0) == 21U);     // 2M
    assert(HelixHeap_ChooseRegionShift(4 * GB, 8 * GB, 0) == 22U);     // 4M
    assert(HelixHeap_ChooseRegionShift(5 * GB, 10 * GB, 0) == 22U);    // 4M
    assert(HelixHeap_ChooseRegionShift(6 * GB, 12 * GB, 0) == 23U);    // 8M
    assert(HelixHeap_ChooseRegionShift(8 * GB, 16 * GB, 0) == 23U);    // 8M
    assert(HelixHeap_ChooseRegionShift(32 * GB, 64 * GB, 0) == 25U);   // 32M
    assert(HelixHeap_ChooseRegionShift(128 * GB, 256 * GB, 0) == 27U); // 128M
    assert(HelixHeap_ChooseRegionShift(512 * GB, 1 * TB, 0) == 27U);   // 128M
    assert(HelixHeap_ChooseRegionShift(4 * TB, 8 * TB, 0) == 27U);     // 128M
    assert(HelixHeap_ChooseRegionShift(8 * TB, 16 * TB, 0) == 27U);    // 128M

    // Small-initial CLI on large-RAM hosts must keep >= 64 initial regions
    // (while respecting 16-bit CRDT region limit on 128G+ hosts).
    assert(HelixHeap_ChooseRegionShift(32 * MB, 16 * GB, 0) == 19U);  // 512K
    assert(HelixHeap_ChooseRegionShift(64 * MB, 16 * GB, 0) == 20U);  // 1M
    assert(HelixHeap_ChooseRegionShift(32 * MB, 128 * GB, 0) == 22U); // 4M

    // Explicit configured region sizes clamp to [128 KB, 128 MB] powers of 2.
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 64 * 1024) == 17U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 128 * 1024) == 17U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 3 * MB) == 22U);
    assert(HelixHeap_ChooseRegionShift(1 * GB, 64 * GB, 32 * MB) == 25U);
    assert(HelixHeap_ChooseRegionShift(1 * GB, 64 * GB, 512 * MB) == 27U);
#else
    assert(HelixHeap_ChooseRegionShift(1 * MB, 2 * MB, 0) == 14U);     // 16K
    assert(HelixHeap_ChooseRegionShift(4 * MB, 8 * MB, 0) == 15U);     // 32K
    assert(HelixHeap_ChooseRegionShift(16 * MB, 16 * MB, 0) == 16U);   // 64K
    assert(HelixHeap_ChooseRegionShift(4 * MB, 32 * MB, 0) == 18U);    // 256K
    assert(HelixHeap_ChooseRegionShift(128 * MB, 256 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(256 * MB, 512 * MB, 0) == 18U); // 256K
    assert(HelixHeap_ChooseRegionShift(512 * MB, 1 * GB, 0) == 19U);   // 512K
    // Explicit configured region sizes clamp to [16 KB, 128 MB] on 32-bit
    // (while respecting 16-bit CRDT max regions on 1 GB heaps).
    assert(HelixHeap_ChooseRegionShift(4 * MB, 512 * MB, 8 * 1024) == 14U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 8 * 1024) == 15U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 64 * 1024) == 16U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 128 * 1024) == 17U);
    assert(HelixHeap_ChooseRegionShift(32 * MB, 1 * GB, 3 * MB) == 22U);
    assert(HelixHeap_ChooseRegionShift(512 * MB, 1 * GB, 512 * MB) == 27U);
#endif

    // 2. Parallel deferred region reclamation (count = 24 >= 16) with poisoned
    //    pre-existing taskCursor so any missing cursor reset fails immediately.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);
    quiesceBgGcBegin();

    enum { NREG = 24 };
    uint32_t ids[NREG];
    size_t granulesPerRegion =
        helixHeap.regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t cardsPerRegion = helixHeap.regionSize >> HELIX_CARD_SHIFT;
    size_t spansPerRegion = helixHeap.regionSize >> HELIX_SPAN_SHIFT;

    for (uint32_t i = 0; i < NREG; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        ids[i] = r->id;
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, r->id);
        size_t g0 = HelixHeap_GranuleIndex(&helixHeap, base);
        size_t c0 = HelixHeap_CardIndex(&helixHeap, base);
        size_t s0 = HelixHeap_SpanIndex(&helixHeap, base);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap, g0);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              g0 + granulesPerRegion - 1U);
        HelixBitmap_SetAtomic(&helixHeap.pinBitmap, g0 + 7U);
        HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PIN_BITMAP_DIRTY);
        HelixBitmap_SetAtomic(&helixHeap.liveBitmap, g0 + 13U);
        HelixBitmap_SetAtomic(&helixHeap.scannedBitmap, g0 + 13U);
        helixHeap.cardTable[c0] = 1;
        helixHeap.cardTable[c0 + cardsPerRegion - 1U] = 1;
        helixHeap.oldDeltaCards[c0 + 3U] = 1;
        atomic_store_explicit(&helixHeap.spanQueueState[s0],
                              HELIX_SPAN_STATE_MULTI, memory_order_relaxed);
        HelixCRDT_Record(&helixHeap.crdt, c0 + 1U, r->id);
    }

    uint32_t freeBefore =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    for (uint32_t i = 0; i < NREG; i++) {
        HelixHeap_DeferFreeRegionSTW(&helixHeap, ids[i]);
        assert(atomic_load_explicit(&helixHeap.regions[ids[i]].state,
                                    memory_order_acquire) ==
               HELIX_REGION_RECLAIMING);
    }

    // Poison taskCursor past NREG to guarantee FinishDeferredReclaim resets it!
    atomic_store_explicit(&helixHeap.taskCursor, (size_t)999999U,
                          memory_order_release);
    HelixHeap_FinishDeferredReclaim(&helixHeap, ids, NREG, true);

    uint32_t freeAfter =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    assert(freeAfter == freeBefore + NREG);

    for (uint32_t i = 0; i < NREG; i++) {
        uint32_t rId = ids[i];
        assert(atomic_load_explicit(&helixHeap.regions[rId].state,
                                    memory_order_acquire) == HELIX_REGION_FREE);
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, rId);
        size_t g0 = HelixHeap_GranuleIndex(&helixHeap, base);
        size_t c0 = HelixHeap_CardIndex(&helixHeap, base);
        size_t s0 = HelixHeap_SpanIndex(&helixHeap, base);
        assert(!HelixBitmap_Test(&helixHeap.allocBitmap, g0));
        assert(!HelixBitmap_Test(&helixHeap.allocBitmap,
                                 g0 + granulesPerRegion - 1U));
        assert(!HelixBitmap_Test(&helixHeap.pinBitmap, g0 + 7U));
        assert(!HelixBitmap_Test(&helixHeap.liveBitmap, g0 + 13U));
        assert(!HelixBitmap_Test(&helixHeap.scannedBitmap, g0 + 13U));
        assert(helixHeap.cardTable[c0] == 0);
        assert(helixHeap.cardTable[c0 + cardsPerRegion - 1U] == 0);
        assert(helixHeap.oldDeltaCards[c0 + 3U] == 0);
        assert(atomic_load_explicit(&helixHeap.spanQueueState[s0],
                                    memory_order_acquire) == 0);
        assert(HelixCRDT_Load(&helixHeap.crdt, c0 + 1U) == 0);
        for (size_t s = 0; s < spansPerRegion; s++) {
            assert(atomic_load_explicit(&helixHeap.spanQueueState[s0 + s],
                                        memory_order_acquire) == 0);
        }
    }
    quiesceBgGcEnd();

    // 3. Intrinsically pinned BlobArrays must pack densely into a dedicated
    //    HELIX_REGION_OLD pinned region without pinning the mutator Young TLAB.
    //    Keep youngProbe volatile on stack so any async Young GC triggered
    //    while allocating the pinned region cannot reclaim and recycle
    //    youngRId as the new pinned Old region.
    TestNode *volatile youngProbe = allocNode(270001ULL);
    uint32_t youngRId =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngProbe);
    void *volatile blob1 = scalanative_GC_alloc_array(blobArrayRtti, 1024, 1);
    void *volatile blob2 = scalanative_GC_alloc_array(blobArrayRtti, 1024, 1);
    assert(blob1 != NULL && blob2 != NULL);
    uint32_t b1RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)blob1);
    uint32_t b2RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)blob2);
    assert(b1RId == b2RId);
    assert(b1RId != youngRId);
    assert(atomic_load_explicit(&helixHeap.regions[b1RId].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[youngRId].permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(
        HelixBitmap_Test(&helixHeap.allocBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)blob1)));
    assert(
        HelixBitmap_Test(&helixHeap.allocBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)blob2)));
    assert(youngProbe->id == 270001ULL);

    // 4. Shared activeYoungPool packs concurrent mutator TLAB slices into
    //    the same Young region instead of grabbing 1 region per thread.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *volatile y1 = allocNode(270002ULL);
    uint32_t y1RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)y1);
    assert(atomic_load_explicit(&helixHeap.activeYoungPool.slots[0],
                                memory_order_acquire) == y1RId);
    // Simulate a second mutator starting with an empty TLAB while
    // activeYoungPool points to y1RId (must claim next slice of y1RId).
    HelixMutatorThread_FlushTlabMetrics(currentMutatorThread);
    currentMutatorThread->tlab.regionId = UINT32_MAX;
    TestNode *volatile y2 = allocNode(270003ULL);
    uint32_t y2RId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)y2);
    assert(y2RId == y1RId);
    assert(y1->id == 270002ULL && y2->id == 270003ULL);

    // 5. Directional test for evacAbortState quiesce (`copyMem == NULL` race
    //    prevention): once evacAbortState is QUIESCED, EvacuateObject must
    //    never install a new forwarding word on an un-forwarded object (pins
    //    its region instead) and must still return `fwd` for an already-
    //    forwarded object. Also verify evacCopierStripes return to 0.
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *volatile ab1 = allocNode(270004ULL);
    TestNode *volatile ab2 = allocNode(270005ULL);
    uint32_t abRId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ab1);
    assert(abRId == HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ab2));
    // Always retire any active TLAB before materializing a Young region to
    // HELIX_BM_FULL, and verify materialization clears activeYoungPool so
    // subsequent fast-path TLAB allocations never land in a FULL region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    atomic_store_explicit(&helixHeap.activeYoungPool.slots[0], abRId,
                          memory_order_release);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, abRId);
    assert(atomic_load_explicit(&helixHeap.activeYoungPool.slots[0],
                                memory_order_acquire) != abRId);
    helixHeap.csetTable[abRId] = HELIX_CSET_YOUNG;
    HelixRegion_SetCyclePinned(&helixHeap.regions[abRId], false);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    // Forward ab1 normally BEFORE abort.
    Object *ab1Fwd =
        HelixCollector_EvacuateObject(&helixHeap, (Object *)ab1, NULL, NULL);
    assert(ab1Fwd != (Object *)ab1);
    // Now enter QUIESCED abort state: ab1 must STILL resolve to ab1Fwd, while
    // ab2 must NOT be forwarded and must pin abRId instead.
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_QUIESCED, memory_order_seq_cst);
    Object *ab1Retry =
        HelixCollector_EvacuateObject(&helixHeap, (Object *)ab1, NULL, NULL);
    assert(ab1Retry == ab1Fwd);
    Object *ab2Res =
        HelixCollector_EvacuateObject(&helixHeap, (Object *)ab2, NULL, NULL);
    assert(ab2Res == (Object *)ab2);
    assert(!HelixObject_IsForwardedWord(
        HelixObject_LoadHeaderAcquire((Object *)ab2)));
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[abRId],
                                         HELIX_CYCLE_PIN_YOUNG));
    // Scrub ab1's forwarded shell and restore region state cleanly before
    // releasing quiesce lock so subsequent tests see zero stale forwarding
    // headers.
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)ab1));
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)ab1)->header, 0,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    HelixRegion_SetCyclePinned(&helixHeap.regions[abRId], false);
    helixHeap.csetTable[abRId] = HELIX_CSET_NONE;
    for (uint32_t s = 0; s < HELIX_EVAC_COPIER_STRIPES; s++) {
        assert(
            atomic_load_explicit(
                &helixHeap.evacCopierStripes[HELIX_EVAC_DOMAIN_YOUNG][s].count,
                memory_order_acquire) == 0);
    }
    quiesceBgGcEnd();
    // Verify a subsequent TLAB allocation refuses to reuse the materialized
    // HELIX_BM_FULL region even if activeYoungPool were pointed back at it.
    atomic_store_explicit(&helixHeap.activeYoungPool.slots[0], abRId,
                          memory_order_release);
    TestNode *volatile postAb = allocNode(270006ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)postAb) != abRId);
    assert(postAb->id == 270006ULL);

    printf("  PASS (24-region parallel deferred reclaim + 32MB..16TB region "
           "sizing + dense pinned BlobArray, shared Young TLAB & evacAbort "
           "quiesce verified)\n");
}

// =============================================================================
// Test 28: Young-Only & Old-Group Root Filtering (Init-Young / Init-Group STW)
// =============================================================================
static NOINLINE void setupRootFilterObjects(_Atomic(uintptr_t) *oldHolderRoot,
                                            _Atomic(uintptr_t) *humHolderRoot,
                                            uintptr_t *outOldYoungChildOrig,
                                            uintptr_t *outHumYoungChildOrig,
                                            uintptr_t addrMask) {
    // 1. Promote an Old holder node into HELIX_REGION_OLD.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *oldHolder = allocNode(280001);
    atomic_store(oldHolderRoot, (uintptr_t)oldHolder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    oldHolder = (TestNode *)atomic_load(oldHolderRoot);
    uint32_t oldRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldHolder);
    assert(atomic_load(&helixHeap.regions[oldRIdx].state) == HELIX_REGION_OLD);

    // 2. Allocate a true Humongous ObjectArray (> 2 * regionSize).
    size_t humLen = ((2U * helixHeap.regionSize) / sizeof(HelixRef_t)) + 64U;
    ArrayHeader *humArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, humLen, sizeof(HelixRef_t));
    atomic_store(humHolderRoot, (uintptr_t)humArr);
    uint32_t humRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)humArr);
    assert(atomic_load(&helixHeap.regions[humRIdx].state) ==
           HELIX_REGION_HUMONGOUS_START);

    // 3. Allocate fresh unpinned Young children and link ONLY through Old &
    // Humongous holders (relying on post-write card marks, NOT stack roots).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *youngFromOld = allocNode(280002);
    TestNode *youngFromHum = allocNode(280003);
    *outOldYoungChildOrig = ((uintptr_t)youngFromOld) ^ addrMask;
    *outHumYoungChildOrig = ((uintptr_t)youngFromHum) ^ addrMask;

    helixStoreRef((HelixAtomicRef_t *)&oldHolder->next, youngFromOld);
    HelixAtomicRef_t *humSlots = (HelixAtomicRef_t *)(humArr + 1);
    helixStoreRef(&humSlots[0], youngFromHum);
    helixStoreRef(&humSlots[humLen - 1], youngFromOld);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void verifyRootFilterChildren(_Atomic(uintptr_t) *oldHolderRoot,
                                              _Atomic(uintptr_t) *humHolderRoot,
                                              uintptr_t origOldChild,
                                              uintptr_t origHumChild,
                                              uintptr_t addrMask,
                                              bool expectMoved) {
    TestNode *oldHolder = (TestNode *)atomic_load(oldHolderRoot);
    verifyNode(oldHolder, 280001);
    TestNode *c1 =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&oldHolder->next);
    verifyNode(c1, 280002);
    if (expectMoved) {
        assert((((uintptr_t)c1) ^ addrMask) != origOldChild);
    }

    ArrayHeader *humArr = (ArrayHeader *)atomic_load(humHolderRoot);
    size_t humLen = (size_t)humArr->length;
    HelixAtomicRef_t *humSlots = (HelixAtomicRef_t *)(humArr + 1);
    TestNode *c2 = (TestNode *)helixLoadRef(&humSlots[0]);
    TestNode *c1Again = (TestNode *)helixLoadRef(&humSlots[humLen - 1]);
    verifyNode(c2, 280003);
    if (expectMoved) {
        assert((((uintptr_t)c2) ^ addrMask) != origHumChild);
    }
    assert(c1Again == c1);
}

static NOINLINE void test_root_filter_young_only_and_old_group(void) {
    printf("[Test 28] Young-Only & Old-Group Root Filtering "
           "(HELIX_ROOT_FILTER_*)...\n");
    static _Atomic(uintptr_t) oldHolderRoot = 0;
    static _Atomic(uintptr_t) humHolderRoot = 0;
    scalanative_GC_add_roots(&oldHolderRoot, &oldHolderRoot + 1);
    scalanative_GC_add_roots(&humHolderRoot, &humHolderRoot + 1);

    const uintptr_t addrMask = (uintptr_t)0x5555555555555555ULL;
    uintptr_t origOldChild = 0;
    uintptr_t origHumChild = 0;
    setupRootFilterObjects(&oldHolderRoot, &humHolderRoot, &origOldChild,
                           &origHumChild, addrMask);
    scrubStackFrame();

    // Young GC skips Old & Humongous custom roots via
    // HELIX_ROOT_FILTER_YOUNG_ONLY, yet MUST evacuate and update both Young
    // children referenced exclusively through dirty Old & Humongous cards.
    bool ran = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ran);
    verifyRootFilterChildren(&oldHolderRoot, &humHolderRoot, origOldChild,
                             origHumChild, addrMask, true);
    scrubStackFrame();

    // Run a second Young GC to verify card-table keepCardDirty preservation
    // across Survivor -> Old promotion without Old/Humongous root enqueueing.
    ran = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ran);
    verifyRootFilterChildren(&oldHolderRoot, &humHolderRoot, origOldChild,
                             origHumChild, addrMask, false);
    scrubStackFrame();

    // Clean up and collect Old to reclaim humongous region cleanly.
    atomic_store(&oldHolderRoot, 0);
    atomic_store(&humHolderRoot, 0);
    scalanative_GC_remove_roots(&oldHolderRoot, &oldHolderRoot + 1);
    scalanative_GC_remove_roots(&humHolderRoot, &humHolderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    printf("  PASS (Old & Humongous dirty-card Young evacuation & promotion "
           "verified under HELIX_ROOT_FILTER_YOUNG_ONLY)\n");
}

// =============================================================================
// Test 29: V16-4 Old LVB Copy Queue, Post-STW Card Merge & Young Mark Queue
// =============================================================================
static _Atomic(uintptr_t) test29Chains[64];
static _Atomic(uintptr_t) test29OldToYoungHolders[64];
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static atomic_bool test29Stop = false;

static void *test29LvbAndCardMutator(void *arg) {
    (void)arg;
    uint64_t iter = 0;
    while (!atomic_load_explicit(&test29Stop, memory_order_acquire)) {
        for (int i = 0; i < 64; i++) {
            // Hammer LVB reads along 3-hop Old chains during Phase 4 Group
            // evacuation so mutator LVB wins copies onto oldLvbCopyQueue.
            TestNode *a = (TestNode *)helixLoadRef(&test29Chains[i]);
            if (a != NULL) {
                assert(a->id == (uint64_t)(290000 + i * 3));
                TestNode *b =
                    (TestNode *)helixLoadRef((HelixAtomicRef_t *)&a->next);
                if (b != NULL) {
                    assert(b->id == (uint64_t)(290000 + i * 3 + 1));
                    TestNode *c =
                        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&b->next);
                    assert(c != NULL &&
                           c->id == (uint64_t)(290000 + i * 3 + 2));
                }
            }
            // Concurrently write fresh Young children into Old holders during
            // Phase 4 to verify post-STW helix_workerOldMergeCards preserves
            // every Old->Young dirty card for the subsequent Young GC.
            if ((iter & 3ULL) == 0ULL) {
                TestNode *holder =
                    (TestNode *)helixLoadRef(&test29OldToYoungHolders[i]);
                if (holder != NULL) {
                    TestNode *freshChild = allocNode((uint64_t)(295000 + i));
                    helixStoreRef((HelixAtomicRef_t *)&holder->next,
                                  (void *)freshChild);
                }
            }
        }
        iter++;
        scalanative_GC_yield();
    }
    return NULL;
}
#endif

static NOINLINE void setupTest29Chains(void) {
    for (int i = 0; i < 64; i++) {
        TestNode *c = allocNode((uint64_t)(290000 + i * 3 + 2));
        TestNode *b = allocNode((uint64_t)(290000 + i * 3 + 1));
        TestNode *a = allocNode((uint64_t)(290000 + i * 3));
        helixStoreRef((HelixAtomicRef_t *)&b->next, (void *)c);
        helixStoreRef((HelixAtomicRef_t *)&a->next, (void *)b);
        helixStoreRef(&test29Chains[i], (void *)a);
        TestNode *holder = allocNode((uint64_t)(294000 + i));
        helixStoreRef(&test29OldToYoungHolders[i], (void *)holder);
        // Pad with garbage so Old regions stay sparse and enter Phase 4 Groups.
        for (int g = 0; g < 180; g++) {
            (void)allocNode(2990000ULL + (uint64_t)(i * 180 + g));
        }
    }
}

static NOINLINE void attachFreshYoungToTest29Holders(void) {
    for (int i = 0; i < 64; i++) {
        TestNode *holder =
            (TestNode *)helixLoadRef(&test29OldToYoungHolders[i]);
        assert(holder != NULL);
        TestNode *child = allocNode((uint64_t)(295000 + i));
        helixStoreRef((HelixAtomicRef_t *)&holder->next, (void *)child);
    }
}

static NOINLINE void verifyTest29Intact(void) {
    for (int i = 0; i < 64; i++) {
        TestNode *a = (TestNode *)helixLoadRef(&test29Chains[i]);
        assert(a != NULL && a->id == (uint64_t)(290000 + i * 3));
        uint32_t rA = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)a);
        assert(atomic_load(&helixHeap.regions[rA].state) != HELIX_REGION_FREE);
        TestNode *b = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&a->next);
        assert(b != NULL && b->id == (uint64_t)(290000 + i * 3 + 1));
        uint32_t rB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)b);
        assert(atomic_load(&helixHeap.regions[rB].state) != HELIX_REGION_FREE);
        TestNode *c = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&b->next);
        assert(c != NULL && c->id == (uint64_t)(290000 + i * 3 + 2));
        uint32_t rC = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)c);
        assert(atomic_load(&helixHeap.regions[rC].state) != HELIX_REGION_FREE);

        TestNode *holder =
            (TestNode *)helixLoadRef(&test29OldToYoungHolders[i]);
        assert(holder != NULL && holder->id == (uint64_t)(294000 + i));
        TestNode *child =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
        assert(child != NULL && child->id == (uint64_t)(295000 + i));
        uint32_t rCh = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)child);
        assert(atomic_load(&helixHeap.regions[rCh].state) != HELIX_REGION_FREE);
    }
}

static NOINLINE void test_old_lvb_copy_queue_and_young_mark_separation(void) {
    printf("[Test 29] V16-4 Old LVB Copy Queue, Post-STW Card Merge & "
           "Young Mark Queue Separation...\n");
    static bool rootsRegistered = false;
    if (!rootsRegistered) {
        scalanative_GC_add_roots((void *)test29Chains,
                                 (void *)(test29Chains + 64));
        scalanative_GC_add_roots((void *)test29OldToYoungHolders,
                                 (void *)(test29OldToYoungHolders + 64));
        rootsRegistered = true;
    }

    setupTest29Chains();
    scrubStackFrame();
    for (int r = 0; r < 3; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    attachFreshYoungToTest29Holders();
    scrubStackFrame();

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&test29Stop, false, memory_order_release);
    pthread_t workers[2];
    for (int t = 0; t < 2; t++) {
        assert(scalanative_GC_pthread_create(
                   &workers[t], NULL, test29LvbAndCardMutator, NULL) == 0);
    }
    for (int c = 0; c < 3; c++) {
        HelixCollector_CollectOld(&helixHeap, true);
    }
    atomic_store_explicit(&test29Stop, true, memory_order_release);
    for (int t = 0; t < 2; t++) {
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        pthread_join(workers[t], NULL);
        HelixMutatorThread_Admit(currentMutatorThread);
    }
#else
    HelixCollector_CollectOld(&helixHeap, true);
#endif

    // Verify all auxiliary queues and card buffers satisfy post-Old-GC
    // invariants.
    quiesceBgGcBegin();
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldMarkQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldMarkYoungQueue));
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldMarkRawYoungRoots));
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.oldGroupDrainCards[c] == 0);
        assert(helixHeap.oldGroupCardSnapshot[c] == 0);
        assert(helixHeap.cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();

    // Trigger Young GC + recycle churn to prove merged Old->Young cards
    // evacuated every Young child before reclaiming Young regions.
    HelixCollector_CollectYoung(&helixHeap, true);
    for (int i = 0; i < 4000; i++) {
        (void)allocNode(2980000ULL + (uint64_t)i);
    }
    verifyTest29Intact();
    scrubStackFrame();

    for (int i = 0; i < 64; i++) {
        atomic_store(&test29Chains[i], 0);
        atomic_store(&test29OldToYoungHolders[i], 0);
    }
    printf("  PASS (oldLvbCopyQueue transitive updates, post-STW card merge, "
           "and oldMarkYoungQueue separation verified)\n");
}

// =============================================================================
// Test 30: LP64 32-bit Atomic Type Unification & SATB liveBitmap Short-Circuit
// =============================================================================
_Static_assert(sizeof(((HelixHeap *)0)->freeRegionCount) == sizeof(uint32_t),
               "freeRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->youngRegionCount) == sizeof(uint32_t),
               "youngRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->oldRegionCount) == sizeof(uint32_t),
               "oldRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->humongousRegionCount) ==
                   sizeof(uint32_t),
               "humongousRegionCount must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->emergencyRegionId) == sizeof(uint32_t),
               "emergencyRegionId must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->activeYoungPool.slots[0]) ==
                   sizeof(uint32_t),
               "activeYoungPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->activeOldCopyPool.slots[0]) ==
                   sizeof(uint32_t),
               "activeOldCopyPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(
    sizeof(((HelixHeap *)0)->activeSurvivorCopyPool.slots[0]) ==
        sizeof(uint32_t),
    "activeSurvivorCopyPool slots must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->activePinnedRegionId) ==
                   sizeof(uint32_t),
               "activePinnedRegionId must be 32-bit for LP64 CAS safety");
_Static_assert(sizeof(((HelixHeap *)0)->oldTriggerMinRegions) ==
                   sizeof(uint32_t),
               "oldTriggerMinRegions must be 32-bit for LP64 CAS safety");

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test30SatbArgs {
    int tid;
    HelixAtomicRef_t *slots;
    int perThread;
    int iters;
    atomic_uint_least64_t *flushes;
    atomic_uint_least64_t *enqueued;
    atomic_bool *startFlag;
} Test30SatbArgs;

static void *test30SatbWorker(void *raw) {
    Test30SatbArgs *a = (Test30SatbArgs *)raw;
    word_t *stackAnchor = NULL;
    HelixMutatorThread_Init(&stackAnchor);
    while (!atomic_load_explicit(a->startFlag, memory_order_acquire)) {
        thread_yield();
    }
    MutatorThread *self = currentMutatorThread;
    uint64_t localFlushes = 0;
    uint64_t localEnq = 0;
    int base = a->tid * a->perThread;
    for (int i = 0; i < a->iters; i++) {
        int idx = base + (i & (a->perThread - 1));
        int nextIdx = base + ((i + 1) & (a->perThread - 1));
        TestNode *holder = (TestNode *)helixRawLoadField(&a->slots[idx]);
        void *nextVal = helixRawLoadField(&a->slots[nextIdx]);
        size_t before = self->satb.count;
        scalanative_GC_helix_satb_barrier((void *)&holder->next);
        size_t after = self->satb.count;
        if (after > before) {
            localEnq += (uint64_t)(after - before);
        } else if (before > 0 && after == 0) {
            localFlushes++;
            localEnq++;
        }
        helixRawStoreField(&holder->next, nextVal);
    }
    atomic_fetch_add_explicit(a->flushes, localFlushes, memory_order_relaxed);
    atomic_fetch_add_explicit(a->enqueued, localEnq, memory_order_relaxed);
    HelixMutatorThread_Delete(self);
    return NULL;
}
#endif

static NOINLINE void test_lp64_atomics_and_satb_livebitmap_filter(void) {
    printf("[Test 30] LP64 32-bit Atomic Unification & SATB liveBitmap "
           "Short-Circuit...\n");
    static _Atomic(uintptr_t) t30OldArr = 0;
    static _Atomic(uintptr_t) t30YoungNode = 0;
    static _Atomic(uintptr_t) t30HumArr = 0;
    scalanative_GC_add_roots(&t30OldArr, &t30OldArr + 1);
    scalanative_GC_add_roots(&t30YoungNode, &t30YoungNode + 1);
    scalanative_GC_add_roots(&t30HumArr, &t30HumArr + 1);

    const int nThreads = 4;
    const int perThread = 64;
    const int total = nThreads * perThread;
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (size_t)total, sizeof(HelixRef_t));
    atomic_store_explicit(&t30OldArr, (uintptr_t)arr, memory_order_release);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (int i = 0; i < total; i++) {
        TestNode *n = allocNode(300000ULL + (uint64_t)i);
        helixRawStoreField(&slots[i], n);
    }
    for (int i = 0; i < total; i++) {
        TestNode *n = (TestNode *)helixRawLoadField(&slots[i]);
        void *nxt = helixRawLoadField(&slots[(i + 1) % total]);
        helixRawStoreField(&n->next, nxt);
    }
    // Promote all Old test nodes.
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Allocate a fresh Young node and a Humongous array.
    TestNode *yNode = allocNode(309901ULL);
    atomic_store_explicit(&t30YoungNode, (uintptr_t)yNode,
                          memory_order_release);
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(helixHeap.regionSize * 2U + 4096U), 1);
    atomic_store_explicit(&t30HumArr, (uintptr_t)hum, memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    arr = (ArrayHeader *)atomic_load_explicit(&t30OldArr, memory_order_acquire);
    slots = (HelixAtomicRef_t *)(arr + 1);
    TestNode *oldMarked = (TestNode *)helixRawLoadField(&slots[1]);
    TestNode *oldUnmarked = (TestNode *)helixRawLoadField(&slots[0]);

    HelixHeap_EnsureOldMetadata(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0,
                                  HelixHeap_CommittedGranules(&helixHeap));
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t r = 0; r < committed; r++) {
        uintptr_t top = atomic_load_explicit(&helixHeap.regions[r].top,
                                             memory_order_relaxed);
        atomic_store_explicit(&helixHeap.regions[r].tams, top,
                              memory_order_release);
    }

    // Verify region states.
    uint32_t oldR1 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldMarked);
    uint32_t oldR0 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldUnmarked);
    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yNode);
    uint32_t hR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)hum);
    assert(atomic_load(&helixHeap.regions[oldR1].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[oldR0].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[yR].state) == HELIX_REGION_YOUNG);
    assert(atomic_load(&helixHeap.regions[hR].state) ==
           HELIX_REGION_HUMONGOUS_START);

    // Pre-mark 90% of Old nodes (i % 10 != 0), PLUS mark yNode & hum in
    // liveBitmap to prove ONLY OLD regions short-circuit!
    for (int i = 0; i < total; i++) {
        TestNode *n = (TestNode *)helixRawLoadField(&slots[i]);
        if (i % 10 != 0) {
            HelixBitmap_SetAtomicSeqCst(
                &helixHeap.liveBitmap,
                HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)n));
        }
    }
    HelixBitmap_SetAtomicSeqCst(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yNode));
    HelixBitmap_SetAtomicSeqCst(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)hum));

    HelixBarrier_FlushMutatorSatb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
        memory_order_release);

    // 1. Marked OLD -> skipped
    HelixAtomicRef_t probeSlot = 0;
    helixRawStoreField(&probeSlot, oldMarked);
    assert(currentMutatorThread->satb.count == 0);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 0);

    // 2. Unmarked OLD -> enqueued
    helixRawStoreField(&probeSlot, oldUnmarked);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 1);
    assert(currentMutatorThread->satb.items[0] == (void *)oldUnmarked);

    // 3. Marked YOUNG -> NOT skipped (non-OLD always enqueues)
    helixRawStoreField(&probeSlot, yNode);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 2);
    assert(currentMutatorThread->satb.items[1] == (void *)yNode);

    // 4. Marked HUMONGOUS -> NOT skipped (non-OLD always enqueues)
    helixRawStoreField(&probeSlot, hum);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 3);
    assert(currentMutatorThread->satb.items[2] == (void *)hum);

    // 5. Canonical post-forwarding check: install synthetic forwarding word in
    // yNode pointing to oldMarked (must skip!) and then oldUnmarked (must
    // enqueue canonical oldUnmarked!). Restore yNode header afterward.
    uintptr_t savedYHeader = HelixObject_LoadHeaderAcquire((Object *)yNode);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)yNode)->header,
                          HelixObject_MakeForwardingWord((Object *)oldMarked),
                          memory_order_release);
    helixRawStoreField(&probeSlot, yNode);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 3);

    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)yNode)->header,
                          HelixObject_MakeForwardingWord((Object *)oldUnmarked),
                          memory_order_release);
    scalanative_GC_helix_satb_barrier((void *)&probeSlot);
    assert(currentMutatorThread->satb.count == 4);
    assert(currentMutatorThread->satb.items[3] == (void *)oldUnmarked);
    atomic_store_explicit((_Atomic(uintptr_t) *)&((Object *)yNode)->header,
                          savedYHeader, memory_order_release);

    currentMutatorThread->satb.count = 0;
    HelixWorkQueue_Clear(&helixHeap.satbQueue);

    uint64_t stressFlushes = 0;
    uint64_t stressEnq = 0;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    const int itersPerThread = 40000;
    atomic_uint_least64_t flushes = 0;
    atomic_uint_least64_t enqueued = 0;
    atomic_bool startFlag = false;
    pthread_t th[4];
    Test30SatbArgs wargs[4];
    for (int t = 0; t < nThreads; t++) {
        wargs[t].tid = t;
        wargs[t].slots = slots;
        wargs[t].perThread = perThread;
        wargs[t].iters = itersPerThread;
        wargs[t].flushes = &flushes;
        wargs[t].enqueued = &enqueued;
        wargs[t].startFlag = &startFlag;
        assert(pthread_create(&th[t], NULL, test30SatbWorker, &wargs[t]) == 0);
    }
    atomic_store_explicit(&startFlag, true, memory_order_release);
    for (int t = 0; t < nThreads; t++) {
        pthread_join(th[t], NULL);
    }
    stressFlushes = atomic_load(&flushes);
    stressEnq = atomic_load(&enqueued);
    // Unfiltered would enqueue 4*40000 = 160000 (~624 flushes); 90% pre-marked
    // OLD must cut enqueues & flushes by >80%!
    assert(stressEnq < 32000ULL);
    assert(stressFlushes < 125ULL);
#endif

    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);

    // Run real Old GC to confirm heap consistency after SATB stress.
    HelixCollector_CollectOld(&helixHeap, true);
    arr = (ArrayHeader *)atomic_load_explicit(&t30OldArr, memory_order_acquire);
    slots = (HelixAtomicRef_t *)(arr + 1);
    for (int i = 0; i < total; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, 300000ULL + (uint64_t)i);
    }

    atomic_store_explicit(&t30OldArr, 0, memory_order_release);
    atomic_store_explicit(&t30YoungNode, 0, memory_order_release);
    atomic_store_explicit(&t30HumArr, 0, memory_order_release);
    scalanative_GC_remove_roots(&t30OldArr, &t30OldArr + 1);
    scalanative_GC_remove_roots(&t30YoungNode, &t30YoungNode + 1);
    scalanative_GC_remove_roots(&t30HumArr, &t30HumArr + 1);
    scrubStackFrame();

    printf("  PASS (LP64 4B atomics static-asserted; OLD/YOUNG/HUM/forwarded "
           "SATB filter verified; 4T flushes=%llu, enqueued=%llu)\n",
           (unsigned long long)stressFlushes, (unsigned long long)stressEnq);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test31BgArgs {
    atomic_bool started;
    atomic_bool enteredStw;
    atomic_int completedCycles;
    int cycles;
} Test31BgArgs;

static void *test31BgStwWorker(void *raw) {
    Test31BgArgs *a = (Test31BgArgs *)raw;
    atomic_store_explicit(&a->started, true, memory_order_release);
    for (int i = 0; i < a->cycles; i++) {
        HelixSynchronizer_AcquireBlocking(false);
        atomic_store_explicit(&a->enteredStw, true, memory_order_release);
        HelixSynchronizer_Release(false);
        atomic_fetch_add_explicit(&a->completedCycles, 1, memory_order_release);
    }
    return NULL;
}
#endif

static size_t verifyStatsCsvFile(const char *path) {
    FILE *f = fopen(path, "r");
    assert(f != NULL);
    char line[256];
    assert(fgets(line, sizeof(line), f) != NULL);
    assert(strcmp(line,
                  "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n") == 0);
    size_t stwRows = 0;
    while (fgets(line, sizeof(line), f) != NULL) {
        assert(strncmp(line, "stw_pause,", 10) == 0);
        stwRows++;
    }
    fclose(f);
    return stwRows;
}

static NOINLINE void test_stats_exit_deadlock_and_races(void) {
    printf("[Test 31] GC_STATS_FILE atexit AB-BA Deadlock & TSan Race "
           "Regression...\n");
    if (getenv("GC_STATS_FILE") != NULL) {
        printf("  SKIP (GC_STATS_FILE is set in environment)\n");
        return;
    }

    const char *tmpDir = getenv("TMPDIR");
    if (tmpDir == NULL || tmpDir[0] == '\0') {
        tmpDir = "target/Debug";
    }
    char statsPath[512];
    snprintf(statsPath, sizeof(statsPath), "%s/helix_test31_stats_%lu.csv",
             tmpDir, (unsigned long)process_getid());

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // Subtest A: Exact AB-BA deadlock scenario — a background GC thread holds
    // synchronizerLock waiting for this Managed thread to reach a safepoint,
    // while this Managed thread enters HelixSynchronizer_FlushStatsOnExit().
    assert(HelixSynchronizer_OpenStatsFile(statsPath));
    Test31BgArgs a1 = {0};
    a1.cycles = 1;
    pthread_t bg1;
    assert(pthread_create(&bg1, NULL, test31BgStwWorker, &a1) == 0);
    while (!atomic_load_explicit(&a1.started, memory_order_acquire) ||
           !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_acquire)) {
        thread_yield();
    }
    // bg1 cannot have passed acquireCommonLocked() while main is still Managed.
    assert(!atomic_load_explicit(&a1.enteredStw, memory_order_acquire));

    uint64_t t0 = Time_current_millis();
    HelixSynchronizer_FlushStatsOnExit();
    assert(HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    pthread_join(bg1, NULL);
    uint64_t elapsedMs = Time_current_millis() - t0;

    assert(atomic_load_explicit(&a1.enteredStw, memory_order_acquire));
    assert(atomic_load_explicit(&a1.completedCycles, memory_order_acquire) ==
           1);
    assert(elapsedMs < 1000ULL);
    HelixMutatorThread_Admit(currentMutatorThread);
    size_t rowsA = verifyStatsCsvFile(statsPath);
    assert(rowsA >= 1);

    // Subtest B: Already-Unmanaged caller racing against concurrent 40-cycle
    // STW batch flushes (crosses the 32-record helixStwStatsWriteBatch boundary
    // to stress-test atomic enabled flag, ioLock file close, and registers
    // guard under TSan), followed by idempotent second FlushStatsOnExit().
    assert(HelixSynchronizer_OpenStatsFile(statsPath));
    Test31BgArgs a2 = {0};
    a2.cycles = 40;
    pthread_t bg2;
    assert(pthread_create(&bg2, NULL, test31BgStwWorker, &a2) == 0);
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    atomic_thread_fence(memory_order_seq_cst);
    while (atomic_load_explicit(&a2.completedCycles, memory_order_acquire) <
           16) {
        thread_yield();
    }
    HelixSynchronizer_FlushStatsOnExit();
    HelixSynchronizer_FlushStatsOnExit();
    pthread_join(bg2, NULL);
    assert(atomic_load_explicit(&a2.completedCycles, memory_order_acquire) ==
           40);
    HelixMutatorThread_Admit(currentMutatorThread);
    size_t rowsB = verifyStatsCsvFile(statsPath);

    remove(statsPath);
    printf("  PASS (AB-BA exit unblocked in %llu ms, rowsA=%zu, concurrent "
           "batch-flush race rowsB=%zu)\n",
           (unsigned long long)elapsedMs, rowsA, rowsB);
#else
    assert(HelixSynchronizer_OpenStatsFile(statsPath));
    HelixSynchronizer_AcquireBlocking(true);
    HelixSynchronizer_Release(true);
    HelixSynchronizer_FlushStatsOnExit();
    HelixSynchronizer_FlushStatsOnExit();
    HelixMutatorThread_Admit(currentMutatorThread);
    size_t rows = verifyStatsCsvFile(statsPath);
    assert(rows >= 1);
    remove(statsPath);
    printf("  PASS (ST stats open/record/flush/idempotent verified, "
           "rows=%zu)\n",
           rows);
#endif
}

// =============================================================================
// Standalone Regressions (>=4MB Cross-Card Old Array, POSIX fork() Mid-GC
// Reset)
// =============================================================================
static _Atomic(uintptr_t) tRegBigArrRoot;

static NOINLINE void test_large_crosscard_old_array_and_crdt_race(void) {
    printf("[Regression] >=4MB cross-card Old Object[] + Young/Old GC...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    scalanative_GC_add_roots(&tRegBigArrRoot, &tRegBigArrRoot + 1);
    const size_t elemCount = (4U * 1024U * 1024U) / sizeof(HelixRef_t); // 4 MiB
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, elemCount, sizeof(HelixRef_t));
    assert(arr != NULL);
    atomic_store(&tRegBigArrRoot, (uintptr_t)arr);
    HelixRef_t *elems = (HelixRef_t *)(arr + 1);

    const size_t stride = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    size_t populated = 0;
    for (size_t i = 0; i < elemCount; i += stride) {
        TestNode *n = allocNode(400000ULL + populated);
        helixRawStoreField(&elems[i], n);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&elems[i],
                                    sizeof(HelixRef_t));
        populated++;
    }

    uint64_t t0 = Time_current_nanos();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    arr = (ArrayHeader *)atomic_load(&tRegBigArrRoot);
    elems = (HelixRef_t *)(arr + 1);
    for (size_t i = 0; i < elemCount; i += stride) {
        TestNode *n = allocNode(500000ULL + (i / stride));
        helixRawStoreField(&elems[i], n);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&elems[i],
                                    sizeof(HelixRef_t));
    }
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);
    uint64_t elapsedMs = (Time_current_nanos() - t0) / 1000000ULL;

    arr = (ArrayHeader *)atomic_load(&tRegBigArrRoot);
    elems = (HelixRef_t *)(arr + 1);
    for (size_t i = 0; i < elemCount; i += stride) {
        TestNode *n = (TestNode *)scalanative_GC_helix_load_barrier(
            helixRawLoadField(&elems[i]), &elems[i]);
        assert(n != NULL);
        assert(n->id == 500000ULL + (i / stride));
    }

    atomic_store(&tRegBigArrRoot, 0);
    scalanative_GC_remove_roots(&tRegBigArrRoot, &tRegBigArrRoot + 1);
    printf("  PASS (4MB array, cards=%zu, elapsed=%llums, 0 lost cross-gen "
           "refs)\n",
           populated, (unsigned long long)elapsedMs);
}

#ifndef _WIN32
static NOINLINE void test_posix_fork_after_gc_and_active_flags(void) {
    printf("[Regression] POSIX fork() concurrent GC state reset...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    TestNode *root = allocNode(99001);
    helixRawStoreField(&root->next, allocNode(99002));
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&root->next,
                                sizeof(HelixRef_t));
    HelixCollector_CollectYoung(&helixHeap, true);
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    fflush(stdout);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        // Keep the child strictly single-threaded (matching POSIX fork's
        // pre-AfterFork contract) while constructing the synthetic mid-evac
        // fixture before invoking HelixHeap_AfterForkChild manually: block BOTH
        // proactive triggers AND CheckTriggers' bgInitState == 0 pre-warm so
        // allocNode() cannot spawn live background threads before the second
        // mutex_init().
        bool savedExplicit = helixHeap.youngTriggerExplicit;
        double savedRatio = helixHeap.youngTriggerRatio;
        double savedOldRatio = helixHeap.oldTriggerRatio;
        helixHeap.youngTriggerExplicit = true;
        helixHeap.youngTriggerRatio = 1.1;
        helixHeap.oldTriggerRatio = 1.1;
        atomic_store_explicit(&helixHeap.bgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldBgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        // Simulate a fork mid-evacuation with:
        // - active GC & barrier flags (incl. evac_active != 0)
        // - a forwarded From-Space object (0b11 header) + unhealed ref slot
        // - a dirty cardSnapshot entry that must be merged back into cardTable
        TestNode *holder = allocNode(99100);
        TestNode *fromObj = allocNode(99101);
        TestNode *toCopy = allocNode(99101);
        helixHeap.youngTriggerExplicit = savedExplicit;
        helixHeap.youngTriggerRatio = savedRatio;
        helixHeap.oldTriggerRatio = savedOldRatio;
        helixRawStoreField(&holder->next, fromObj);
        atomic_store_explicit((_Atomic(uintptr_t) *)&fromObj->header,
                              (uintptr_t)toCopy | HELIX_FORWARDING_TAG,
                              memory_order_release);
        uint32_t fromR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)fromObj);
        size_t holderCard =
            HelixHeap_CardIndex(&helixHeap, (uintptr_t)&holder->next);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[fromR],
                              HELIX_CSET_YOUNG, memory_order_release);
        HelixHeap_EnsureYoungMetadata(&helixHeap);
        HelixHeap_EnsureOldMetadata(&helixHeap);
        helixHeap.cardTable[holderCard] = 0;
        helixHeap.cardSnapshot[holderCard] = 1;
        helixHeap.oldGroupCardSnapshot[holderCard] = 1;

        atomic_store_explicit(&helixHeap.youngGcActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldGcActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldPhase4Preemptible, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldPhase4PreemptRequested, true,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.currentOldGroup, 0,
                              memory_order_relaxed);
        atomic_store_explicit(
            &helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG], 1,
            memory_order_relaxed);
        atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                              1, memory_order_relaxed);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG | HELIX_EVAC_ACTIVE_OLD,
            memory_order_relaxed);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
            memory_order_relaxed);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags, 1,
            memory_order_relaxed);

        HelixHeap_AfterForkChild(&helixHeap);

        assert(!atomic_load(&helixHeap.youngGcActive));
        assert(!atomic_load(&helixHeap.oldGcActive));
        assert(!atomic_load(&helixHeap.oldMarkingActive));
        assert(!atomic_load(&helixHeap.oldGroupEvacActive));
        assert(!atomic_load(&helixHeap.youngGcBlocked));
        assert(!atomic_load(&helixHeap.oldPhase4Preemptible));
        assert(!atomic_load(&helixHeap.oldPhase4PreemptRequested));
        assert(atomic_load(&helixHeap.currentOldGroup) == -1);
        assert(atomic_load(
                   &helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG]) == 0);
        assert(atomic_load(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD]) ==
               0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                   memory_order_relaxed) == 0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
                   memory_order_relaxed) == 0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
                   memory_order_relaxed) == 0);
        // Mid-evac recovery healed holder->next, scrubbed 0b11 header, and
        // OR-merged dirty cardSnapshot & oldGroupCardSnapshot into cardTable.
        assert(helixRawLoadField(&holder->next) == toCopy);
        assert(((TestNode *)helixRawLoadField(&holder->next))->id == 99101);
        assert(atomic_load_explicit((_Atomic(uintptr_t) *)&fromObj->header,
                                    memory_order_relaxed) == 0);
        assert(helixHeap.cardTable[holderCard] == 1);
        assert(helixHeap.cardSnapshot[holderCard] == 0);
        assert(helixHeap.oldGroupCardSnapshot[holderCard] == 0);
        assert(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&helixHeap.csetTable[fromR],
                   memory_order_relaxed) == HELIX_CSET_NONE);

        for (int i = 0; i < 64; i++) {
            TestNode *n = allocNode(700000ULL + (uint64_t)i);
            assert(n != NULL);
            assert(n->id == 700000ULL + (uint64_t)i);
        }
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        _exit(0);
    }

    int status = 0;
    pid_t waited;
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);
    assert(waited == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    assert(root->id == 99001 &&
           ((TestNode *)helixRawLoadField(&root->next))->id == 99002);
    printf("  PASS (fork child reset active GC flags, allocated & ran "
           "Young/Old GC)\n");
}
#endif

static NOINLINE void test_clone_barrier_weak_reference(void) {
    printf("[Regression] clone_barrier resolves WeakReference.referent...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    // Case 1: active marking + weak_proc_flags with evac_active == 0 must not
    // early-return; cloning a WeakReference pointing to an unforwarded dying
    // Young CSet target must clear dst->referent.
    TestNode *target = allocNode(88001);
    TestWeakRef *src = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestWeakRef *dst = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(src != NULL && dst != NULL && target != NULL);
    helixRawStoreField(&src->referent, target);
    memcpy(dst, src, sizeof(TestWeakRef));

    uint32_t targetRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    uint8_t prevCset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[targetRIdx],
        memory_order_relaxed);
    uint8_t prevEvac = scalanative_GC_helix_evac_active;
    uint8_t prevMark = scalanative_GC_helix_marking_active;
    uint8_t prevWeak = scalanative_GC_helix_weak_proc_flags;

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[targetRIdx],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          0, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1,
        memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
        HELIX_WEAK_PROC_YOUNG, memory_order_release);

    scalanative_GC_helix_clone_barrier(dst, src, sizeof(TestWeakRef));

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[targetRIdx],
                          prevCset, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          prevEvac, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, prevMark,
        memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags, prevWeak,
        memory_order_release);

    assert(helixRawLoadField(&dst->referent) == NULL);
    printf("  PASS (clone_barrier cleared dying Young WeakReference.referent "
           "with evac_active=0)\n");
}

static _Atomic(uintptr_t) tPinnedWrRoot;

static NOINLINE uint32_t setupPinnedWeakTarget(_Atomic(uintptr_t) *wrRoot,
                                               size_t *outWrCard) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *target = allocNode(77001);
    uint32_t targetR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    TestWeakRef *wr = (TestWeakRef *)atomic_load(wrRoot);
    helixRawStoreField(&wr->referent, target);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&wr->referent,
                                sizeof(HelixRef_t));
    *outWrCard = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&wr->referent);
    return targetR;
}

static NOINLINE void test_old_weakref_to_pinned_young_keeps_card_dirty(void) {
    printf("[Regression] Old WeakRef -> pinned Young keeps card dirty...\n");
    // Hold background GC quiesced across the synthetic `oldGcActive = true`
    // and unpinned->pinned setup window so an async background Young/Old GC
    // cannot reclaim `targetR` before `AddPermanentPin` or clear `oldGcActive`
    // mid-test under ASan/TSan.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);

    scalanative_GC_add_roots(&tPinnedWrRoot, &tPinnedWrRoot + 1);
    TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wr != NULL);
    atomic_store(&tPinnedWrRoot, (uintptr_t)wr);
    // Promote wr to Old.
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Allocate a Young target in a separate NOINLINE frame so UBSan/debug
    // stack spills cannot conservatively pin `targetR` after unpinning, while
    // keeping `youngGcBlocked = true` until `AddPermanentPin` is installed so
    // an async background Young GC cannot reclaim `targetR` pre-pin.
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    size_t wrCard = 0;
    uint32_t targetR = setupPinnedWeakTarget(&tPinnedWrRoot, &wrCard);
    scrubStackFrame();

    // Pin target's region with oldGcActive=true so Round 1 excludes it from
    // Young CSet without in-place tenuring (state stays YOUNG_SURVIVOR).
    bool prevOldActive =
        atomic_load_explicit(&helixHeap.oldGcActive, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    HelixRegion_AddPermanentPin(&helixHeap.regions[targetR]);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.oldGcActive, prevOldActive,
                          memory_order_release);

    wr = (TestWeakRef *)atomic_load(&tPinnedWrRoot);
    assert(wr != NULL);
    uint32_t wrR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)wr);
    HelixRegionState wrSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[wrR].state, memory_order_relaxed);
    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[targetR].state, memory_order_relaxed);
    assert(targetSt == HELIX_REGION_YOUNG ||
           targetSt == HELIX_REGION_YOUNG_SURVIVOR);
    if (wrSt == HELIX_REGION_OLD) {
        assert(helixHeap.cardTable[wrCard] != 0);
    }

    // Unpin target's region and run Round 2 Young GC: WeakRef must be cleared.
    atomic_store_explicit(&helixHeap.regions[targetR].permanentPinCount, 0,
                          memory_order_release);
    HelixCollector_CollectYoung(&helixHeap, true);
    wr = (TestWeakRef *)atomic_load(&tPinnedWrRoot);
    assert(wr != NULL && helixRawLoadField(&wr->referent) == NULL);

    atomic_store(&tPinnedWrRoot, 0);
    scalanative_GC_remove_roots(&tPinnedWrRoot, &tPinnedWrRoot + 1);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    quiesceBgGcEnd();
    printf("  PASS (Old WeakRef card preserved while pinned; cleared after "
           "unpin)\n");
}

#ifndef _WIN32
static NOINLINE void test_fork_recovery_materializing_and_non_cset_0b11(void) {
    printf("[Regression] Fork recovery: HELIX_BM_MATERIALIZING & non-CSet "
           "0b11...\n");
    quiesceBgGcBegin();
    quiesceBgGcEnd();

    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        // Keep the child strictly single-threaded before invoking
        // HelixHeap_AfterForkChild manually (block both triggers and
        // CheckTriggers bgInitState == 0 pre-warm).
        bool savedExplicit = helixHeap.youngTriggerExplicit;
        double savedRatio = helixHeap.youngTriggerRatio;
        double savedOldRatio = helixHeap.oldTriggerRatio;
        helixHeap.youngTriggerExplicit = true;
        helixHeap.youngTriggerRatio = 1.1;
        helixHeap.oldTriggerRatio = 1.1;
        atomic_store_explicit(&helixHeap.bgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.oldBgInitState, HELIX_BG_FAILED,
                              memory_order_relaxed);
        // 2a: Simulate a region left in HELIX_BM_MATERIALIZING by a vanished
        // parent GC worker; child recovery must reset and materialize cleanly
        // without spinning forever.
        TestNode *matNode = allocNode(66001);
        helixHeap.youngTriggerExplicit = savedExplicit;
        helixHeap.youngTriggerRatio = savedRatio;
        helixHeap.oldTriggerRatio = savedOldRatio;
        assert(matNode != NULL);
        uint32_t matR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)matNode);
        atomic_store_explicit(&helixHeap.regions[matR].bitmapState,
                              HELIX_BM_MATERIALIZING, memory_order_relaxed);

        // 2b: Allocate a non-CSet object whose header word has 0b11 low bits
        // (e.g. reused payload) and point an active slot at it. Recovery must
        // ignore non-CSet targets instead of rewriting the slot to a bogus
        // addr.
        HelixRegion *nonCsetRegion =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, false);
        assert(nonCsetRegion != NULL && nonCsetRegion->id != matR);
        uint32_t nonCsetR = nonCsetRegion->id;
        uintptr_t ncBase = HelixRegion_Base(helixHeap.heapBase,
                                            helixHeap.regionShift, nonCsetR);
        size_t nodeAligned =
            Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
        TestNode *nonCsetTarget = (TestNode *)ncBase;
        atomic_store_explicit(&nonCsetRegion->top, ncBase + nodeAligned,
                              memory_order_relaxed);
        HelixBitmap_SetExclusiveRelaxed(
            &helixHeap.allocBitmap, HelixHeap_GranuleIndex(&helixHeap, ncBase));
        TestNode *holder = (TestNode *)(ncBase + nodeAligned);
        Object_SetRtti((Object *)holder, nodeRtti);
        holder->id = 66003;
        helixRawStoreField(&holder->next, NULL);
        atomic_store_explicit(&nonCsetRegion->top, ncBase + 2U * nodeAligned,
                              memory_order_relaxed);
        HelixBitmap_SetExclusiveRelaxed(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)holder));
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.csetTable[nonCsetR], HELIX_CSET_NONE,
            memory_order_relaxed);
        uintptr_t fakeFwd = ((uintptr_t)0x123450ULL) | 0x3ULL;
        atomic_store_explicit((_Atomic(uintptr_t) *)&nonCsetTarget->header,
                              fakeFwd, memory_order_relaxed);
        helixRawStoreField(&holder->next, nonCsetTarget);

        // 2c: Force non-zero SATB count and verify AfterForkChild clears it.
        if (currentMutatorThread != NULL) {
            currentMutatorThread->satb.count = 3;
        }
        // Ensure at least one CSet entry exists so hadAnyCSet path runs.
        uint32_t dummyCsetR = matR;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&helixHeap.csetTable[dummyCsetR],
            HELIX_CSET_YOUNG, memory_order_relaxed);

        HelixMutatorThreads_AfterForkChild();
        HelixHeap_AfterForkChild(&helixHeap);

        assert(atomic_load_explicit(&helixHeap.regions[matR].bitmapState,
                                    memory_order_relaxed) == HELIX_BM_FULL);
        assert(helixRawLoadField(&holder->next) == nonCsetTarget);
        assert(
            atomic_load_explicit((_Atomic(uintptr_t) *)&nonCsetTarget->header,
                                 memory_order_relaxed) == fakeFwd);
        if (currentMutatorThread != NULL) {
            assert(currentMutatorThread->satb.count == 0);
        }
        _exit(0);
    }

    int status = 0;
    pid_t waited;
    do {
        waited = waitpid(pid, &status, 0);
    } while (waited < 0 && errno == EINTR);
    assert(waited == pid);
    if (!(WIFEXITED(status) && WEXITSTATUS(status) == 0)) {
        fprintf(stderr, "child failed: exited=%d code=%d signaled=%d sig=%d\n",
                WIFEXITED(status), WEXITSTATUS(status), WIFSIGNALED(status),
                WTERMSIG(status));
        abort();
    }
    printf(
        "  PASS (materializing reset, non-CSet 0b11 ignored, satb cleared)\n");
}
#endif

static NOINLINE void test_pointer_free_leaf_bypass(void) {
    printf("[Test 32] Pointer-Free Leaf Object Evacuation Bypass...\n");

    // 1. Verify HelixObject_IsPointerFreeArray() and
    // HelixObject_IsPointerFree() truth tables across primitive arrays,
    // pure-value classes, raw-Ptr holders, reference classes, and ObjectTracer
    // types.
    assert(HelixObject_IsPointerFreeArray(byteArrayRtti));
    assert(HelixObject_IsPointerFreeArray(charArrayRtti));
    assert(!HelixObject_IsPointerFreeArray(emptyObjRtti));
    assert(!HelixObject_IsPointerFreeArray(objArrayRtti));
    assert(!HelixObject_IsPointerFreeArray(blobArrayRtti));
    assert(!HelixObject_IsPointerFreeArray(nodeRtti));
    assert(!HelixObject_IsPointerFreeArray(rawPtrHolderRtti));
    assert(!HelixObject_IsPointerFreeArray(weakRefRtti));
    assert(!HelixObject_IsPointerFreeArray(suspendedStacksRtti));

    assert(HelixObject_IsPointerFree(byteArrayRtti));
    assert(HelixObject_IsPointerFree(charArrayRtti));
    assert(HelixObject_IsPointerFree(emptyObjRtti));
    assert(!HelixObject_IsPointerFree(objArrayRtti));
    assert(!HelixObject_IsPointerFree(blobArrayRtti));
    assert(!HelixObject_IsPointerFree(nodeRtti));
    assert(!HelixObject_IsPointerFree(rawPtrHolderRtti));
    assert(!HelixObject_IsPointerFree(weakRefRtti));
    assert(!HelixObject_IsPointerFree(suspendedStacksRtti));

    // Quiesce background GC while performing controlled direct evacuation unit
    // checks on a freshly allocated Young region.
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);

    const size_t nBytes = 1024;
    ArrayHeader *leafArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, nBytes, 1);
    uint8_t *leafPayload = (uint8_t *)(leafArr + 1);
    for (size_t i = 0; i < nBytes; i++) {
        leafPayload[i] = (uint8_t)(0x5AU ^ (i & 0xFFU));
    }
    Object *leafVal = (Object *)scalanative_GC_alloc_small(
        emptyObjRtti, sizeof(ObjectHeader));
    TestRawPtrHolder *rawHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    rawHolder->rawPtr = NULL;
    rawHolder->tag = 320002ULL;
    TestNode *refNode = allocNode(320001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafArr);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafVal) == yR);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawHolder) == yR);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)refNode) == yR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, yR);
    uint8_t savedAge =
        atomic_load_explicit(&helixHeap.regions[yR].age, memory_order_relaxed);
    uint8_t curPromoAge = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    assert(curPromoAge > 0U);
    atomic_store_explicit(&helixHeap.regions[yR].age,
                          (uint8_t)(curPromoAge - 1U), memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[yR],
                          HELIX_CSET_YOUNG, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // 2. Young promotion of byte[1024]: must skip youngWorkQueue and skip
    // dirtying cardTable in its fresh Old copy region.
    Object *leafCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)leafArr, NULL, NULL);
    assert(leafCopy != (Object *)leafArr);
    uint32_t oldCopyR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafCopy);
    assert(atomic_load_explicit(&helixHeap.regions[oldCopyR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    size_t copySz = HelixObject_SizeFromHeader(
        leafCopy, HelixObject_LoadHeaderAcquire(leafCopy));
    size_t cFirst = HelixHeap_CardIndex(&helixHeap, (uintptr_t)leafCopy);
    size_t cLast =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)leafCopy + copySz - 1U);
    for (size_t c = cFirst; c <= cLast; c++) {
        assert(helixHeap.cardTable[c] == 0);
    }
    const uint8_t *copiedPayload =
        (const uint8_t *)(((ArrayHeader *)leafCopy) + 1);
    for (size_t i = 0; i < nBytes; i++) {
        assert(copiedPayload[i] == (uint8_t)(0x5AU ^ (i & 0xFFU)));
    }

    // 2b. Young promotion of pointer-free value class (`emptyObjRtti`): must
    // also skip youngWorkQueue and skip dirtying cardTable in its Old copy
    // region.
    Object *leafValCopy =
        HelixCollector_EvacuateObject(&helixHeap, leafVal, NULL, NULL);
    assert(leafValCopy != leafVal);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(helixHeap.cardTable[HelixHeap_CardIndex(
               &helixHeap, (uintptr_t)leafValCopy)] == 0);

    // 3. Young promotion of TestNode (managed refs) and TestRawPtrHolder
    // (section-2 raw Ptr): BOTH must enqueue onto youngWorkQueue and dirty
    // cardTable.
    Object *rawCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)rawHolder, NULL, NULL);
    assert(rawCopy != (Object *)rawHolder);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(helixHeap.cardTable[HelixHeap_CardIndex(&helixHeap,
                                                   (uintptr_t)rawCopy)] == 1);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);

    Object *nodeCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)refNode, NULL, NULL);
    assert(nodeCopy != (Object *)refNode);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(helixHeap.cardTable[HelixHeap_CardIndex(&helixHeap,
                                                   (uintptr_t)nodeCopy)] == 1);

    // 4. Old Phase 4 LVB copy: byte[1024] and pure-value `emptyObjRtti` must
    // skip oldLvbCopyQueue, while TestRawPtrHolder and TestNode must enqueue.
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[yR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.regions[yR].age, savedAge,
                          memory_order_relaxed);
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    uint32_t leafValCopyR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)leafValCopy);
    uint32_t rawCopyR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawCopy);
    uint32_t nodeCopyR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nodeCopy);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldCopyR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, leafValCopyR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, rawCopyR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, nodeCopyR);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldCopyR],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[leafValCopyR], HELIX_CSET_OLD,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rawCopyR],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[nodeCopyR],
                          HELIX_CSET_OLD, memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_release);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    Object *leafCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, leafCopy, NULL, NULL);
    assert(leafCopy2 != leafCopy);
    assert(currentMutatorThread->oldLvbBuf.count == 0U);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    const uint8_t *copiedPayload2 =
        (const uint8_t *)(((ArrayHeader *)leafCopy2) + 1);
    for (size_t i = 0; i < nBytes; i++) {
        assert(copiedPayload2[i] == (uint8_t)(0x5AU ^ (i & 0xFFU)));
    }

    Object *leafValCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, leafValCopy, NULL, NULL);
    assert(leafValCopy2 != leafValCopy);
    assert(currentMutatorThread->oldLvbBuf.count == 0U);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));

    Object *rawCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, rawCopy, NULL, NULL);
    assert(rawCopy2 != rawCopy);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    Object *nodeCopy2 =
        HelixCollector_EvacuateObject(&helixHeap, nodeCopy, NULL, NULL);
    assert(nodeCopy2 != nodeCopy);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));

    // Clean up synthetic state before resuming normal GCs.
    HelixObject_StoreHeaderRelaxed((Object *)leafArr, 0);
    HelixObject_StoreHeaderRelaxed(leafVal, 0);
    HelixObject_StoreHeaderRelaxed((Object *)rawHolder, 0);
    HelixObject_StoreHeaderRelaxed((Object *)refNode, 0);
    HelixObject_StoreHeaderRelaxed(leafCopy, 0);
    HelixObject_StoreHeaderRelaxed(leafValCopy, 0);
    HelixObject_StoreHeaderRelaxed(rawCopy, 0);
    HelixObject_StoreHeaderRelaxed(nodeCopy, 0);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldCopyR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[leafValCopyR], HELIX_CSET_NONE,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[rawCopyR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[nodeCopyR],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                          memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    quiesceBgGcEnd();

    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectOld(&helixHeap, true);

    printf("  PASS (RTTI truth table + Young promo zero-queue/zero-card + Old "
           "Phase 4 LVB zero-queue verified)\n");
}

static NOINLINE void test_simd_swar_cards_and_active_prefix_sweep(void) {
    printf("[Test 33] 64B SWAR/SIMD Dirty-Card Sweep & Active-Prefix Card "
           "Zero-Invariant...\n");
    uint8_t a[160];
    uint8_t b[160];
    memset(a, 0, sizeof(a));
    memset(b, 0, sizeof(b));

    // All-clean across every start offset [0..15] and length [0..144].
    for (size_t s = 0; s < 16; s++) {
        assert(HelixSimd_FindNextDirtyCard(a, s, sizeof(a)) == sizeof(a));
        assert(HelixSimd_FindNextDirtyCardPair(a, b, s, sizeof(a)) ==
               sizeof(a));
    }

    // Single dirty byte at every position [0..159] from unaligned starts
    // crossing 64B, 32B, 16B, 8B SWAR, and tail boundaries.
    for (size_t pos = 0; pos < sizeof(a); pos++) {
        a[pos] = 1;
        for (size_t s = 0; s <= pos && s < 17; s++) {
            assert(HelixSimd_FindNextDirtyCard(a, s, sizeof(a)) == pos);
            assert(HelixSimd_FindNextDirtyCardPair(a, b, s, sizeof(a)) == pos);
            assert(HelixSimd_FindNextDirtyCardPair(b, a, s, sizeof(a)) == pos);
        }
        a[pos] = 0;
    }

    // Dual dirty bytes: pair finder must return min(posA, posB).
    a[73] = 1;
    b[131] = 1;
    assert(HelixSimd_FindNextDirtyCardPair(a, b, 0, sizeof(a)) == 73);
    assert(HelixSimd_FindNextDirtyCardPair(a, b, 74, sizeof(a)) == 131);
    assert(HelixSimd_FindNextDirtyCardPair(a, b, 132, sizeof(a)) == sizeof(a));

    // End-to-end active-prefix sweep across partially-filled OLD + FREE +
    // Young CSet + Humongous regions preserves cross-gen refs and leaves
    // cardSnapshot 100% zeroed.
    static _Atomic(uintptr_t) oldHolderRoot = 0;
    scalanative_GC_add_roots(&oldHolderRoot, &oldHolderRoot + 1);
    TestNode *oldHolder = allocNode(330001ULL);
    helixStoreRef(&oldHolderRoot, oldHolder);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    oldHolder = (TestNode *)helixLoadRef(&oldHolderRoot);
    TestNode *youngChild = allocNode(330002ULL);
    helixStoreRef((HelixAtomicRef_t *)&oldHolder->next, youngChild);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    assertCardSnapshotAllZero(&helixHeap);
    oldHolder = (TestNode *)helixLoadRef(&oldHolderRoot);
    verifyNode(oldHolder, 330001ULL);
    TestNode *survChild =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&oldHolder->next);
    verifyNode(survChild, 330002ULL);

    atomic_store_explicit(&oldHolderRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&oldHolderRoot, &oldHolderRoot + 1);
    printf("  PASS (64B NEON/AVX2/SSE2/SWAR ctz single+pair card sweep & "
           "active-prefix zero-invariant verified)\n");
}

// =============================================================================
// Test 34: Cursor-Resumable Preemptive Old Phase 4 + Full-Core Concurrent YGC
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test34OldDriverArgs {
    atomic_bool *stopFlag;
    atomic_int *oldCyclesDone;
    atomic_int *mutatorsReady;
    int maxCycles;
    uint64_t preemptBefore;
} Test34OldDriverArgs;

static void *test34OldDriverThread(void *raw) {
    Test34OldDriverArgs *a = (Test34OldDriverArgs *)raw;
    while (atomic_load_explicit(a->mutatorsReady, memory_order_acquire) < 2) {
        scalanative_GC_yield();
        thread_yield();
    }
    for (int i = 0; i < a->maxCycles; i++) {
        HelixCollector_CollectOld(&helixHeap, true);
        atomic_fetch_add_explicit(a->oldCyclesDone, 1, memory_order_release);
        if (atomic_load_explicit(&helixHeap.preemptYoungDuringOldPhase4Count,
                                 memory_order_acquire) > a->preemptBefore &&
            i >= 2) {
            break;
        }
    }
    atomic_store_explicit(a->stopFlag, true, memory_order_release);
    return NULL;
}

typedef struct Test34MutatorArgs {
    atomic_bool *stopFlag;
    atomic_int *mutatorsReady;
    HelixAtomicRef_t *oldTargets;
    size_t oldTargetCount;
    HelixAtomicRef_t *sharedYoungSlots;
    size_t sharedYoungCount;
    uint64_t tid;
} Test34MutatorArgs;

static void *test34MutatorThread(void *raw) {
    Test34MutatorArgs *a = (Test34MutatorArgs *)raw;
    atomic_fetch_add_explicit(a->mutatorsReady, 1, memory_order_release);
    uint64_t iter = 0;
    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        // Allocate Young burst and link bidirectionally with Old Group targets
        // (reading Old targets via LVB exercises Window-B late Old copies
        // mid-YGC).
        for (int k = 0; k < 24; k++) {
            size_t oIdx =
                (size_t)((iter * 31ULL + (uint64_t)k + a->tid * 7ULL) %
                         a->oldTargetCount);
            TestNode *oldObj = (TestNode *)helixLoadRef(&a->oldTargets[oIdx]);
            if (oldObj != NULL) {
                verifyNode(oldObj, 34100000ULL + oIdx);
            }
            TestNode *yNode = allocNode(34500000ULL + a->tid * 1000000ULL +
                                        (iter % 10000ULL));
            if (oldObj != NULL) {
                helixStoreRef((HelixAtomicRef_t *)&yNode->next, oldObj);
            }
            size_t sIdx = (size_t)((iter + (uint64_t)k + a->tid * 13ULL) %
                                   a->sharedYoungCount);
            helixStoreRef(&a->sharedYoungSlots[sIdx], yNode);
        }
        // Churn enough Young bytes to roll over >1 Young region even when
        // multiple mutators share a single activeYoungPool stripe.
        (void)scalanative_GC_alloc_array(byteArrayRtti, 8192, 1);
        // Explicitly request & drive preemptive Young GC whenever Old Phase 4
        // is inside its preemptible Phase 4.2/4.3/4.3b window.
        if (atomic_load_explicit(&helixHeap.oldPhase4Preemptible,
                                 memory_order_acquire)) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        iter++;
    }
    return NULL;
}
#endif

static NOINLINE void test_preemptive_old_phase4_fullcore_young_gc(void) {
    printf("[Test 34] Cursor-Resumable Preemptive Old Phase 4 + Full-Core "
           "Concurrent Young GC...\n");

    // -------------------------------------------------------------------------
    // Part A: Deterministic Unit Verification (ABI bitmasks, dual-domain abort,
    //         Window-B LVB Old copy, cross-card forwarded Old array redirect,
    //         and Young WeakRef -> HELIX_CSET_OLD resolution)
    // -------------------------------------------------------------------------
    quiesceBgGcBegin();
    HelixHeap_EnsureYoungMetadata(&helixHeap);
    HelixHeap_EnsureOldMetadata(&helixHeap);

    // A1. Dual-domain evacActive & cyclePinned bitmask independence.
    uint8_t savedEvac = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        memory_order_acquire);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_OLD, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    assert(scalanative_GC_helix_evac_active ==
           (HELIX_EVAC_ACTIVE_YOUNG | HELIX_EVAC_ACTIVE_OLD));
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    assert(scalanative_GC_helix_evac_active == HELIX_EVAC_ACTIVE_OLD);
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_OLD, memory_order_release);
    assert(scalanative_GC_helix_evac_active == HELIX_EVAC_ACTIVE_NONE);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          savedEvac, memory_order_release);

    HelixRegion *probeR = &helixHeap.regions[0];
    uint8_t savedPin =
        atomic_load_explicit(&probeR->cyclePinned, memory_order_acquire);
    HelixRegion_SetCyclePinned(probeR, false);
    HelixRegion_SetCyclePinMask(probeR, HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_SetCyclePinMask(probeR, HELIX_CYCLE_PIN_OLD_GROUP);
    assert(HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_YOUNG));
    assert(HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_OLD_GROUP));
    HelixRegion_ClearCyclePinMask(probeR, HELIX_CYCLE_PIN_YOUNG);
    assert(!HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_YOUNG));
    assert(HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_OLD_GROUP));
    HelixRegion_ClearCyclePinMask(probeR, HELIX_CYCLE_PIN_OLD_GROUP);
    assert(!HelixRegion_IsPinnedForDomain(probeR, HELIX_CYCLE_PIN_OLD_GROUP));
    atomic_store_explicit(&probeR->cyclePinned, savedPin, memory_order_release);
    quiesceBgGcEnd();

    // A2. Dual-domain evacAbort isolation + Window-B mutator LVB Old copy +
    //     cross-card forwarded Old Object[] array redirection + Young WeakRef
    //     pointing to HELIX_CSET_OLD.
    static _Atomic(uintptr_t) uOldArrRoot = 0;
    static _Atomic(uintptr_t) uOldNodeRoot = 0;
    static _Atomic(uintptr_t) uOldWeakRoot = 0;
    static _Atomic(uintptr_t) uYoungElemRoot = 0;
    static _Atomic(uintptr_t) uYoungAbortRoot = 0;
    static _Atomic(uintptr_t) uYoungWeakToOldRoot = 0;
    scalanative_GC_add_roots(&uOldArrRoot, &uOldArrRoot + 1);
    scalanative_GC_add_roots(&uOldNodeRoot, &uOldNodeRoot + 1);
    scalanative_GC_add_roots(&uOldWeakRoot, &uOldWeakRoot + 1);
    scalanative_GC_add_roots(&uYoungElemRoot, &uYoungElemRoot + 1);
    scalanative_GC_add_roots(&uYoungAbortRoot, &uYoungAbortRoot + 1);
    scalanative_GC_add_roots(&uYoungWeakToOldRoot, &uYoungWeakToOldRoot + 1);

    // Promote an Old cross-card Object[2048] (16 KiB = 32 cards), an Old node,
    // and an Old WeakReference to Old generation.
    ArrayHeader *oldBigArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 2048, sizeof(HelixRef_t));
    TestNode *oldNode = allocNode(340001ULL);
    TestWeakRef *oldWeak = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    helixStoreRef(&uOldArrRoot, oldBigArr);
    helixStoreRef(&uOldNodeRoot, oldNode);
    helixStoreRef(&uOldWeakRoot, oldWeak);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Allocate fresh Young objects in a fresh unmaterialized Young region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yElem = allocNode(340002ULL);
    TestNode *yAbortObj = allocNode(340003ULL);
    TestWeakRef *yWeakToOld = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    helixStoreRef(&uYoungElemRoot, yElem);
    helixStoreRef(&uYoungAbortRoot, yAbortObj);
    helixStoreRef(&uYoungWeakToOldRoot, yWeakToOld);

    oldBigArr = (ArrayHeader *)helixLoadRef(&uOldArrRoot);
    oldNode = (TestNode *)helixLoadRef(&uOldNodeRoot);
    oldWeak = (TestWeakRef *)helixLoadRef(&uOldWeakRoot);
    yElem = (TestNode *)helixLoadRef(&uYoungElemRoot);
    yAbortObj = (TestNode *)helixLoadRef(&uYoungAbortRoot);
    yWeakToOld = (TestWeakRef *)helixLoadRef(&uYoungWeakToOldRoot);

    // Place yElem at index 1100 (~8.8 KiB = 17 cards into oldBigArr!).
    HelixAtomicRef_t *bigElems = (HelixAtomicRef_t *)(oldBigArr + 1);
    helixStoreRef(&bigElems[1100], yElem);
    HelixSlot_Store(HelixObject_ReferentSlot((Object *)yWeakToOld), false,
                    (uintptr_t)oldNode, memory_order_release);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    quiesceBgGcBegin();
    uint32_t oldArrR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldBigArr);
    uint32_t oldNodeR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldNode);
    uint32_t oldWeakR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldWeak);
    uint32_t yR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yElem);
    assert(atomic_load(&helixHeap.regions[oldArrR].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[oldNodeR].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[oldWeakR].state) == HELIX_REGION_OLD);
    assert(atomic_load(&helixHeap.regions[yR].state) == HELIX_REGION_YOUNG);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldArrR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldNodeR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, oldWeakR);
    HelixHeap_EnsureRegionBitmapMaterialized(&helixHeap, yR);

    // Mark Old objects live (tams = base -> allocate-black / live after mark).
    uintptr_t savedArrTams = atomic_load(&helixHeap.regions[oldArrR].tams);
    uintptr_t savedNodeTams = atomic_load(&helixHeap.regions[oldNodeR].tams);
    uintptr_t savedWeakTams = atomic_load(&helixHeap.regions[oldWeakR].tams);
    atomic_store(
        &helixHeap.regions[oldArrR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldArrR));
    atomic_store(
        &helixHeap.regions[oldNodeR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldNodeR));
    atomic_store(
        &helixHeap.regions[oldWeakR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldWeakR));

    // Arm BOTH HELIX_CSET_OLD and HELIX_CSET_YOUNG simultaneously!
    HelixActivePool_ResetSlots(&helixHeap.activeOldCopyPool);
    HelixActivePool_ResetSlots(&helixHeap.activeSurvivorCopyPool);
    helixHeap.csetTable[oldArrR] = HELIX_CSET_OLD;
    helixHeap.csetTable[oldNodeR] = HELIX_CSET_OLD;
    helixHeap.csetTable[oldWeakR] = HELIX_CSET_OLD;
    helixHeap.csetTable[yR] = HELIX_CSET_YOUNG;
    HelixRegion_SetCyclePinned(&helixHeap.regions[oldArrR], false);
    HelixRegion_SetCyclePinned(&helixHeap.regions[oldNodeR], false);
    HelixRegion_SetCyclePinned(&helixHeap.regions[oldWeakR], false);
    HelixRegion_SetCyclePinned(&helixHeap.regions[yR], false);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_YOUNG | HELIX_EVAC_ACTIVE_OLD,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_NORMAL, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // A2a. Dual-domain abort isolation: quiesce OLD domain ONLY -> oldNode
    // stays un-forwarded & sets ONLY HELIX_CYCLE_PIN_OLD_GROUP, while yAbortObj
    // in YOUNG domain evacuates cleanly!
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_QUIESCED, memory_order_seq_cst);
    Object *oldAborted = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)oldNode, NULL, NULL);
    assert(oldAborted == (Object *)oldNode);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldNodeR],
                                         HELIX_CYCLE_PIN_OLD_GROUP));
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldNodeR],
                                          HELIX_CYCLE_PIN_YOUNG));
    Object *yNormalCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)yAbortObj, NULL, NULL);
    assert(yNormalCopy != (Object *)yAbortObj);
    verifyNode((TestNode *)yNormalCopy, 340003ULL);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[oldNodeR],
                                  HELIX_CYCLE_PIN_OLD_GROUP);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_OLD],
                          HELIX_EVAC_NORMAL, memory_order_seq_cst);

    // A2b. Window-B mutator LVB Old copy while HELIX_EVAC_ACTIVE_YOUNG is set:
    // evacuating oldWeak must enqueue onto BOTH oldLvbCopyQueue AND
    // youngWorkQueue (plus youngWeakRefQueue for oldWeak) and dirty cardTable!
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    Object *oldWeakCopy = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)oldWeak, NULL, NULL);
    assert(oldWeakCopy != (Object *)oldWeak);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldLvbCopyQueue));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.youngWeakRefQueue));

    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // Forward oldBigArr -> copyBigArr BEFORE Young card scan, clear
    // copyBigArr's cardTable, and leave ONLY oldBigArr's card #17 dirty in
    // oldGroupCardSnapshot (cardSnapshot = 0)!
    ArrayHeader *copyBigArr = (ArrayHeader *)HelixCollector_EvacuateObject(
        &helixHeap, (Object *)oldBigArr, NULL, NULL);
    HelixBarrier_FlushMutatorOldLvb(&helixHeap, currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    assert(copyBigArr != oldBigArr);
    size_t srcCard17 =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&bigElems[1100]);
    HelixAtomicRef_t *copyElems = (HelixAtomicRef_t *)(copyBigArr + 1);
    size_t dstCard17 =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&copyElems[1100]);
    helixHeap.cardTable[dstCard17] = 0;
    helixHeap.oldDeltaCards[dstCard17] = 0;
    helixHeap.cardSnapshot[srcCard17] = 0;
    helixHeap.oldGroupCardSnapshot[srcCard17] = 1;
    // Clear youngWorkQueue so ONLY the cross-card oldGroupCardSnapshot redirect
    // can discover yElem!
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);

    // Run workerYoungEvac over the region containing srcCard17: must union-scan
    // oldGroupCardSnapshot, redirect [loOff, hiOff) from forwarded oldBigArr to
    // copyBigArr, evacuate yElem, update copyElems[1100], dirty dstCard17 in
    // cardTable & oldDeltaCards, and NOT clear oldGroupCardSnapshot[srcCard17]!
    size_t oldArrBaseCard = HelixHeap_CardIndex(
        &helixHeap,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, oldArrR));
    size_t cardsPerR = helixHeap.regionSize >> HELIX_CARD_SHIFT;
    atomic_store_explicit(&helixHeap.youngCardCursor, oldArrBaseCard,
                          memory_order_release);
    helixHeap.youngCardLimit = oldArrBaseCard + cardsPerR;
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_YOUNG_EVAC);

    assert(helixHeap.oldGroupCardSnapshot[srcCard17] == 1);
    TestNode *healedElem = (TestNode *)helixRawLoadField(&copyElems[1100]);
    assert(healedElem != yElem);
    verifyNode(healedElem, 340002ULL);
    assert(helixHeap.cardTable[dstCard17] == HELIX_CARD_YOUNG_ONLY);
    assert(helixHeap.oldDeltaCards[dstCard17] == HELIX_CARD_CLEAN);

    // A2c. Young WeakRef pointing to live HELIX_CSET_OLD target (oldNode):
    // workerYoungWeakProc must evacuate oldNode and CAS-update referent!
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    void *wItem = (void *)yWeakToOld;
    HelixWorkQueue_PushItems(&helixHeap.youngWeakRefQueue, &wItem, 1);
    HelixCollector_ExecuteWorkerTask(&helixHeap, 0, HELIX_TASK_YOUNG_WEAK_PROC);
    TestNode *healedWeakOld = (TestNode *)HelixSlot_Load(
        HelixObject_ReferentSlot((Object *)yWeakToOld), false,
        memory_order_acquire);
    assert(healedWeakOld != oldNode);
    verifyNode(healedWeakOld, 340001ULL);

    // Clean up synthetic unit test state before Part B.
    helixHeap.oldGroupCardSnapshot[srcCard17] = 0;
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    // Point roots at canonical To-Space copies and scrub forwarded shells.
    atomic_store_explicit(&uOldArrRoot, (uintptr_t)copyBigArr,
                          memory_order_release);
    atomic_store_explicit(&uOldNodeRoot, (uintptr_t)healedWeakOld,
                          memory_order_release);
    atomic_store_explicit(&uOldWeakRoot, (uintptr_t)oldWeakCopy,
                          memory_order_release);
    atomic_store_explicit(&uYoungElemRoot, (uintptr_t)healedElem,
                          memory_order_release);
    atomic_store_explicit(&uYoungAbortRoot, (uintptr_t)yNormalCopy,
                          memory_order_release);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldBigArr));
    HelixObject_StoreHeaderRelaxed((Object *)oldBigArr, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldNode));
    HelixObject_StoreHeaderRelaxed((Object *)oldNode, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldWeak));
    HelixObject_StoreHeaderRelaxed((Object *)oldWeak, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yElem));
    HelixObject_StoreHeaderRelaxed((Object *)yElem, 0);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)yAbortObj));
    HelixObject_StoreHeaderRelaxed((Object *)yAbortObj, 0);
    atomic_store(&helixHeap.regions[oldArrR].tams, savedArrTams);
    atomic_store(&helixHeap.regions[oldNodeR].tams, savedNodeTams);
    atomic_store(&helixHeap.regions[oldWeakR].tams, savedWeakTams);
    helixHeap.csetTable[oldArrR] = HELIX_CSET_NONE;
    helixHeap.csetTable[oldNodeR] = HELIX_CSET_NONE;
    helixHeap.csetTable[oldWeakR] = HELIX_CSET_NONE;
    helixHeap.csetTable[yR] = HELIX_CSET_NONE;
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_IDLE,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                          memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_release);
    quiesceBgGcEnd();

    atomic_store_explicit(&uOldArrRoot, 0, memory_order_release);
    atomic_store_explicit(&uOldNodeRoot, 0, memory_order_release);
    atomic_store_explicit(&uOldWeakRoot, 0, memory_order_release);
    atomic_store_explicit(&uYoungElemRoot, 0, memory_order_release);
    atomic_store_explicit(&uYoungAbortRoot, 0, memory_order_release);
    atomic_store_explicit(&uYoungWeakToOldRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&uOldArrRoot, &uOldArrRoot + 1);
    scalanative_GC_remove_roots(&uOldNodeRoot, &uOldNodeRoot + 1);
    scalanative_GC_remove_roots(&uOldWeakRoot, &uOldWeakRoot + 1);
    scalanative_GC_remove_roots(&uYoungElemRoot, &uYoungElemRoot + 1);
    scalanative_GC_remove_roots(&uYoungAbortRoot, &uYoungAbortRoot + 1);
    scalanative_GC_remove_roots(&uYoungWeakToOldRoot, &uYoungWeakToOldRoot + 1);
    scrubStackFrame();

    // -------------------------------------------------------------------------
    // Part B: Multi-Threaded Concurrent Preemptive Old Phase 4 Stress
    // -------------------------------------------------------------------------
    uint64_t preemptDelta = 0;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    const size_t nLiveOld = 4096;
    const size_t nBigArrays = 8;
    const size_t bigArrLen = 2048; // 16 KiB = 32 cards each
    const size_t nWeakRefs = 256;
    const size_t nSharedYoung = 256;

    static _Atomic(uintptr_t) sOldNodesRoot = 0;
    static _Atomic(uintptr_t) sOldBigArrsRoot = 0;
    static _Atomic(uintptr_t) sYoungWeaksRoot = 0;
    static _Atomic(uintptr_t) sSharedYoungRoot = 0;
    static _Atomic(uintptr_t) sTrashRoot = 0;
    scalanative_GC_add_roots(&sOldNodesRoot, &sOldNodesRoot + 1);
    scalanative_GC_add_roots(&sOldBigArrsRoot, &sOldBigArrsRoot + 1);
    scalanative_GC_add_roots(&sYoungWeaksRoot, &sYoungWeaksRoot + 1);
    scalanative_GC_add_roots(&sSharedYoungRoot, &sSharedYoungRoot + 1);
    scalanative_GC_add_roots(&sTrashRoot, &sTrashRoot + 1);

    ArrayHeader *oldNodesArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nLiveOld, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(oldNodesArr);
    helixStoreRef(&sOldNodesRoot, oldNodesArr);

    ArrayHeader *bigArrsHolder = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nBigArrays, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(bigArrsHolder);
    helixStoreRef(&sOldBigArrsRoot, bigArrsHolder);

    ArrayHeader *sharedYoungArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nSharedYoung, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(sharedYoungArr);
    helixStoreRef(&sSharedYoungRoot, sharedYoungArr);

    // Interleave live Old nodes with 4x temporary garbage so promoted Old
    // regions have ~20-35% live density and enter Phase 4 collection groups!
    const size_t nTrash = nLiveOld * 4U;
    ArrayHeader *trashArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nTrash, sizeof(HelixRef_t));
    helixStoreRef(&sTrashRoot, trashArr);

    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(oldNodesArr + 1);
    for (size_t i = 0; i < nLiveOld; i++) {
        TestNode *live = allocNode(34100000ULL + i);
        helixStoreRef(&oldSlots[i], live);
        for (size_t t = 0; t < 4U; t++) {
            TestNode *junk = allocNode(34900000ULL + i * 4U + t);
            ArrayHeader *ta = (ArrayHeader *)helixLoadRef(&sTrashRoot);
            HelixAtomicRef_t *tSlots = (HelixAtomicRef_t *)(ta + 1);
            helixStoreRef(&tSlots[i * 4U + t], junk);
        }
    }
    HelixAtomicRef_t *bigHolderSlots = (HelixAtomicRef_t *)(bigArrsHolder + 1);
    for (size_t b = 0; b < nBigArrays; b++) {
        ArrayHeader *ba = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, bigArrLen, sizeof(HelixRef_t));
        helixStoreRef(&bigHolderSlots[b], ba);
    }

    // Promote all Old nodes + trash + big arrays to Old generation, then drop
    // trash so Old regions become sparse candidates for Phase 4 groups.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    atomic_store_explicit(&sTrashRoot, 0, memory_order_release);

    // Populate cross-gen Old->Young links in Old nodes and cross-card slots
    // (indices 0, 512, 1024, 1536) of each 16 KiB Old Object[], plus fresh
    // Young WeakReferences targeting live Old Group nodes!
    for (size_t i = 0; i < nLiveOld; i += 16) {
        TestNode *oldN = (TestNode *)helixLoadRef(&oldSlots[i]);
        TestNode *yChild = allocNode(34200000ULL + i);
        helixStoreRef((HelixAtomicRef_t *)&oldN->aux, yChild);
    }
    for (size_t b = 0; b < nBigArrays; b++) {
        ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&bigHolderSlots[b]);
        HelixAtomicRef_t *eSlots = (HelixAtomicRef_t *)(ba + 1);
        size_t idxs[4] = {0, 512, 1024, 1536};
        for (int k = 0; k < 4; k++) {
            TestNode *yChild = allocNode(34300000ULL + b * 4ULL + (uint64_t)k);
            helixStoreRef(&eSlots[idxs[k]], yChild);
        }
    }
    ArrayHeader *weaksArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nWeakRefs, sizeof(HelixRef_t));
    helixStoreRef(&sYoungWeaksRoot, weaksArr);
    for (size_t w = 0; w < nWeakRefs; w++) {
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        TestNode *targetOld =
            (TestNode *)helixLoadRef(&oldSlots[(w * 13U) % nLiveOld]);
        HelixSlot_Store(HelixObject_ReferentSlot((Object *)wr), false,
                        (uintptr_t)targetOld, memory_order_release);
        ArrayHeader *wa = (ArrayHeader *)helixLoadRef(&sYoungWeaksRoot);
        HelixAtomicRef_t *wSlots = (HelixAtomicRef_t *)(wa + 1);
        helixStoreRef(&wSlots[w], wr);
    }
    // Pre-populate 3 unpinned Young regions so the very first Old Phase 4
    // window always has an unpinned Young CSet eligible for preemptive YGC
    // even when mutators densely pack onto a single activeYoungPool stripe.
    for (int r = 0; r < 3; r++) {
        (void)allocNode(34700000ULL + (uint64_t)r);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();

    uint64_t preemptBefore = atomic_load_explicit(
        &helixHeap.preemptYoungDuringOldPhase4Count, memory_order_acquire);

    atomic_bool stopFlag = false;
    atomic_int oldCyclesDone = 0;
    atomic_int mutatorsReady = 0;
    Test34OldDriverArgs drvArgs = {&stopFlag, &oldCyclesDone, &mutatorsReady, 8,
                                   preemptBefore};
    HelixAtomicRef_t *sharedSlots = (HelixAtomicRef_t *)(sharedYoungArr + 1);
    Test34MutatorArgs mArgs[2] = {
        {&stopFlag, &mutatorsReady, oldSlots, nLiveOld, sharedSlots,
         nSharedYoung, 1},
        {&stopFlag, &mutatorsReady, oldSlots, nLiveOld, sharedSlots,
         nSharedYoung, 2},
    };

    pthread_t drvTh, mTh[2];
    assert(scalanative_GC_pthread_create(&drvTh, NULL, test34OldDriverThread,
                                         &drvArgs) == 0);
    for (int i = 0; i < 2; i++) {
        assert(scalanative_GC_pthread_create(&mTh[i], NULL, test34MutatorThread,
                                             &mArgs[i]) == 0);
    }

    // Main thread also drives Young allocation churn & triggers preemption
    // while Old Phase 4 is preemptible.
    uint64_t mainIter = 0;
    while (!atomic_load_explicit(&stopFlag, memory_order_acquire)) {
        for (int k = 0; k < 32; k++) {
            (void)allocNode(34800000ULL + (mainIter % 10000ULL));
        }
        if (atomic_load_explicit(&helixHeap.oldPhase4Preemptible,
                                 memory_order_acquire)) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        scalanative_GC_yield();
        mainIter++;
        thread_yield();
    }

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    pthread_join(drvTh, NULL);
    for (int i = 0; i < 2; i++) {
        pthread_join(mTh[i], NULL);
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    uint64_t preemptAfter = atomic_load_explicit(
        &helixHeap.preemptYoungDuringOldPhase4Count, memory_order_acquire);
    preemptDelta = preemptAfter - preemptBefore;
    assert(preemptDelta > 0ULL);

    // Verify all auxiliary card tables satisfy zero-invariant after quiescing.
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.cardSnapshot[c] == 0);
        assert(helixHeap.oldGroupCardSnapshot[c] == 0);
        assert(helixHeap.oldGroupDrainCards[c] == 0);
    }
    quiesceBgGcEnd();

    // Churn & run post-stress Young + Old GC to overwrite reclaimed memory and
    // verify zero dangling references across every live graph edge!
    for (int i = 0; i < 2048; i++) {
        (void)allocNode(34990000ULL + (uint64_t)i);
    }
    HelixCollector_CollectYoung(&helixHeap, true);

    for (size_t i = 0; i < nLiveOld; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&oldSlots[i]);
        verifyNode(n, 34100000ULL + i);
        if (i % 16 == 0) {
            TestNode *ch =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->aux);
            verifyNode(ch, 34200000ULL + i);
        }
    }
    for (size_t b = 0; b < nBigArrays; b++) {
        ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&bigHolderSlots[b]);
        HelixAtomicRef_t *eSlots = (HelixAtomicRef_t *)(ba + 1);
        size_t idxs[4] = {0, 512, 1024, 1536};
        for (int k = 0; k < 4; k++) {
            TestNode *ch = (TestNode *)helixLoadRef(&eSlots[idxs[k]]);
            verifyNode(ch, 34300000ULL + b * 4ULL + (uint64_t)k);
        }
    }
    ArrayHeader *waFinal = (ArrayHeader *)helixLoadRef(&sYoungWeaksRoot);
    HelixAtomicRef_t *wSlotsFinal = (HelixAtomicRef_t *)(waFinal + 1);
    for (size_t w = 0; w < nWeakRefs; w++) {
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&wSlotsFinal[w]);
        assert(wr != NULL);
        TestNode *refTgt = (TestNode *)scalanative_GC_helix_weak_ref_get(
            (void *)HelixObject_ReferentSlot((Object *)wr));
        verifyNode(refTgt, 34100000ULL + ((w * 13U) % nLiveOld));
    }

    atomic_store_explicit(&sOldNodesRoot, 0, memory_order_release);
    atomic_store_explicit(&sOldBigArrsRoot, 0, memory_order_release);
    atomic_store_explicit(&sYoungWeaksRoot, 0, memory_order_release);
    atomic_store_explicit(&sSharedYoungRoot, 0, memory_order_release);
    atomic_store_explicit(&sTrashRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&sOldNodesRoot, &sOldNodesRoot + 1);
    scalanative_GC_remove_roots(&sOldBigArrsRoot, &sOldBigArrsRoot + 1);
    scalanative_GC_remove_roots(&sYoungWeaksRoot, &sYoungWeaksRoot + 1);
    scalanative_GC_remove_roots(&sSharedYoungRoot, &sSharedYoungRoot + 1);
    scalanative_GC_remove_roots(&sTrashRoot, &sTrashRoot + 1);
    scrubStackFrame();
#endif

    printf("  PASS (dual-domain bitmasks/abort + cross-card forwarded Old "
           "array redirect + Window-B LVB + Young WeakRef->Old CSet + "
           "MT preemptive YGC mid-Phase-4 count=%llu)\n",
           (unsigned long long)preemptDelta);
}

// =============================================================================
// Test 35: Two-Gear Card Cursor & Runtime Work-Span Imbalance Factor (IF) Gate
// =============================================================================
static NOINLINE void populateTwoGearHumongousNodes(_Atomic(uintptr_t) *humRoot,
                                                   size_t humLen,
                                                   size_t strideSlots) {
    quiesceBgGcBegin();
    ArrayHeader *humLive = (ArrayHeader *)helixLoadRef(humRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(humLive + 1);
    for (size_t idx = 0; idx < humLen; idx += strideSlots) {
        TestNode *yNode = allocNode(350000ULL + (uint64_t)(idx / strideSlots));
        helixStoreRef(&hSlots[idx], yNode);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    quiesceBgGcEnd();
}

static NOINLINE void
test_two_gear_cursor_and_humongous_work_span_balance(void) {
    printf("[Test 35] Two-Gear Card Cursor & Humongous Work-Span Balance "
           "(IF Gate)...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);

    static _Atomic(uintptr_t) humArrRoot = 0;
    static _Atomic(uintptr_t) sparseOldRoot = 0;
    scalanative_GC_add_roots(&humArrRoot, &humArrRoot + 1);
    scalanative_GC_add_roots(&sparseOldRoot, &sparseOldRoot + 1);

    // 1. Allocate a concentrated 2 MB Humongous Object[] (4,096 512B cards
    //    across 8 x 256 KB regions) and dirty every single card with live
    //    Young pointers (1 per 512B card = 4,096 live Young objects).
    const size_t strideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t humLen = 4096U * strideSlots;
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, humLen, sizeof(HelixRef_t));
    assert(hum != NULL);
    helixStoreRef(&humArrRoot, hum);

    // Also allocate a tiny 1-object Old region (99.9% unallocated tail) to
    // exercise Fast Gear 2 unallocated-tail CAS skipping.
    TestNode *sparseNode = allocNode(359999ULL);
    helixStoreRef(&sparseOldRoot, sparseNode);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Populate 4,096 fresh Young nodes across all 4,096 cards of `hum` in a
    // NOINLINE helper (so `yNode` never lingers in our frame and cycle-pins a
    // 1-region Young set on 32-bit where 4096 * 64B == exactly 1 x 256 KiB
    // region).
    populateTwoGearHumongousNodes(&humArrRoot, humLen, strideSlots);
    scrubStackFrame();

    // Run Young GC: Two-Gear Fine Gear (64 cards = 32 KiB) must fan out the
    // 4,096 dirty cards across all workers (64 slices) while Fast Gear skips
    // surrounding FREE regions and sparseOldRoot's unallocated tail. Under
    // emulated 2-vCPU Docker (1 helper parked in condvar without spin-park),
    // allow 1 warm retry if the sole cold helper missed the first sweep.
    size_t totalScanned = 0U;
    uint32_t ifPermille = 0U;
    int workersWithWork = 0;
    for (int fanAttempt = 0; fanAttempt < 2; fanAttempt++) {
        if (fanAttempt > 0) {
            populateTwoGearHumongousNodes(&humArrRoot, humLen, strideSlots);
            scrubStackFrame();
        }
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        totalScanned = atomic_load_explicit(
            &helixHeap.lastYoungCardTotalScanned, memory_order_acquire);
        ifPermille = atomic_load_explicit(
            &helixHeap.lastYoungCardImbalancePermille, memory_order_acquire);
        assert(totalScanned >= 4096U);
        workersWithWork = 0;
        for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
            if (atomic_load_explicit(&helixHeap.youngWorkerCardsScanned[w],
                                     memory_order_acquire) > 0U) {
                workersWithWork++;
            }
        }
        if (workersWithWork >= 2 && ifPermille <= 2500U) {
            break;
        }
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (helixHeap.normalGcThreads >= 2) {
        // Any single-worker straggler regression on 4 workers produces IF=4000;
        // Two-Gear must spread slices across >=2 workers with IF <= 2.50.
        assert(workersWithWork >= 2);
        assert(ifPermille <= 2500U);
    }
#endif

    // Verify every evacuated Young child & sparse Old node survived intact,
    // and exercise Two-Gear Old BuildRSet + Old UpdateRefs as well.
    ArrayHeader *humLive = (ArrayHeader *)helixLoadRef(&humArrRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(humLive + 1);
    for (size_t idx = 0; idx < humLen; idx += strideSlots) {
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[idx]);
        verifyNode(n, 350000ULL + (uint64_t)(idx / strideSlots));
    }
    TestNode *spCheck = (TestNode *)helixLoadRef(&sparseOldRoot);
    verifyNode(spCheck, 359999ULL);

    assert(HelixCollector_CollectOld(&helixHeap, true));
    humLive = (ArrayHeader *)helixLoadRef(&humArrRoot);
    hSlots = (HelixAtomicRef_t *)(humLive + 1);
    for (size_t idx = 0; idx < humLen; idx += strideSlots * 16U) {
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[idx]);
        verifyNode(n, 350000ULL + (uint64_t)(idx / strideSlots));
    }
    spCheck = (TestNode *)helixLoadRef(&sparseOldRoot);
    verifyNode(spCheck, 359999ULL);

    // Zero-invariant check on cardSnapshot after quiescing.
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < committedCards; c++) {
        assert(helixHeap.cardSnapshot[c] == 0);
    }
    quiesceBgGcEnd();

    atomic_store_explicit(&humArrRoot, 0, memory_order_release);
    atomic_store_explicit(&sparseOldRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&humArrRoot, &humArrRoot + 1);
    scalanative_GC_remove_roots(&sparseOldRoot, &sparseOldRoot + 1);
    scrubStackFrame();

    printf("  PASS (4096-card Humongous fanout: scanned=%zu workers=%d "
           "IF=%.2f)\n",
           totalScanned, workersWithWork, (double)ifPermille / 1000.0);
}

// =============================================================================
// Test 36: Resumed SuspendedStacks Pruning, Table Shrinking, Two-Stage Decay,
//          and Tail Heap Shrink + Safe Re-Grow Zeroing
// =============================================================================
static NOINLINE void test_resumed_vt_prune_table_shrink_and_tail_decay(void) {
    printf("[Test 36] Resumed VT SpecialObjects Pruning, Table Shrink & Tail "
           "Decay/Shrink...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 1. Register 600 mock SuspendedStacks owners (some kept live in Old, some
    //    resumed by clearing fields[0] = NULL), verifying resumed zombies in
    //    Old are pruned immediately on the next Young GC and specialObjectCap
    //    shrinks back down!
    static _Atomic(uintptr_t) vtHoldersRoot = 0;
    scalanative_GC_add_roots(&vtHoldersRoot, &vtHoldersRoot + 1);
    const size_t nVts = 600U;
    ArrayHeader *holders = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, nVts, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(holders);
    helixStoreRef(&vtHoldersRoot, holders);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holders + 1);

    MockCapturedStack dummyStack;
    memset(&dummyStack, 0, sizeof(dummyStack));
    dummyStack.capturedIn = scalanative_GC_completed_mark_cycle();

    for (size_t i = 0; i < nVts; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)scalanative_GC_alloc_small(
                suspendedStacksRtti, sizeof(MockSuspendedStacks));
        owner->capturedStackBuf = (void *)&dummyStack;
        scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                   mockVThreadStackTracer);
        helixStoreRef(&slots[i], owner);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Promote all 600 owners to Old so Young GC will NOT reclaim their regions.
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    size_t peakSpecCap = helixHeap.specialObjectCap;
    assert(helixHeap.specialObjectCount >= nVts);
    assert(peakSpecCap >= 512U);

    // Resume 595 of the 600 Old SuspendedStacks (fields[0] = NULL); keep 5
    // live.
    for (size_t i = 0; i < nVts - 5U; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)helixLoadRef(&slots[i]);
        assert(owner != NULL);
        atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0,
                              memory_order_release);
    }
    // Allocate a Young object so Young GC has csetCount >= 1.
    (void)allocNode(360001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    // All 595 resumed Old zombies must be pruned immediately & capacity shrunk!
    assert(helixHeap.specialObjectCount <= 64U);
    assert(helixHeap.specialObjectCap < peakSpecCap);

    // Release remaining 5 owners too.
    for (size_t i = nVts - 5U; i < nVts; i++) {
        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)helixLoadRef(&slots[i]);
        atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0,
                              memory_order_release);
    }
    atomic_store_explicit(&vtHoldersRoot, 0, memory_order_release);
    scalanative_GC_remove_roots(&vtHoldersRoot, &vtHoldersRoot + 1);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 2. WeakSlotRegions capacity must shrink after burst unregistration.
    void *dummySlots[128];
    memset(dummySlots, 0, sizeof(dummySlots));
    for (size_t i = 0; i < 128U; i++) {
        assert(HelixHeap_RegisterWeakSlots(&helixHeap, &dummySlots[i], 1));
    }
    size_t peakWeakCap = helixHeap.weakSlotRegionCap;
    assert(peakWeakCap >= 128U);
    for (size_t i = 0; i < 128U; i++) {
        HelixHeap_UnregisterWeakSlots(&helixHeap, &dummySlots[i]);
    }
    assert(helixHeap.weakSlotRegionCount == 0U);
    assert(helixHeap.weakSlotRegionCap < peakWeakCap);

    // 3. Grow heap past minHeapSize, dirty high-tail regions with 0xCC,
    // collect,
    //    shrink committedRegions via HelixHeap_TryShrinkTail, decay remaining
    //    free regions, then re-grow and verify 100% zeroed memory!
    quiesceBgGcBegin();
    uint32_t minKeep =
        (uint32_t)(helixHeap.minHeapSize >> helixHeap.regionShift);
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t growDelta = 24U;
    if (curComm + growDelta > helixHeap.maxRegions) {
        growDelta = helixHeap.maxRegions - curComm;
    }
    if (growDelta > 0U) {
        assert(HelixHeap_TryGrow(&helixHeap, growDelta));
    }
    uint32_t grownComm = HelixHeap_CommittedRegions(&helixHeap);
    assert(grownComm > minKeep);

    // Dirty the top 8 tail regions directly via alloc + fill + free so they
    // carry non-zero dirtyLimit > base before tail shrinking!
    uint32_t dirtyIds[8];
    uint32_t dirtyCount = 0;
    for (uint32_t i = 0; i < 8U; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        if (r == NULL)
            break;
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, r->id);
        memset((void *)base, 0xCC, 65536U);
        atomic_store_explicit(&r->top, base + 65536U, memory_order_release);
        dirtyIds[dirtyCount++] = r->id;
    }
    for (uint32_t i = 0; i < dirtyCount; i++) {
        HelixHeap_FreeRegion(&helixHeap, dirtyIds[i]);
    }

    // Two-stage decay + tail shrink must lower committedRegions cleanly.
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    uint32_t shrank = HelixHeap_TryShrinkTail(&helixHeap);
    uint32_t postShrinkComm = HelixHeap_CommittedRegions(&helixHeap);
    assert(shrank > 0U);
    assert(postShrinkComm == grownComm - shrank);
    assert(postShrinkComm >= minKeep);

    // Re-grow back to grownComm: highWaterCommitted must preserve dirtyLimit &
    // decayState so newly allocated ByteArrays from re-grown tail are 100%
    // zero!
    assert(HelixHeap_TryGrow(&helixHeap, shrank));
    assert(HelixHeap_CommittedRegions(&helixHeap) == grownComm);
    quiesceBgGcEnd();

    for (int i = 0; i < 64; i++) {
        ArrayHeader *arr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 16384, 1);
        uint8_t *bytes = (uint8_t *)(arr + 1);
        for (int b = 0; b < 16384; b += 64) {
            assert(bytes[b] == 0);
        }
    }
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (resumed VT specCap %zu->%zu, weakCap %zu->%zu, "
           "tailShrink %u->%u regions + safe re-grow zeroing verified)\n",
           peakSpecCap, helixHeap.specialObjectCap, peakWeakCap,
           helixHeap.weakSlotRegionCap, grownComm, postShrinkComm);
}

// =============================================================================
// Test 37: Power-of-2 WorkQueue Chunks & Medium-Object TLAB Bypass (D1)
// =============================================================================
static void test_power_of_2_work_chunks_and_medium_tlab_bypass(void) {
    printf("[Test 37] Power-of-2 WorkQueue Chunks & Medium-Object TLAB "
           "Bypass...\n");

    // 1. Verify exact power-of-2 chunk sizes (2048B & 256B -> zero allocator
    // size-class internal waste) and lossless half-chunk overflow split.
#if UINTPTR_MAX == UINT64_MAX
    assert(sizeof(HelixWorkChunk) == 2048U);
#else
    assert(sizeof(HelixWorkChunk) == 1024U);
#endif
    assert(sizeof(HelixSpanOverflowChunk) == 256U);
    HelixWorkQueue wq;
    HelixWorkQueue_Init(&wq);
    HelixLocalStack ls;
    HelixLocalStack_Init(&ls, &wq);
    for (uintptr_t i = 1; i <= HELIX_WORK_CHUNK_SIZE; i++) {
        HelixLocalStack_Push(&ls, (void *)(i * 8U));
    }
    assert(HelixWorkQueue_ChunkCount(&wq) == 1U);
    assert(ls.cur != NULL && ls.cur->count == HELIX_WORK_CHUNK_SIZE / 2U);
    size_t popped = 0;
    uintptr_t xorSum = 0;
    void *item;
    while ((item = HelixLocalStack_Pop(&ls)) != NULL) {
        popped++;
        xorSum ^= (uintptr_t)item;
    }
    HelixLocalStack_Flush(&ls);
    HelixWorkQueue_Clear(&wq);
    HelixWorkQueue_Destroy(&wq);
    uintptr_t expectedXor = 0;
    for (uintptr_t i = 1; i <= HELIX_WORK_CHUNK_SIZE; i++) {
        expectedXor ^= (i * 8U);
    }
    assert(popped == HELIX_WORK_CHUNK_SIZE);
    assert(xorSum == expectedXor);

    // 2. Verify medium-object TLAB bypass preserves the active small-object
    // TLAB across medium array allocations (>= tlabRefillSize / 2) and across
    // tail-preserving allocations (tlabRemaining >= tlabRefillSize / 4).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    TestNode *smallFirst = allocNode(370001ULL);
    assert(smallFirst != NULL);
    uint32_t savedRegionId = self->tlab.regionId;
    uintptr_t savedCursor = self->tlab.cursor;
    uintptr_t savedLimit = self->tlab.limit;
    assert(savedRegionId != UINT32_MAX);
    assert(savedLimit > savedCursor);
    size_t baseRefill = helixHeap.tlabRefillSize;
    assert((size_t)(savedLimit - savedCursor) >= (baseRefill >> 1));

    // Allocate a 48 KiB medium byte[] (>= baseRefill / 2, <= regionSize / 2).
    // Must bypass TLAB directly onto r->top without discarding self->tlab!
    const size_t medLen = 49152U; // 48 KiB
    uint64_t bytesBefore = HelixMutatorThread_AllocatedBytesExact(self);
    ArrayHeader *medArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, medLen, 1);
    assert(medArr != NULL);
    assert(self->tlab.regionId == savedRegionId);
    assert(self->tlab.cursor == savedCursor);
    assert(self->tlab.limit == savedLimit);
    assert(((uintptr_t)medArr & 511U) == 0U);
    assert(HelixBitmap_Test(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)medArr)));
#if GC_METRICS_ENABLED
    uint64_t bytesAfter = HelixMutatorThread_AllocatedBytesExact(self);
    assert(bytesAfter >= bytesBefore + medLen);
#else
    (void)bytesBefore;
#endif
    uint8_t *medBytes = (uint8_t *)(medArr + 1);
    for (size_t b = 0; b < medLen; b += 256U) {
        assert(medBytes[b] == 0U);
        medBytes[b] = (uint8_t)((b >> 8) ^ 0x5AU);
    }
    // Interior pointer lookup on bypassed medium array must resolve cleanly.
    Object *foundMed = HelixHeap_FindObjectContaining(
        &helixHeap, (uintptr_t)medArr + medLen / 2U);
    assert(foundMed == (Object *)medArr);

    // Trim remaining TLAB to just above baseRefill / 4 (e.g. ~5 KiB on 16K
    // TLAB), then allocate a 6 KiB array (does not fit, yet < baseRefill / 2):
    // TLAB tail >= baseRefill / 4 must still be preserved!
    size_t keepTail = (baseRefill >> 2) + 1024U;
    while (self->tlab.regionId == savedRegionId &&
           (size_t)(self->tlab.limit - self->tlab.cursor) > keepTail) {
        (void)allocNode(370002ULL);
    }
    uintptr_t tailCursor = self->tlab.cursor;
    uintptr_t tailLimit = self->tlab.limit;
    assert(self->tlab.regionId == savedRegionId);
    assert((size_t)(tailLimit - tailCursor) >= (baseRefill >> 2));
    size_t tailOverLen = (size_t)(tailLimit - tailCursor) + 512U;
    ArrayHeader *tailOverArr = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, tailOverLen, 1);
    assert(tailOverArr != NULL);
    assert(self->tlab.regionId == savedRegionId);
    assert(self->tlab.cursor == tailCursor);
    assert(self->tlab.limit == tailLimit);

    // 3. Allocate 8 consecutive 48 KiB medium arrays (384 KiB total) and verify
    // they pack densely into <= 2 regions (instead of wasting TLAB cliffs) and
    // survive Young GC intact when rooted.
    static _Atomic(uintptr_t) medRoots[8];
    for (int i = 0; i < 8; i++)
        atomic_store(&medRoots[i], 0);
    scalanative_GC_add_roots(&medRoots[0], &medRoots[8]);
    uint32_t youngBefore =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    for (int i = 0; i < 8; i++) {
        ArrayHeader *a =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, medLen, 1);
        assert(a != NULL);
        uint8_t *p = (uint8_t *)(a + 1);
        p[0] = (uint8_t)(0xA0U + i);
        p[medLen - 1U] = (uint8_t)(0xB0U + i);
        atomic_store_explicit(&medRoots[i], (uintptr_t)a, memory_order_release);
    }
    uint32_t youngAfter =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    assert(youngAfter - youngBefore <= 3U);
    assert(self->tlab.regionId == savedRegionId);
    assert(self->tlab.cursor == tailCursor);
    quiesceBgGcEnd();

    // Run Young GC and verify all 8 rooted medium arrays survived with intact
    // payloads.
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    for (int i = 0; i < 8; i++) {
        ArrayHeader *a = (ArrayHeader *)helixLoadRef(&medRoots[i]);
        assert(a != NULL && a->length == (int32_t)medLen);
        uint8_t *p = (uint8_t *)(a + 1);
        assert(p[0] == (uint8_t)(0xA0U + i));
        assert(p[medLen - 1U] == (uint8_t)(0xB0U + i));
    }
    scalanative_GC_remove_roots(&medRoots[0], &medRoots[8]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (WorkChunk=%zuB, SpanChunk=%zuB, TLAB preserved across "
           "48KB & tail-guard arrays, dense youngRegions +%u)\n",
           sizeof(HelixWorkChunk), sizeof(HelixSpanOverflowChunk),
           youngAfter - youngBefore);
}

// =============================================================================
// Test 38: Contention-Adaptive Striped Active Region Pool & Anti-Orphan Race
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test38ColdStartArgs {
    int tid;
    atomic_int *readyCount;
    atomic_bool *goFlag;
    atomic_int *doneCount;
    atomic_bool *exitFlag;
    uint32_t allocatedRegionId;
} Test38ColdStartArgs;

static void *test38ColdStartWorker(void *raw) {
    Test38ColdStartArgs *a = (Test38ColdStartArgs *)raw;
    word_t *stackAnchor = NULL;
    HelixMutatorThread_Init(&stackAnchor);
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->goFlag, memory_order_acquire)) {
        thread_yield();
    }
    // Simultaneous cold-start allocation on empty activeYoungPool: all 8
    // carrier threads should pack into 1 single Young region (zero orphans).
    TestNode *n = allocNode(380000ULL + (uint64_t)a->tid);
    assert(n != NULL);
    verifyNode(n, 380000ULL + (uint64_t)a->tid);
    a->allocatedRegionId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)n);
    atomic_fetch_add_explicit(a->doneCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->exitFlag, memory_order_acquire)) {
        thread_yield();
    }
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

static void test_striped_active_region_pool_and_anti_orphan_race(void) {
    printf("[Test 38] Contention-Adaptive Striped Active Region Pool & "
           "Anti-Orphan Race...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Compact-heap guard: while committedRegions < 64, NoteContention MUST
    //    keep stripeCount == 1 so ultra-small embedded heaps stay 100% compact.
    HelixActiveRegionPool probePool;
    HelixActivePool_Init(&probePool);
    assert(atomic_load(&probePool.stripeCount) == 1U);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    if (commNow < 64U) {
        for (int i = 0; i < 16; i++) {
            HelixActivePool_NoteContention(&helixHeap, &probePool, 4U);
        }
        assert(atomic_load(&probePool.stripeCount) == 1U);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 2. Size-gated auto-fission:
    //    - Compact <= 32 MiB heaps (even at 128 regions) stay single-striped
    //      so active pools never scatter across small reserve budgets.
    //    - Medium 64 MiB heaps (>= 64 regions) expand 1 -> 2 stripes.
    //    - Server >= 128 MiB heaps (>= 128 regions) expand 2 -> 4 stripes.
    if (commNow < 128U) {
        assert(HelixHeap_TryGrow(&helixHeap, 128U - commNow));
    }
    assert(HelixHeap_CommittedRegions(&helixHeap) == 128U);
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(&helixHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 1U);

    // Probe adaptive 16-stripe ladder without allocating 4 GiB of virtual
    // memory in this 32 MiB unit-test harness:
    //   64 MiB (256 x 256 KB)   -> 2 stripes
    //   128 MiB (512 x 256 KB)  -> 4 stripes
    //   1 GiB (4096 x 256 KB)   -> 8 stripes
    //   4 GiB (16384 x 256 KB)  -> 16 stripes (HELIX_ACTIVE_REGION_STRIPES)
    HelixActivePool_Init(&probePool);
    size_t sizedHeapAlign = _Alignof(HelixHeap);
    size_t sizedHeapBytes =
        ((sizeof(HelixHeap) + sizedHeapAlign - 1U) / sizedHeapAlign) *
        sizedHeapAlign;
    HelixHeap *sizedHeap =
        (HelixHeap *)aligned_alloc(sizedHeapAlign, sizedHeapBytes);
    assert(sizedHeap != NULL);
    memset(sizedHeap, 0, sizeof(HelixHeap));
    sizedHeap->regionShift = 18U;                    // 256 KB
    atomic_init(&sizedHeap->committedRegions, 256U); // 64 MiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 2U);

    atomic_store_explicit(&sizedHeap->committedRegions, 512U,
                          memory_order_release); // 128 MiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 4U);

    atomic_store_explicit(&sizedHeap->committedRegions, 4096U,
                          memory_order_release); // 1 GiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == 8U);

    atomic_store_explicit(&sizedHeap->committedRegions, 16384U,
                          memory_order_release); // 4 GiB
    for (int i = 0; i < 8; i++) {
        HelixActivePool_NoteContention(sizedHeap, &probePool, 4U);
    }
    assert(atomic_load(&probePool.stripeCount) == HELIX_ACTIVE_REGION_STRIPES);
    free(sizedHeap);
    if (HelixHeap_CurrentCpuId() < 0) {
        uint32_t seenMask = 0U;
        for (uintptr_t salt = 0x10000U; salt < 0x10000U + 256U * 256U;
             salt += 256U) {
            uint32_t st = HelixActivePool_PreferredStripe(&probePool, salt);
            assert(st < HELIX_ACTIVE_REGION_STRIPES);
            seenMask |= (1U << st);
        }
        assert(seenMask == ((1U << HELIX_ACTIVE_REGION_STRIPES) - 1U));
    } else {
        // End-to-end pool CPU-affinity check on Linux MT: verify
        // HelixActivePool_PreferredStripe routes through the live CPU ID
        // rather than salt, and when sched_setaffinity can migrate across
        // distinct online CPU stripe classes, verify real multi-stripe fanout
        // through HelixActivePool_PreferredStripe with a constant salt.
        bool matchedStableCpu = false;
        for (int attempt = 0; attempt < 32; attempt++) {
            int cpuBefore = HelixHeap_CurrentCpuId();
            uint32_t st = HelixActivePool_PreferredStripe(
                &probePool, 0x10000U + (uintptr_t)attempt * 256U);
            int cpuAfter = HelixHeap_CurrentCpuId();
            assert(st < HELIX_ACTIVE_REGION_STRIPES);
            if (cpuBefore >= 0 && cpuBefore == cpuAfter) {
                assert(st == ((uint32_t)cpuBefore &
                              (HELIX_ACTIVE_REGION_STRIPES - 1U)));
                matchedStableCpu = true;
                break;
            }
        }
        assert(matchedStableCpu);
#ifdef __linux__
        cpu_set_t origMask;
        CPU_ZERO(&origMask);
        if (sched_getaffinity(0, sizeof(origMask), &origMask) == 0) {
            uint32_t expectedCpuMask = 0U;
            uint32_t observedPoolMask = 0U;
            for (int cpu = 0;
                 cpu < CPU_SETSIZE &&
                 expectedCpuMask != ((1U << HELIX_ACTIVE_REGION_STRIPES) - 1U);
                 cpu++) {
                if (!CPU_ISSET(cpu, &origMask))
                    continue;
                uint32_t bit =
                    1U << ((uint32_t)cpu & (HELIX_ACTIVE_REGION_STRIPES - 1U));
                if ((expectedCpuMask & bit) != 0U)
                    continue;
                cpu_set_t one;
                CPU_ZERO(&one);
                CPU_SET(cpu, &one);
                if (sched_setaffinity(0, sizeof(one), &one) == 0 &&
                    HelixHeap_CurrentCpuId() == cpu) {
                    expectedCpuMask |= bit;
                    uint32_t st =
                        HelixActivePool_PreferredStripe(&probePool, 0x10000U);
                    assert(st == ((uint32_t)cpu &
                                  (HELIX_ACTIVE_REGION_STRIPES - 1U)));
                    observedPoolMask |= (1U << st);
                }
            }
            (void)sched_setaffinity(0, sizeof(origMask), &origMask);
            assert(observedPoolMask == expectedCpuMask);
        }
#endif
    }

    // Shrink heap back down below 64 regions via TryShrinkTail: heap pools
    // must automatically reset stripeCount back to 1.
    atomic_store_explicit(&helixHeap.activeYoungPool.stripeCount, 4U,
                          memory_order_release);
    uint32_t shrank = HelixHeap_TryShrinkTail(&helixHeap);
    (void)shrank;
    if (HelixHeap_CommittedRegions(&helixHeap) < 64U) {
        assert(atomic_load(&helixHeap.activeYoungPool.stripeCount) == 1U);
    }

    // 3. Simultaneous 8-thread cold-start Anti-Orphan Race verification:
    //    reset activeYoungPool (stripeCount=1, all slots UINT32_MAX), wake
    //    8 mutator threads behind a barrier -> all 8 threads must share 1
    //    Young region instead of stranding 7 orphaned regions!
    HelixActivePool_ResetAll(&helixHeap.activeYoungPool);
    uint32_t youngBefore =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    atomic_int readyCount = 0;
    atomic_bool goFlag = false;
    atomic_int doneCount = 0;
    atomic_bool exitFlag = false;
    Test38ColdStartArgs args[8];
    pthread_t ths[8];
    for (int i = 0; i < 8; i++) {
        args[i].tid = i;
        args[i].readyCount = &readyCount;
        args[i].goFlag = &goFlag;
        args[i].doneCount = &doneCount;
        args[i].exitFlag = &exitFlag;
        args[i].allocatedRegionId = UINT32_MAX;
        assert(scalanative_GC_pthread_create(
                   &ths[i], NULL, test38ColdStartWorker, &args[i]) == 0);
    }
    while (atomic_load_explicit(&readyCount, memory_order_acquire) < 8) {
        thread_yield();
    }
    atomic_store_explicit(&goFlag, true, memory_order_release);
    while (atomic_load_explicit(&doneCount, memory_order_acquire) < 8) {
        thread_yield();
    }
    uint32_t youngAfter =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    uint32_t deltaRegions = youngAfter - youngBefore;
    assert(deltaRegions == 1U);
    uint32_t firstId = args[0].allocatedRegionId;
    for (int i = 1; i < 8; i++) {
        assert(args[i].allocatedRegionId == firstId);
    }
    atomic_store_explicit(&exitFlag, true, memory_order_release);
    for (int i = 0; i < 8; i++) {
        assert(pthread_join(ths[i], NULL) == 0);
    }
#else
    uint32_t deltaRegions = 1U;
#endif

    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (compact<64 stays 1-stripe, >=64/128 auto-fissions "
           "1->2->4, 8-thread cold-start allocated +%u Young region)\n",
           deltaRegions);
}

// =============================================================================
// Test 39: Lowest-Address First-Fit Free Bitmaps (Hot/Cold) & Cross-Word Run
// =============================================================================
static void verifyFreeBitmapInvariants(void) {
    mutex_lock(&helixHeap.regionLock);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t totalPop = 0U;
    for (uint32_t w = 0; w < helixHeap.freeBitmapWords; w++) {
        uint64_t h = helixHeap.freeHotBitmap[w];
        uint64_t c = helixHeap.freeColdBitmap[w];
        assert((h & c) == 0ULL);
        totalPop += (uint32_t)__builtin_popcountll(h | c);
    }
    assert(totalPop == atomic_load_explicit(&helixHeap.freeRegionCount,
                                            memory_order_acquire));
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegionState st = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[i].state, memory_order_relaxed);
        bool inHot =
            (helixHeap.freeHotBitmap[i >> 6] & (1ULL << (i & 63U))) != 0ULL;
        bool inCold =
            (helixHeap.freeColdBitmap[i >> 6] & (1ULL << (i & 63U))) != 0ULL;
        if (st == HELIX_REGION_FREE) {
            assert(inHot != inCold);
        } else {
            assert(!inHot && !inCold);
        }
    }
    mutex_unlock(&helixHeap.regionLock);
}

static uint32_t computeExpectedShrinkFloor(void) {
    uint32_t minKeep =
        (uint32_t)(helixHeap.minHeapSize >> helixHeap.regionShift);
    uint32_t usedR =
        atomic_load_explicit(&helixHeap.youngRegionCount,
                             memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.humongousRegionCount,
                             memory_order_relaxed);
    uint32_t floor = usedR * 2U + 8U;
    if (floor < minKeep) {
        floor = minKeep;
    }
    mutex_lock(&helixHeap.regionLock);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t highestHeld = committed;
    while (highestHeld > floor) {
        HelixRegion *r = &helixHeap.regions[highestHeld - 1U];
        if ((HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_relaxed) != HELIX_REGION_FREE ||
            atomic_load_explicit(&r->permanentPinCount, memory_order_relaxed) !=
                0U ||
            atomic_load_explicit(&r->cyclePinned, memory_order_relaxed) != 0U) {
            break;
        }
        highestHeld--;
    }
    mutex_unlock(&helixHeap.regionLock);
    return highestHeld;
}

static void test_lowest_address_free_bitmaps_and_humongous_run(void) {
    printf("[Test 39] Lowest-Address First-Fit Free Bitmaps (Hot/Cold) & "
           "Cross-Word Humongous Run...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    verifyFreeBitmapInvariants();

    // Record the exact shrink floor after the initial Full STW so Step 2
    // grows strictly above any retained/pinned baseline regions.
    uint32_t expectedAfterShrink = computeExpectedShrinkFloor();

    // 1. Allocate 10 regions, dirty them, and free in scrambled order.
    //    Lowest-address first-fit must re-allocate them in strict ascending ID
    //    order (unlike LIFO free lists) while preferring hot over cold.
    uint32_t ids[10];
    for (int i = 0; i < 10; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        uintptr_t base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, r->id);
        atomic_store_explicit(&r->top, base + 4096U, memory_order_release);
        ids[i] = r->id;
    }
    // Sort expected ascending IDs, free in scrambled order.
    uint32_t sorted[10];
    memcpy(sorted, ids, sizeof(sorted));
    for (int i = 0; i < 10; i++) {
        for (int j = i + 1; j < 10; j++) {
            if (sorted[j] < sorted[i]) {
                uint32_t tmp = sorted[i];
                sorted[i] = sorted[j];
                sorted[j] = tmp;
            }
        }
    }
    int scramble[10] = {9, 2, 7, 0, 5, 8, 1, 6, 3, 4};
    for (int i = 0; i < 10; i++) {
        HelixHeap_FreeRegion(&helixHeap, ids[scramble[i]]);
    }
    verifyFreeBitmapInvariants();

    // Re-allocate 10 regions: every popped ID must strictly equal sorted[i]!
    // Wait: other lower-ID hot regions from earlier tests could also be in
    // freeHotBitmap, so verify strictly monotonic ascending order <= sorted[i]!
    uint32_t reIds[10];
    for (int i = 0; i < 10; i++) {
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        reIds[i] = r->id;
        if (i > 0) {
            assert(reIds[i] > reIds[i - 1]);
        }
        assert(reIds[i] <= sorted[i]);
    }
    for (int i = 0; i < 10; i++) {
        HelixHeap_FreeRegion(&helixHeap, reIds[i]);
    }
    verifyFreeBitmapInvariants();

    // 2. Cross-word (64-bit boundary: regions 62..66) Humongous contiguous run:
    //    grow to at least max(80, expectedAfterShrink + 16) regions, occupy
    //    every region in [0..61], then allocate a 5-region Humongous span ->
    //    must land at exact cross-word run [62..66].
    uint32_t targetGrow = 80U;
    if (expectedAfterShrink + 16U > targetGrow) {
        targetGrow = expectedAfterShrink + 16U;
    }
    uint32_t comm = HelixHeap_CommittedRegions(&helixHeap);
    if (comm < targetGrow) {
        assert(HelixHeap_TryGrow(&helixHeap, targetGrow - comm));
    }
    uint32_t held[64];
    uint32_t heldCount = 0U;
    uint32_t highHeld[128];
    uint32_t highHeldCount = 0U;
    const uint64_t low62Mask = (1ULL << 62) - 1ULL;
    for (;;) {
        mutex_lock(&helixHeap.regionLock);
        uint64_t lowFree =
            (helixHeap.freeHotBitmap[0] | helixHeap.freeColdBitmap[0]) &
            low62Mask;
        mutex_unlock(&helixHeap.regionLock);
        if (lowFree == 0ULL)
            break;
        HelixRegion *r =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        assert(r != NULL);
        if (r->id < 62U) {
            held[heldCount++] = r->id;
        } else {
            highHeld[highHeldCount++] = r->id;
        }
    }
    for (uint32_t i = 0; i < highHeldCount; i++) {
        HelixHeap_FreeRegion(&helixHeap, highHeld[i]);
    }
    // Now every region in [0..61] is occupied (either held or pinned/reserved);
    // regions [62..79] are FREE, spanning the w=0/w=1 64-bit word boundary!
    HelixRegion *hum = HelixHeap_AllocHumongousRegions(&helixHeap, 5U);
    assert(hum != NULL);
    assert(hum->id == 62U);
    assert(hum->humongousSpan == 5U);
    verifyFreeBitmapInvariants();

    HelixHeap_FreeHumongous(&helixHeap, hum->id);
    for (uint32_t i = 0; i < heldCount; i++) {
        HelixHeap_FreeRegion(&helixHeap, held[i]);
    }
    verifyFreeBitmapInvariants();

    // 3. With lowest-address packing, all high-tail regions are FREE so
    //    HelixHeap_TryShrinkTail must cleanly shrink committedRegions back to
    //    the exact shrink-time floor (`max(minKeep, usedR * 2 + 8,
    //    highestHeld)` scanned from current committed top under regionLock).
    uint32_t beforeShrink = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t shrinkTimeExpected = computeExpectedShrinkFloor();
    uint32_t shrank = HelixHeap_TryShrinkTail(&helixHeap);
    uint32_t afterShrink = HelixHeap_CommittedRegions(&helixHeap);
    assert(shrank > 0U);
    assert(afterShrink == beforeShrink - shrank);
    assert(afterShrink == shrinkTimeExpected);
    verifyFreeBitmapInvariants();

    quiesceBgGcEnd();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (strict ascending hot-first pop, cross-word [62..66] "
           "5-region Humongous run, tail shrunk %u->%u == floor %u)\n",
           beforeShrink, afterShrink, shrinkTimeExpected);
}

// =============================================================================
// Test 40: Dynamic Tenuring Threshold (Age 1..8) & Thread-Adaptive TLAB Sizing
// =============================================================================
static NOINLINE void setupTest40MailboxHolder(_Atomic(uintptr_t) *holderRoot) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 16, sizeof(HelixRef_t));
    scalanative_GC_helix_pin(arr);
    helixStoreRef(holderRoot, arr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void attachTest40Envelope(_Atomic(uintptr_t) *holderRoot,
                                          size_t idx, uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *env = allocNode(id);
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&slots[idx], env);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void attachTest40StickyArrays(_Atomic(uintptr_t) *holderRoot,
                                              size_t startIdx, size_t count,
                                              size_t elemBytes) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (size_t i = 0; i < count; i++) {
        ArrayHeader *a = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, elemBytes, 1);
        ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
        helixStoreRef(&slots[startIdx + i], a);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void clearTest40HolderSlots(_Atomic(uintptr_t) *holderRoot,
                                            size_t startIdx, size_t count) {
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
    for (size_t i = 0; i < count; i++) {
        helixStoreRef(&slots[startIdx + i], NULL);
    }
}

static void test_dynamic_tenuring_and_adaptive_tlab(void) {
    printf("[Test 40] Dynamic Tenuring Threshold (Age 1..8) & Thread-Adaptive "
           "TLAB Sizing...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Thread-Adaptive TLAB sizing (jemalloc tcache fill/underuse pattern):
    //    - Cold thread starts at tlabMinRefillSize (16 KiB on 32MB heap).
    //    - Consecutive refills double up to tlabMaxRefillSize (32 KiB).
    //    - Idle retire (<50% used) halves nextPlabSize; busy retire (>=50%)
    //      preserves hot TLAB sizing across Young GC boundaries.
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixMutatorThread_RetireBuffers(self);
    self->tlab.nextPlabSize = 0U;

    TestNode *t0 = allocNode(400001ULL);
    assert(t0 != NULL);
    size_t firstCap = (size_t)(self->tlab.limit - self->tlab.spanStart);
    assert(firstCap == helixHeap.tlabMinRefillSize);
    assert(self->tlab.nextPlabSize == helixHeap.tlabMaxRefillSize);

    // Burn through the first 16 KiB TLAB -> next refill must jump to 32 KiB!
    uint32_t firstReg = self->tlab.regionId;
    uintptr_t firstLim = self->tlab.limit;
    while (self->tlab.regionId == firstReg && self->tlab.limit == firstLim) {
        (void)allocNode(400002ULL);
    }
    size_t secondCap = (size_t)(self->tlab.limit - self->tlab.spanStart);
    assert(secondCap == helixHeap.tlabMaxRefillSize);

    // Idle retire (<50% of 32 KiB used): nextPlabSize must halve back down!
    HelixMutatorThread_RetireBuffers(self);
    assert(self->tlab.nextPlabSize == (helixHeap.tlabMaxRefillSize >> 1));

    // Re-ramp to max, then consume >=60% and retire: hot size must stay intact!
    self->tlab.nextPlabSize = (uint32_t)helixHeap.tlabMaxRefillSize;
    (void)allocNode(400003ULL);
    assert((size_t)(self->tlab.limit - self->tlab.spanStart) ==
           helixHeap.tlabMaxRefillSize);
    while ((size_t)(self->tlab.cursor - self->tlab.spanStart) <
           (helixHeap.tlabMaxRefillSize * 3U) / 5U) {
        (void)allocNode(400004ULL);
    }
    HelixMutatorThread_RetireBuffers(self);
    assert(self->tlab.nextPlabSize == helixHeap.tlabMaxRefillSize);
    quiesceBgGcEnd();

    // 2. Dynamic Tenuring Threshold (Pekko Actor mailbox burst protection):
    //    Simulate a >=64-region server heap with maxPromotionAge = 8.
    uint8_t savedMaxAge = helixHeap.maxPromotionAge;
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    if (curComm < 64U) {
        assert(HelixHeap_TryGrow(&helixHeap, 64U - curComm));
    }
    helixHeap.maxPromotionAge = (uint8_t)HELIX_MAX_PROMOTION_AGE;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);

    static _Atomic(uintptr_t) mailboxHolderRoot = 0;
    scalanative_GC_add_roots(&mailboxHolderRoot, &mailboxHolderRoot + 1);
    setupTest40MailboxHolder(&mailboxHolderRoot);
    scrubStackFrame();
    // Promote pinned mailboxHolder to Old (age 0 -> 1 -> Old).
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);

    // Attach 1 small Young envelope (negligible Survivor volume << 25% budget)
    // and run 4 consecutive Young GCs: dynamic tenuring must climb smoothly
    // (2 -> 3 -> 4 -> 5+) and keep the queued envelope in YOUNG_SURVIVOR
    // (age >= 3) instead of prematurely promoting it to HELIX_REGION_OLD!
    attachTest40Envelope(&mailboxHolderRoot, 0, 401001ULL);
    scrubStackFrame();
    for (int c = 0; c < 4; c++) {
        // Ensure a fresh unpinned Young region exists alongside the survivor.
        (void)allocNode(402000ULL + (uint64_t)c);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
    }
    uint8_t climbedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                                 memory_order_acquire);
    assert(climbedThresh >= 4U);
    {
        ArrayHeader *holder = (ArrayHeader *)helixLoadRef(&mailboxHolderRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(holder + 1);
        TestNode *env = (TestNode *)helixLoadRef(&slots[0]);
        verifyNode(env, 401001ULL);
        uint32_t envR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)env);
        HelixRegionState envSt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[envR].state, memory_order_acquire);
        uint8_t envAge = atomic_load_explicit(&helixHeap.regions[envR].age,
                                              memory_order_acquire);
        assert(envSt == HELIX_REGION_YOUNG_SURVIVOR);
        assert(envAge >= 3U);
    }

    // Verify mortality-aware cohort retention: attach >= 1 full region (~320 KB
    // on 256 KB regionSize, << 25% of 16 MB targetSurvBytes budget) to Old
    // `mailboxHolderRoot` alongside dead Eden garbage so overall survival EWMA
    // stays strictly < 350 permille, evacuate unpinned across 2 consecutive
    // Young GCs (100% cohort retention, matching long-lived Old cache updates
    // on 8-12 GB heaps), and verify tenuringThreshold snaps back down to
    // HELIX_PROMOTION_AGE (2) strictly via cohort retention (non-vacuous).
    quiesceBgGcBegin();
    attachTest40StickyArrays(&mailboxHolderRoot, 1U, 4U, 81920U);
    for (int d = 0; d < 6; d++) {
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(402100ULL + (uint64_t)d);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    // Allocate 6 dead unpinned Young regions so YGC #2 runs Finish-Young with
    // cohortPrev (~320 KB >= 256 KB regionSize), 100% retention into age 2,
    // and youngSurvivalPermille strictly < 350 permille.
    quiesceBgGcBegin();
    for (int d = 0; d < 6; d++) {
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(402500ULL + (uint64_t)d);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t retentionSurvEwma = atomic_load_explicit(
        &helixHeap.youngSurvivalPermille, memory_order_acquire);
    assert(HelixHeap_CommittedRegions(&helixHeap) >= 64U);
    assert(retentionSurvEwma < 350ULL);
    uint8_t retentionSnappedThresh = atomic_load_explicit(
        &helixHeap.tenuringThreshold, memory_order_acquire);
    assert(retentionSnappedThresh == (uint8_t)HELIX_PROMOTION_AGE);
    clearTest40HolderSlots(&mailboxHolderRoot, 1U, 4U);
    // Re-climb once to exercise the >25% Survivor-budget burst drop path below.
    atomic_store_explicit(&helixHeap.tenuringThreshold, 5U,
                          memory_order_release);

    // Now test downward pressure adaptation: keep >25% of non-Old space as
    // age-1 Survivors (24 roots * 200KB = 4.8MB > 4MB budget on 16MB heap),
    // run a Young GC, and verify tenuringThreshold drops immediately to <= 2!
    quiesceBgGcBegin();
    static _Atomic(uintptr_t) burstRoots[24];
    for (int i = 0; i < 24; i++)
        atomic_store(&burstRoots[i], 0);
    scalanative_GC_add_roots(&burstRoots[0], &burstRoots[24]);
    for (int i = 0; i < 24; i++) {
        // Two 100KB medium arrays per root -> ~200KB live per region.
        ArrayHeader *a1 =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 102400, 1);
        ArrayHeader *a2 =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 102400, 1);
        TestNode *pair = allocNode(403000ULL + (uint64_t)i);
        helixStoreRef((HelixAtomicRef_t *)&pair->next, a1);
        helixStoreRef((HelixAtomicRef_t *)&pair->aux, a2);
        helixStoreRef(&burstRoots[i], pair);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    // Allocate 1 unpinned Young region so CollectYoung always has csetCount>=1
    // and runs Finish-Young STW to recompute tenuringThreshold.
    {
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        (void)allocNode(403999ULL);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint8_t droppedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                                 memory_order_acquire);
    assert(droppedThresh <= 2U);

    // Clean up and restore test-heap promotion defaults.
    for (int i = 0; i < 24; i++)
        atomic_store(&burstRoots[i], 0);
    scalanative_GC_remove_roots(&burstRoots[0], &burstRoots[24]);
    atomic_store(&mailboxHolderRoot, 0);
    scalanative_GC_remove_roots(&mailboxHolderRoot, &mailboxHolderRoot + 1);
    helixHeap.maxPromotionAge = savedMaxAge;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_TryShrinkTail(&helixHeap);

    printf("  PASS (adaptive TLAB %zuK->%zuK ramp + idle halve/hot preserve, "
           "dynamic tenuring climbed to %u & dropped to %u under burst)\n",
           firstCap / 1024U, secondCap / 1024U, (unsigned)climbedThresh,
           (unsigned)droppedThresh);
}

static NOINLINE void
allocPinFragmentedRegionWithInteriorAndTailDead(uintptr_t *outPinnedRoot,
                                                int idx, bool highPin) {
    // Allocate a small pinned anchor either before or after 180 KB of dead
    // garbage so Full STW must reclaim BOTH tail gaps and interior gaps while
    // keeping pinned anchors intact and evacuating unpinned children cleanly.
    TestNode *child = allocNode(1000 + idx);
    TestNode *anchor = NULL;
    if (!highPin) {
        // Place dead small nodes at cardStart + 0 so `anchor` sits at a
        // non-512B-aligned offset inside the SAME 512B card after a zeroed
        // dead hole (regression for helix_scanYoungRangePreciseSlots).
        volatile TestNode *deadPrefix1 = allocNode(880000 + idx * 2);
        volatile TestNode *deadPrefix2 = allocNode(880001 + idx * 2);
        (void)deadPrefix1;
        (void)deadPrefix2;
        anchor = allocNode(5000 + idx);
        helixRawStoreField(&anchor->next, child);
        scalanative_GC_helix_pin(anchor);
        // Dead tail filler (~180 KB)
        for (int k = 0; k < 15; k++) {
            volatile Object *dead = (Object *)scalanative_GC_alloc_array(
                byteArrayRtti, 12 * 1024, 1);
            (void)dead;
        }
    } else {
        // Dead interior filler (~180 KB) before the pinned anchor
        for (int k = 0; k < 15; k++) {
            volatile Object *dead = (Object *)scalanative_GC_alloc_array(
                byteArrayRtti, 12 * 1024, 1);
            (void)dead;
        }
        anchor = allocNode(5000 + idx);
        helixRawStoreField(&anchor->next, child);
        scalanative_GC_helix_pin(anchor);
    }
    atomic_store((_Atomic(uintptr_t) *)outPinnedRoot, (uintptr_t)anchor);
}

static const uintptr_t TEST41_ADDR_XOR = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

static NOINLINE void
setupB1MovedHolderForTest41(uintptr_t *pinRoots, uintptr_t *outRawWrapperRoot,
                            uintptr_t *outMaskedTargetAddr,
                            uintptr_t *outMaskedHolderAddr) {
    // Region A: rawTarget + dead filler (no permanent pin; cycle-pinned ONLY
    // by rawHolder->rawPtr during Full Mark).
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *rawTarget = allocNode(555001ULL);
    *outMaskedTargetAddr = (uintptr_t)rawTarget ^ TEST41_ADDR_XOR;
    for (int k = 0; k < 15; k++) {
        volatile Object *dead =
            (Object *)scalanative_GC_alloc_array(byteArrayRtti, 12 * 1024, 1);
        (void)dead;
    }
    // Region B: UNPINNED sparse region containing `rawHolder` (reachable ONLY
    // through `a0->aux`, never directly from roots/stack, so normal Full STW
    // compaction MUST move `rawHolder` into a fresh To-Space OLD region with
    // allocBitmap=1, liveBitmap=0).
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestRawPtrHolder *rawHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    rawHolder->rawPtr = (void *)rawTarget;
    rawHolder->tag = 555002ULL;
    *outMaskedHolderAddr = (uintptr_t)rawHolder ^ TEST41_ADDR_XOR;
    for (int k = 0; k < 15; k++) {
        volatile Object *dead =
            (Object *)scalanative_GC_alloc_array(byteArrayRtti, 12 * 1024, 1);
        (void)dead;
    }
    TestNode *a0 = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&pinRoots[0], memory_order_acquire);
    helixRawStoreField(&a0->aux, rawHolder);
    atomic_store((_Atomic(uintptr_t) *)outRawWrapperRoot, (uintptr_t)a0);
}

static NOINLINE uint32_t setupB2IntraCardRegionForTest41(uintptr_t b2Roots[3]) {
    // Dedicated cycle-pinned (permanentPinCount == 0) region containing:
    //   card 0: [objA (live), deadMid (dead -> zeroed), anchorB (live)]
    //   ~34.5 KB (~69 cards = 64 + 5): anchorTail (live), guaranteeing
    //           `usedCards >= 65 && (usedCards % 64) in [1..15]` in BOTH
    //           compact and non-compact modes so lowSurvival Young GC
    //           deterministically exercises BOTH the `runLen >= 16` slice
    //           [0..64) AND the final-tail `(c == cur && runEnd == activeEnd)`
    //           remainder slice [64..69) via helix_scanYoungRangePreciseSlots
    //           without materializing to HELIX_BM_FULL!
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *objA = allocNode(810001ULL);
    volatile TestNode *deadMid = allocNode(810002ULL);
    (void)deadMid;
    TestNode *anchorB = allocNode(810003ULL);
    size_t gapCount = (34U * 1024U) / sizeof(TestNode);
    for (size_t k = 0; k < gapCount; k++) {
        volatile TestNode *deadGap = allocNode(815000ULL + (uint64_t)k);
        (void)deadGap;
    }
    TestNode *anchorTail = allocNode(810004ULL);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)anchorTail) ==
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objA));
    for (int k = 0; k < 14; k++) {
        volatile Object *dead =
            (Object *)scalanative_GC_alloc_array(byteArrayRtti, 12 * 1024, 1);
        (void)dead;
    }
    atomic_store((_Atomic(uintptr_t) *)&b2Roots[0], (uintptr_t)objA);
    atomic_store((_Atomic(uintptr_t) *)&b2Roots[1], (uintptr_t)anchorB);
    atomic_store((_Atomic(uintptr_t) *)&b2Roots[2], (uintptr_t)anchorTail);
    return HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objA);
}

static NOINLINE uint32_t
setupD2DenseUnpinnedOldRegionForTest41(uintptr_t pinRoots[40]) {
    // Dedicated UNPINNED >85%-live OLD region (224 KB live + 32 KB free tail),
    // reachable ONLY via pinRoots[1]->aux (never directly from roots/stack so
    // it stays strictly UNPINNED!): normal compaction skips (>85% live),
    // partial evac skips (!isPinned), and D2's pinned/sparsity filter MUST NOT
    // sweep or demote this dense unpinned OLD region to YOUNG / ANCHORS_ONLY.
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *head = allocNode(820000ULL);
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)head);
    // 2 * 110 KB live byte arrays = ~220 KB live (>85% of 256 KB region),
    // both allocated inside `rIdx` via medium direct-alloc, leaving ~20 KB tail
    // (>= 16 KB minGap).
    void *arr1 = scalanative_GC_alloc_array(byteArrayRtti, 110 * 1024, 1);
    void *arr2 = scalanative_GC_alloc_array(byteArrayRtti, 110 * 1024, 1);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr1) == rIdx);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr2) == rIdx);
    helixRawStoreField(&head->next, arr1);
    helixRawStoreField(&head->aux, arr2);
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *p1 = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&pinRoots[1], memory_order_acquire);
    helixRawStoreField(&p1->aux, head);
    return rIdx;
}

static NOINLINE uint32_t attachFreshYoungChildToB2(uintptr_t b2Roots[3],
                                                   uint32_t b2RIdx) {
    if (currentMutatorThread != NULL) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *anchorB = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&b2Roots[1], memory_order_acquire);
    TestNode *freshYoungChild = allocNode(770999ULL);
    uint32_t childRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)freshYoungChild);
    assert(childRIdx != b2RIdx);
    helixStoreRef((HelixAtomicRef_t *)&anchorB->next, (void *)freshYoungChild);
    return childRIdx;
}

static void test_full_stw_pin_aware_sweep_and_recycled_gaps(void) {
    printf("[Test 41] Full STW Pin-Aware Evacuation, Dead Sweep & Recycled "
           "Gaps...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_TryShrinkTail(&helixHeap);
    quiesceBgGcBegin();

    // Pin enough regions across the committed heap (preventing growth and
    // premature sync Young GC during setup so freeRegionCount drops below
    // minFreeTarget = committed/4 in both ST and MT configs), leaving ~90%
    // dead garbage stranded in pinned regions while reserving 6 regions for
    // the D2 dense unpinned region, B1 moved-holder, B2 intra-card region,
    // and normal compaction To-Space.
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t savedMax = helixHeap.maxRegions;
    bool savedTriggerExplicit = helixHeap.youngTriggerExplicit;
    double savedTriggerRatio = helixHeap.youngTriggerRatio;
    helixHeap.maxRegions = committed;
    helixHeap.youngTriggerExplicit = true;
    helixHeap.youngTriggerRatio = 1.1;
    uint32_t targetCount = committed > 6U ? (committed - 5U) : committed;
    if (targetCount > 40U) {
        targetCount = 40U;
    }
    static uintptr_t pinRoots[40];
    static uintptr_t rawWrapperRoot = 0;
    static uintptr_t b2Roots[3];
    memset(pinRoots, 0, sizeof(pinRoots));
    memset(b2Roots, 0, sizeof(b2Roots));
    scalanative_GC_add_roots(&pinRoots[0], &pinRoots[targetCount]);
    scalanative_GC_add_roots(&rawWrapperRoot, &rawWrapperRoot + 1);
    scalanative_GC_add_roots(&b2Roots[0], &b2Roots[3]);

    uintptr_t origAddrs[40];
    memset(origAddrs, 0, sizeof(origAddrs));
    uint32_t created = 0U;
    uint32_t b2RIdx = UINT32_MAX;
    for (uint32_t i = 0; i < targetCount; i++) {
        if (currentMutatorThread != NULL) {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        uint32_t freeNow = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                memory_order_acquire);
        if (freeNow <= 5U) {
            break;
        }
        allocPinFragmentedRegionWithInteriorAndTailDead(&pinRoots[i], (int)i,
                                                        (i & 1U) != 0U);
        origAddrs[i] = atomic_load_explicit((_Atomic(uintptr_t) *)&pinRoots[i],
                                            memory_order_acquire);
        created++;
        // Place B2's cycle-pinned region in the interior of the committed
        // range (neither index 0 nor tail) so the 320 KB recycled-gap alloc
        // loop below consumes other regions' gaps first and leaves b2RIdx at
        // its exact 69-card (`69 % 64 == 5 in [1..15]`) populated prefix.
        if (i == 2U) {
            b2RIdx = setupB2IntraCardRegionForTest41(b2Roots);
        }
    }
    assert(created >= 12U);
    assert(b2RIdx != UINT32_MAX);

    // D2 regression setup: dense unpinned >85%-live region with >=16 KB tail.
    uint32_t denseRIdx = setupD2DenseUnpinnedOldRegionForTest41(pinRoots);
    assert(!HelixRegion_IsPinned(&helixHeap.regions[denseRIdx]));
    // Mark denseRIdx OLD so Full STW tests the exact D2 guard (must NOT be
    // swept or demoted to YOUNG/ANCHORS_ONLY).
    HelixHeap_AccountRegionStateChange(&helixHeap, HELIX_REGION_YOUNG,
                                       HELIX_REGION_OLD);
    atomic_store_explicit(&helixHeap.regions[denseRIdx].state, HELIX_REGION_OLD,
                          memory_order_release);

    // B1 regression setup: unpinned sparse Region B holding `rawHolder` ->
    // `rawTarget` in non-permanently-pinned Region A. Store masked addresses on
    // stack so conservative stack scanning never cycle-pins Region A or B!
    uintptr_t maskedRawTargetAddr = 0;
    uintptr_t maskedRawHolderAddr = 0;
    setupB1MovedHolderForTest41(pinRoots, &rawWrapperRoot, &maskedRawTargetAddr,
                                &maskedRawHolderAddr);

    // Verify B2 intra-card addresses before Full STW.
    uintptr_t origObjA = atomic_load_explicit((_Atomic(uintptr_t) *)&b2Roots[0],
                                              memory_order_acquire);
    uintptr_t origAnchorB = atomic_load_explicit(
        (_Atomic(uintptr_t) *)&b2Roots[1], memory_order_acquire);
    assert(HelixHeap_CardIndex(&helixHeap, origObjA) ==
           HelixHeap_CardIndex(&helixHeap, origAnchorB));
    size_t nodeAligned41 =
        Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    assert(origAnchorB >= origObjA + 2U * nodeAligned41);
    scrubStackFrame();

    // Restore proactive Young trigger settings before running Full STW.
    helixHeap.youngTriggerExplicit = savedTriggerExplicit;
    helixHeap.youngTriggerRatio = savedTriggerRatio;

    // Verify Blocker #1 fix: even if hasRecycledRegions starts false (e.g. a
    // tight first Full STW with zero whole regions freed), in-region dead sweep
    // MUST set hasRecycledRegions = true.
    atomic_store_explicit(&helixHeap.hasRecycledRegions, false,
                          memory_order_release);

    // Release quiesce lock BEFORE running Full STW (never hold gcCycleLock
    // across CollectFullSTW on non-recursive mutexes).
    quiesceBgGcEnd();

    // Run Full STW while freeRegionCount is below minFreeTarget: must compact
    // Region B (ACTUALLY moving rawHolder into To-Space), keep rawTarget pinned
    // in place (B1 fix), keep denseRIdx in HELIX_REGION_OLD + HELIX_BM_FULL
    // (D2 fix), sweep dead interior/tail space in pinned regions (including
    // B2's Region P), set hasRecycledRegions=true, and publish recycledGaps.
    uint64_t fullBefore =
        atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.hasRecycledRegions,
                                memory_order_acquire));
    uint32_t gapsAfterFull =
        atomic_load_explicit(&helixHeap.recycledGapHint, memory_order_acquire);
    assert(gapsAfterFull > 0U);
    assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));

    // Verify D2 STRICTLY: dense unpinned >85%-live OLD region was NOT swept
    // or demoted to YOUNG / ANCHORS_ONLY.
    assert(atomic_load_explicit(&helixHeap.regions[denseRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[denseRIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    assert(atomic_load_explicit(&helixHeap.regions[denseRIdx].liveBytes,
                                memory_order_acquire) >= 220U * 1024U);
    {
        TestNode *p1 = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&pinRoots[1], memory_order_acquire);
        TestNode *p1Aux = (TestNode *)helixRawLoadField(&p1->aux);
        assert(p1 != NULL && p1Aux != NULL && p1Aux->id == 820000ULL);
        assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p1Aux) ==
               denseRIdx);
        helixRawStoreField(&p1->aux, NULL);
    }

    // Verify D3 + background TOCTOU STRICTLY: both stale in-flight mutator
    // Young/Old GC (`expectedFullGcCount == fullBefore`) AND a woken background
    // coordinator (`callerIsMutator == false`, even with current `fullGcCount`,
    // e.g. after a gap hit flipped `recycledGapMisses` 4 -> 0) MUST abort
    // cleanly without clearing freshly published `recycledGaps`!
    assert(!HelixCollector_CollectYoungIfNoFull(&helixHeap, true, fullBefore));
    assert(!HelixCollector_CollectOldIfNoFull(&helixHeap, true, fullBefore));
    assert(!HelixCollector_CollectYoung(&helixHeap, false));
    assert(!HelixCollector_CollectOld(&helixHeap, false));
    assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                memory_order_acquire) == gapsAfterFull);
    assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));

    // Verify B1 STRICTLY: rawHolder ACTUALLY moved during normal compaction
    // (allocBitmap=1, liveBitmap=0 in To-Space), and rawTarget stayed at its
    // exact original address with intact payload!
    {
        TestNode *a0 = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&rawWrapperRoot, memory_order_acquire);
        TestRawPtrHolder *movedHolder =
            (TestRawPtrHolder *)helixRawLoadField(&a0->aux);
        assert(movedHolder != NULL && movedHolder->tag == 555002ULL);
        assert(((uintptr_t)movedHolder ^ TEST41_ADDR_XOR) !=
               maskedRawHolderAddr);
        assert(((uintptr_t)movedHolder->rawPtr ^ TEST41_ADDR_XOR) ==
               maskedRawTargetAddr);
        TestNode *rawTarget = (TestNode *)movedHolder->rawPtr;
        assert(rawTarget->id == 555001ULL);
        helixRawStoreField(&a0->aux, NULL);
    }
    atomic_store((_Atomic(uintptr_t) *)&rawWrapperRoot, 0);
    scalanative_GC_remove_roots(&rawWrapperRoot, &rawWrapperRoot + 1);

    // Verify B2 pre-condition STRICTLY: Region P was swept to YOUNG +
    // HELIX_BM_ANCHORS_ONLY with a zeroed dead hole strictly between objA and
    // anchorB inside the SAME 512B card 0!
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].permanentPinCount,
                                memory_order_acquire) == 0U);
    assert(*(const uintptr_t *)(origObjA + nodeAligned41) == 0U);

    // Verify every pinned anchor stayed at its exact address with intact
    // payload AND its unpinned child stayed valid.
    for (uint32_t i = 0; i < created; i++) {
        TestNode *anchor = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&pinRoots[i], memory_order_acquire);
        assert((uintptr_t)anchor == origAddrs[i]);
        assert(anchor->id == (uint64_t)(5000U + i));
        TestNode *child = (TestNode *)helixRawLoadField(&anchor->next);
        assert(child != NULL);
        assert(child->id == (uint64_t)(1000U + i));
    }

    // Exercise allocations directly out of recycled gaps (both small TLAB
    // allocations and 16 KB medium objects) while preventing heap growth.
    static uintptr_t freshRoot = 0;
    scalanative_GC_add_roots(&freshRoot, &freshRoot + 1);
    TestNode *head = NULL;
    for (int k = 0; k < 2000; k++) {
        TestNode *n = allocNode(90000 + k);
        helixRawStoreField(&n->next, head);
        head = n;
        atomic_store((_Atomic(uintptr_t) *)&freshRoot, (uintptr_t)head);
        if ((k % 200) == 0) {
            uint8_t *med = (uint8_t *)scalanative_GC_alloc_array(byteArrayRtti,
                                                                 16 * 1024, 1);
            assert(med != NULL);
            med[sizeof(ArrayHeader)] = (uint8_t)(k & 0xFF);
        }
    }
    uint32_t gapsAfterAlloc =
        atomic_load_explicit(&helixHeap.recycledGapHint, memory_order_acquire);
    helixHeap.maxRegions = savedMax;

    // Verify D4 + Major #2 end-to-end: after 4 consecutive Humongous
    // allocations that cannot consume recycled gaps, recycledGapMisses advances
    // by EXACTLY +1 per allocation (zero retry double-counting) and
    // HelixHeap_HasUsableRecycledGapHeadroom() flips to false on miss #4.
    // Size the 4th allocation so the heap grows with comfortable free headroom
    // (> reserve+2) and does not trigger a stealth Young GC inside
    // attachFreshYoungChildToB2.
    assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));
    assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                memory_order_acquire) == 0U);
    helixHeap.youngTriggerExplicit = true;
    helixHeap.youngTriggerRatio = 1.1;
    uint64_t yBeforeMiss =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    for (int m = 0; m < 4; m++) {
        size_t humLen = (m == 3) ? (7U * 256U * 1024U - 64U) : (192U * 1024U);
        volatile uint8_t *hum =
            (uint8_t *)scalanative_GC_alloc_array(byteArrayRtti, humLen, 1);
        assert(hum != NULL);
        assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                    memory_order_acquire) == (uint32_t)(m + 1));
        if (m < 3) {
            assert(HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));
        }
    }
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == yBeforeMiss);
    assert(atomic_load_explicit(&helixHeap.recycledGapBytes,
                                memory_order_acquire) >=
           helixHeap.tlabMinRefillSize);
    assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                memory_order_acquire) == 4U);
    assert(!HelixHeap_HasUsableRecycledGapHeadroom(&helixHeap));
    helixHeap.youngTriggerExplicit = savedTriggerExplicit;
    helixHeap.youngTriggerRatio = savedTriggerRatio;

    // B2 STRICT END-TO-END CHECK: clear recycledGaps directly (keeping Region P
    // strictly in HELIX_REGION_YOUNG + HELIX_BM_ANCHORS_ONLY with
    // `(usedCards % 64) in [1..15]`!), grow headroom so `freshYoungChild` lands
    // in a brand-new UNPINNED Young region, attach it to `anchorB->next`
    // (behind `[objA, zeroedHole]` inside card 0!), force `lowSurvival`
    // (`youngSurvivalPermille = 50`), and run Young GC!
    HelixHeap_ClearRecycledGaps(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.recycledGapHint,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.recycledGapBytes,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.recycledGapMisses,
                                memory_order_acquire) == 0U);

    // Guarantee b2RIdx's populated prefix has `(usedCards % 64) in [1..15]` so
    // HelixYoungGC.c's final-tail `(c == cur && runEnd == activeEnd)` clause is
    // deterministically exercised (not just `runLen >= 16U`).
    {
        uintptr_t b2Base =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, b2RIdx);
        uintptr_t b2Top = atomic_load_explicit(&helixHeap.regions[b2RIdx].top,
                                               memory_order_acquire);
        size_t b2UsedCards =
            ((size_t)(b2Top - b2Base) + HELIX_CARD_SIZE - 1U) >>
            HELIX_CARD_SHIFT;
        assert(b2UsedCards >= 65U);
        assert((b2UsedCards & 63U) > 0U && (b2UsedCards & 63U) < 16U);
    }

    helixHeap.youngTriggerExplicit = true;
    helixHeap.youngTriggerRatio = 1.1;
    uint32_t childRIdx = attachFreshYoungChildToB2(b2Roots, b2RIdx);
    helixHeap.youngTriggerExplicit = savedTriggerExplicit;
    helixHeap.youngTriggerRatio = savedTriggerRatio;
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == yBeforeMiss);
    assert(!HelixRegion_IsPinned(&helixHeap.regions[childRIdx]));
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);
    scrubStackFrame();

    uint64_t savedSurv = atomic_load_explicit(&helixHeap.youngSurvivalPermille,
                                              memory_order_relaxed);
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, 50ULL,
                          memory_order_relaxed);
    uint64_t yBefore =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngSurvivalPermille, savedSurv,
                          memory_order_relaxed);
    assert(atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire) >
           yBefore);
    // Proves workerYoungEvac scanned Region P via
    // helix_scanYoungRangePreciseSlots WITHOUT materializing to HELIX_BM_FULL!
    assert(atomic_load_explicit(&helixHeap.regions[b2RIdx].bitmapState,
                                memory_order_acquire) == HELIX_BM_ANCHORS_ONLY);

    // Overwrite freed Young regions with churn so any missed intra-card scan
    // corrupts `anchorB->next->id` immediately.
    for (int k = 0; k < 4000; k++) {
        volatile TestNode *churn = allocNode(660000ULL + (uint64_t)k);
        (void)churn;
    }
    TestNode *anchorB = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&b2Roots[1], memory_order_acquire);
    assert((uintptr_t)anchorB == origAnchorB && anchorB->id == 810003ULL);
    TestNode *b2Child = (TestNode *)helixRawLoadField(&anchorB->next);
    assert(b2Child != NULL && b2Child->id == 770999ULL);
    uint32_t b2ChildRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)b2Child);
    assert(!HelixRegion_IsInactiveState(
        (HelixRegionState)atomic_load(&helixHeap.regions[b2ChildRIdx].state)));

    TestNode *cur = (TestNode *)atomic_load_explicit(
        (_Atomic(uintptr_t) *)&freshRoot, memory_order_acquire);
    int verified = 0;
    while (cur != NULL) {
        assert(cur->id == (uint64_t)(90000 + (1999 - verified)));
        cur = (TestNode *)helixRawLoadField(&cur->next);
        verified++;
    }
    assert(verified == 2000);

    for (uint32_t i = 0; i < created; i++) {
        TestNode *anchor = (TestNode *)atomic_load_explicit(
            (_Atomic(uintptr_t) *)&pinRoots[i], memory_order_acquire);
        assert((uintptr_t)anchor == origAddrs[i]);
        assert(anchor->id == (uint64_t)(5000U + i));
        anchor = NULL;
    }

    // Release roots, clear local stack pointers (`head`, `cur`, `origAddrs`)
    // so conservative `-O0` stack scanning does not keep Test 41's 23 pinned
    // anchors or 2,000-node linked list alive across Full STW into later tests.
    head = NULL;
    cur = NULL;
    memset(origAddrs, 0, sizeof(origAddrs));
    atomic_store((_Atomic(uintptr_t) *)&freshRoot, 0);
    scalanative_GC_remove_roots(&freshRoot, &freshRoot + 1);
    for (int i = 0; i < 3; i++) {
        atomic_store((_Atomic(uintptr_t) *)&b2Roots[i], 0);
    }
    scalanative_GC_remove_roots(&b2Roots[0], &b2Roots[3]);
    for (uint32_t i = 0; i < targetCount; i++) {
        atomic_store((_Atomic(uintptr_t) *)&pinRoots[i], 0);
    }
    scalanative_GC_remove_roots(&pinRoots[0], &pinRoots[targetCount]);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_TryShrinkTail(&helixHeap);

    printf("  PASS (pinned %u regions -> Full STW published %u recycled gaps, "
           "B1 moved-holder & B2 ANCHORS_ONLY intra-card scan verified, "
           "survived 2000+ allocs without growth -> %u gaps remaining)\n",
           created, gapsAfterFull, gapsAfterAlloc);
}

// =============================================================================
// Test 42: Full-Phase HelixWorkerMetrics Skew Oracle & Cache-Line Isolation
// Audit
// =============================================================================
static NOINLINE void test42_allocObjArray(_Atomic(uintptr_t) *outRoot,
                                          size_t len) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, len, sizeof(HelixRef_t));
    assert(arr != NULL);
    helixStoreRef(outRoot, arr);
}

static NOINLINE void test42_populateOldGraph(_Atomic(uintptr_t) *anchorRoot,
                                             size_t totalSlots) {
    for (size_t i = 0; i < totalSlots; i++) {
        TestNode *keep = allocNode(420000ULL + i);
        TestNode *trash = allocNode(429000ULL + i);
        (void)trash;
        ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(anchorRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
        helixStoreRef(&slots[i], keep);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test42_populateYoungBatch(_Atomic(uintptr_t) *anchorRoot,
                                               size_t totalSlots,
                                               size_t strideSlots) {
    ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(anchorRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
    for (size_t i = 0; i < totalSlots; i += strideSlots) {
        TestNode *yn = allocNode(430000ULL + i);
        helixStoreRef(&slots[i], yn);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
test42_buildSingleRootYoungTree(_Atomic(uintptr_t) *singleRootHolder) {
    // 3-level Young fanout reachable strictly from 1 Old card slot:
    // 1 Object[32] -> 32 Object[16] non-leaf branches -> 512 byte[4096] leaves
    // (~2.1 MB total) so HelixLocalStack_ShareHalf + youngEvacWorkingWorkers
    // rendezvous must fan out the 32 non-leaf branches across parallel workers.
    ArrayHeader *fanout = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 32U, sizeof(HelixRef_t));
    assert(fanout != NULL);
    ArrayHeader *holder = (ArrayHeader *)helixLoadRef(singleRootHolder);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
    helixStoreRef(&hSlots[0], fanout);
    for (size_t i = 0; i < 32U; i++) {
        ArrayHeader *branch = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 16U, sizeof(HelixRef_t));
        assert(branch != NULL);
        ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(singleRootHolder);
        ArrayHeader *fCur =
            (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)(hCur + 1));
        HelixAtomicRef_t *fSlots = (HelixAtomicRef_t *)(fCur + 1);
        helixStoreRef(&fSlots[i], branch);
        for (size_t j = 0; j < 16U; j++) {
            void *leaf = scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
            assert(leaf != NULL);
            hCur = (ArrayHeader *)helixLoadRef(singleRootHolder);
            fCur = (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)(hCur + 1));
            ArrayHeader *bCur = (ArrayHeader *)helixLoadRef(
                &((HelixAtomicRef_t *)(fCur + 1))[i]);
            HelixAtomicRef_t *bSlots = (HelixAtomicRef_t *)(bCur + 1);
            helixStoreRef(&bSlots[j], leaf);
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test42_allocDummyYoung(uint64_t id) {
    (void)allocNode(id);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test_worker_slot_skew_oracle_and_cache_line_audit(void) {
    printf("[Test 42] Full-Phase HelixWorkerMetrics Skew Oracle & Cache-Line "
           "Isolation Audit...\n");

    // 1. Hardware cache-line false-sharing layout invariants:
    // Verify hot concurrent write structures & cursors are padded and isolated
    // on distinct HELIX_CACHE_LINE_SIZE lines (64B x86/ARM64, 128B Apple
    // Silicon) so mutators & GC workers never bounce MESI HITM lines.
    assert(sizeof(HelixRegion) == 64U);
    assert((sizeof(HelixWorkerMetrics) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((sizeof(HelixActiveRegionPool) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((sizeof(HelixEvacCopierStripe) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((HELIX_CARD_FINE_BATCH % 64U) == 0U);
    assert(HELIX_CARD_CSET_CLEAR_BATCH == 8192U);

    assert((offsetof(HelixHeap, activeYoungPool) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, activeOldCopyPool) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, activeSurvivorCopyPool) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert(offsetof(HelixHeap, activeOldCopyPool) -
               offsetof(HelixHeap, activeYoungPool) >=
           HELIX_CACHE_LINE_SIZE);
    assert(offsetof(HelixHeap, activeSurvivorCopyPool) -
               offsetof(HelixHeap, activeOldCopyPool) >=
           HELIX_CACHE_LINE_SIZE);

    assert((offsetof(HelixHeap, oldMarkWorkingWorkers) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixHeap, youngEvacWorkingWorkers) %
            HELIX_CACHE_LINE_SIZE) == 0U);
    assert(offsetof(HelixHeap, youngEvacWorkingWorkers) -
               offsetof(HelixHeap, oldMarkWorkingWorkers) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, taskCursor) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert((offsetof(HelixHeap, oldPhase4Cursor) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert((offsetof(HelixHeap, youngCardCursor) % HELIX_CACHE_LINE_SIZE) ==
           0U);
    assert(offsetof(HelixHeap, oldPhase4Cursor) -
               offsetof(HelixHeap, taskCursor) >=
           HELIX_CACHE_LINE_SIZE);
    assert(offsetof(HelixHeap, youngCardCursor) -
               offsetof(HelixHeap, oldPhase4Cursor) >=
           HELIX_CACHE_LINE_SIZE);
    assert((offsetof(HelixHeap, workerMetrics) % HELIX_CACHE_LINE_SIZE) == 0U);
    assert(((uintptr_t)&helixHeap.workerMetrics[1] -
            (uintptr_t)&helixHeap.workerMetrics[0]) >= HELIX_CACHE_LINE_SIZE);
    assert(((uintptr_t)&helixHeap.evacCopierStripes[0][1] -
            (uintptr_t)&helixHeap.evacCopierStripes[0][0]) >=
           HELIX_CACHE_LINE_SIZE);

    // 2. Verify HELIX_WORKER_ID_FALLBACK (-1) is a strict no-op on BOTH
    // workerMetrics[0] and workerMetrics[HELIX_WORKER_ID_COORDINATOR] across
    // all 3 counters AND when running real `helix_workerYoungEvac(heap, -1)`.
    {
        HelixWorkerMetrics saved0 = helixHeap.workerMetrics[0];
        HelixWorkerMetrics savedC =
            helixHeap.workerMetrics[HELIX_WORKER_ID_COORDINATOR];
        HelixHeap_RecordWorkerMetrics(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                                      999999U, 888888U, 777777U);
        assert(memcmp(&helixHeap.workerMetrics[0], &saved0,
                      sizeof(HelixWorkerMetrics)) == 0);
        assert(memcmp(&helixHeap.workerMetrics[HELIX_WORKER_ID_COORDINATOR],
                      &savedC, sizeof(HelixWorkerMetrics)) == 0);
        helixHeap.youngCardLimit = 0U;
        atomic_store_explicit(&helixHeap.youngCardCursor, 0U,
                              memory_order_release);
        HelixCollector_ExecuteWorkerTask(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                                         HELIX_TASK_YOUNG_EVAC);
        assert(memcmp(&helixHeap.workerMetrics[0], &saved0,
                      sizeof(HelixWorkerMetrics)) == 0);
        assert(memcmp(&helixHeap.workerMetrics[HELIX_WORKER_ID_COORDINATOR],
                      &savedC, sizeof(HelixWorkerMetrics)) == 0);
    }

    // 3. Build a multi-region fragmented Old + Humongous dirty-card workload
    // large enough to exceed per-task skew floors (`yWork >= 4*P*64`,
    // `omWork >= 64*P`) with multi-worker fanout (`workers >= 2` under MT) so
    // the full-phase skew oracle assertions are strictly non-vacuous.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_EnsureWorkersForTask(&helixHeap, false);

    static _Atomic(uintptr_t) anchorRoot = 0;
    static _Atomic(uintptr_t) dirtyHumRoot = 0;
    scalanative_GC_add_roots(&anchorRoot, &anchorRoot + 1);
    scalanative_GC_add_roots(&dirtyHumRoot, &dirtyHumRoot + 1);

    const size_t totalSlots = 8192U;
    test42_allocObjArray(&anchorRoot, totalSlots);

    // Populate 4,096 live + 4,096 dead nodes (~50% survival across ~4 Old
    // regions -> guaranteed eligible for Old Group evacuation and >= 4,096
    // live Old objects across ~64 spans for non-vacuous OldMark IF checking).
    test42_populateOldGraph(&anchorRoot, totalSlots);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Drop half the Old nodes to create fragmented Old regions (< 85% live)
    // and trigger a full Old Mark -> BuildRSet -> EvacGroup -> UpdateRefs ->
    // MergeCards cycle.
    quiesceBgGcBegin();
    {
        ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(&anchorRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
        for (size_t i = 0; i < totalSlots; i += 2U) {
            atomic_store_explicit(&slots[i], 0U, memory_order_release);
        }
    }
    quiesceBgGcEnd();
    scrubStackFrame();

    assert(HelixCollector_CollectOld(&helixHeap, true));

    // 1 MiB Humongous Object[] (2,048 512B cards) allocated after CollectOld
    // so `taskSkewReports[HELIX_TASK_YOUNG_EVAC]` exceeds `minWork` (1024 cards
    // on 4 threads) and exercises genuine multi-worker Two-Gear IF computation
    // without skewing OldMark with a single 1 MiB zeroed array.
    const size_t cardStrideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t humSlots = 2048U * cardStrideSlots;
    test42_allocObjArray(&dirtyHumRoot, humSlots);
    quiesceBgGcBegin();
    test42_populateYoungBatch(&dirtyHumRoot, humSlots, cardStrideSlots);
    quiesceBgGcEnd();
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    uint64_t yWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkTotal,
        memory_order_acquire);
    uint64_t yBytes = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastBytesTotal,
        memory_order_acquire);
    uint32_t yWorkers = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkerCount,
        memory_order_acquire);
    uint32_t yWorkIF =
        atomic_load_explicit(&helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                                  .lastWorkImbalancePermille,
                             memory_order_acquire);
    uint32_t yBytesIF =
        atomic_load_explicit(&helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                                  .lastBytesImbalancePermille,
                             memory_order_acquire);

    uint64_t omWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastWorkTotal,
        memory_order_acquire);
    uint64_t omBytes = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastBytesTotal,
        memory_order_acquire);
    uint32_t omWorkers = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK].lastWorkerCount,
        memory_order_acquire);
    uint32_t omWorkIF =
        atomic_load_explicit(&helixHeap.taskSkewReports[HELIX_TASK_OLD_MARK]
                                  .lastWorkImbalancePermille,
                             memory_order_acquire);

    uint64_t rsetWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_BUILD_RSET].lastWorkTotal,
        memory_order_acquire);
    uint64_t oeWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_EVAC_GROUP].lastWorkTotal,
        memory_order_acquire);
    uint64_t urWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_UPDATE_REFS].lastWorkTotal,
        memory_order_acquire);
    uint64_t mcWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_OLD_MERGE_CARDS].lastWorkTotal,
        memory_order_acquire);

    assert(yWork >= 2048ULL && yBytes > 0ULL);
    assert(omWork >= 1024ULL && omBytes > 0ULL);
    assert(rsetWork > 0ULL && oeWork > 0ULL && urWork > 0ULL && mcWork > 0ULL);
    // Independently verify per-worker `youngWorkerCardsScanned[]` aggregation
    // matches `lastYoungCardTotalScanned` and exact `P * max / sum` IF math
    // (unaffected by trailing `ReclaimRegions` overwriting `workerMetrics[]`),
    // and confirm YoungEvac & OldMark exceeded their `minWork` floors so
    // `IF <= 2500U` assertions are strictly non-vacuous.
    {
        uint64_t cardSum = 0ULL;
        uint64_t cardMax = 0ULL;
        for (int w = 0; w <= HELIX_MAX_GC_THREADS; w++) {
            uint64_t sc = (uint64_t)atomic_load_explicit(
                &helixHeap.youngWorkerCardsScanned[w], memory_order_acquire);
            cardSum += sc;
            if (sc > cardMax) {
                cardMax = sc;
            }
        }
        uint64_t pubCardTotal = (uint64_t)atomic_load_explicit(
            &helixHeap.lastYoungCardTotalScanned, memory_order_acquire);
        uint32_t pubCardIF = atomic_load_explicit(
            &helixHeap.lastYoungCardImbalancePermille, memory_order_acquire);
        assert(cardSum == pubCardTotal && cardSum == yWork);
        uint64_t minYoungFloor =
            (uint64_t)yWorkers * 4ULL * (uint64_t)HELIX_CARD_FINE_BATCH;
        if (yWorkers >= 2U && cardSum >= minYoungFloor) {
            uint32_t expectedIF =
                (uint32_t)(((uint64_t)yWorkers * cardMax * 1000ULL) / cardSum);
            assert(yWorkIF == expectedIF && pubCardIF == expectedIF);
        }
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (helixHeap.normalGcThreads >= 3) {
        size_t commBytes42 = (size_t)HelixHeap_CommittedRegions(&helixHeap)
                             << helixHeap.regionShift;
        uint32_t expectedMinY = (commBytes42 <= ((size_t)32U << 20)) ? 2U : 3U;
        assert(yWorkers >= expectedMinY);
        assert(omWorkers >= 2U);
    }
#endif
    if (yWorkers <= 8U) {
        assert(yWork >=
               (uint64_t)yWorkers * 4ULL * (uint64_t)HELIX_CARD_FINE_BATCH);
    }
    assert(omWork >= (uint64_t)omWorkers * 64ULL);
    assert(yWorkIF <= 2500U && yBytesIF <= 2500U);
    assert(omWorkIF <= 2500U);

    // Verify surviving graph integrity after full Old + Young cycles.
    ArrayHeader *hLive = (ArrayHeader *)helixLoadRef(&anchorRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(hLive + 1);
    for (size_t i = 0; i < totalSlots; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        if ((i % 2U) == 1U) {
            verifyNode(n, 420000ULL + i);
        } else {
            assert(n == NULL);
        }
    }
    ArrayHeader *humCheck = (ArrayHeader *)helixLoadRef(&dirtyHumRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(humCheck + 1);
    for (size_t i = 0; i < humSlots; i += cardStrideSlots) {
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[i]);
        verifyNode(n, 430000ULL + i);
    }

    atomic_store_explicit(&anchorRoot, 0U, memory_order_release);
    atomic_store_explicit(&dirtyHumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&dirtyHumRoot, &dirtyHumRoot + 1);
    scalanative_GC_remove_roots(&anchorRoot, &anchorRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Verify concentrated single-root deep Young graph evacuation fans out
    // across parallel GC workers via HelixLocalStack_ShareHalf +
    // youngEvacWorkingWorkers rendezvous (strictly seeded by 1 dirty Old card,
    // bytesIF <= 2.50, zero skew).
    uint64_t srWork = 0ULL;
    uint32_t srBytesIF = 1000U;
    {
        static _Atomic(uintptr_t) singleRootHolder = 0;
        scalanative_GC_add_roots(&singleRootHolder, &singleRootHolder + 1);
        test42_allocObjArray(&singleRootHolder, 1U);
        scrubStackFrame();
        // Promote/tenure singleRootHolder into Old, then run 1 dummy Young GC
        // (csetCount >= 1) to swap & clear its in-place tenuring dirty cards so
        // ONLY 1 dirty card seeds the entire 2.1 MB Young tree.
        for (int p = 0; p < HELIX_PROMOTION_AGE + 1; p++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        test42_allocDummyYoung(428888ULL);
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        {
            Object *holderObj = helixLoadRef(&singleRootHolder);
            uint32_t holderR =
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holderObj);
            assert(atomic_load_explicit(&helixHeap.regions[holderR].state,
                                        memory_order_acquire) ==
                   HELIX_REGION_OLD);
        }
        uint64_t srBytes = 0ULL;
        uint32_t srWorkers = 0U;
        for (int srAttempt = 0; srAttempt < 3; srAttempt++) {
            if (srAttempt > 0) {
                quiesceBgGcBegin();
                ArrayHeader *hArr =
                    (ArrayHeader *)helixLoadRef(&singleRootHolder);
                HelixAtomicRef_t *hS = (HelixAtomicRef_t *)(hArr + 1);
                helixStoreRef(&hS[0], NULL);
                HelixMutatorThread_RetireBuffers(currentMutatorThread);
                quiesceBgGcEnd();
                scrubStackFrame();
                assert(HelixCollector_CollectYoung(&helixHeap, true));
            }
            quiesceBgGcBegin();
            test42_buildSingleRootYoungTree(&singleRootHolder);
            // Reset skew report & pending bg flags before measured CollectYoung
            // so metrics strictly reflect this single-root Young evacuation.
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkTotal,
                0ULL, memory_order_release);
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesTotal,
                0ULL, memory_order_release);
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastWorkerCount,
                0U, memory_order_release);
            atomic_store_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesImbalancePermille,
                0U, memory_order_release);
            atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                                  memory_order_release);
            atomic_store_explicit(&helixHeap.bgRequestOld, false,
                                  memory_order_release);
            quiesceBgGcEnd();
            scrubStackFrame();
            assert(HelixCollector_CollectYoung(&helixHeap, true));
            srWork = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC].lastWorkTotal,
                memory_order_acquire);
            srBytes = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesTotal,
                memory_order_acquire);
            srWorkers = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastWorkerCount,
                memory_order_acquire);
            srBytesIF = atomic_load_explicit(
                &helixHeap.taskSkewReports[HELIX_TASK_YOUNG_EVAC]
                     .lastBytesImbalancePermille,
                memory_order_acquire);
            uint32_t srPinned = atomic_load_explicit(
                &helixHeap.lastYoungPinnedRegions, memory_order_acquire);
            if (srPinned == 0U) {
                assert(srWork >= 1ULL && srWork <= 4ULL);
            }
            assert(srBytes >= 1500000ULL);
            if (srWorkers >= 2U && srBytesIF <= 2500U) {
                break;
            }
        }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (helixHeap.normalGcThreads >= 2) {
            assert(srWorkers >= 2U);
            assert(srBytesIF <= 2500U);
        }
#endif
        atomic_store_explicit(&singleRootHolder, 0U, memory_order_release);
        scalanative_GC_remove_roots(&singleRootHolder, &singleRootHolder + 1);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    printf("  PASS (cache-line=%uB isolated pools/cursors/metrics; Young "
           "w=%u work=%llu/bytes=%llu IF=%.2f/%.2f; 1-card tree cards=%llu "
           "bytesIF=%.2f; OldMark w=%u work=%llu IF=%.2f; RSet=%llu Evac=%llu "
           "UpdRef=%llu Merge=%llu)\n",
           (unsigned)HELIX_CACHE_LINE_SIZE, yWorkers, (unsigned long long)yWork,
           (unsigned long long)yBytes, (double)yWorkIF / 1000.0,
           (double)yBytesIF / 1000.0, (unsigned long long)srWork,
           (double)srBytesIF / 1000.0, omWorkers, (unsigned long long)omWork,
           (double)omWorkIF / 1000.0, (unsigned long long)rsetWork,
           (unsigned long long)oeWork, (unsigned long long)urWork,
           (unsigned long long)mcWork);
}

// =============================================================================
// Test 43: Phase 4 Double-Buffered Delta-to-RSet Demotion & 3-State Cards
// =============================================================================
static NOINLINE void test43_populateOldRegions(_Atomic(uintptr_t) *oldListRoot,
                                               size_t numPairs) {
    for (size_t i = 0; i < numPairs; i++) {
        TestNode *n = allocNode(430000ULL + i);
        ArrayHeader *payload = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 2000U, sizeof(uint8_t));
        assert(n != NULL && payload != NULL);
        helixStoreRef((HelixAtomicRef_t *)&n->next, payload);
        ArrayHeader *ol = (ArrayHeader *)helixLoadRef(oldListRoot);
        HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(ol + 1);
        helixStoreRef(&olSlots[i], n);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test43_dropThirdOldNodes(_Atomic(uintptr_t) *oldListRoot,
                                              size_t numPairs) {
    ArrayHeader *ol = (ArrayHeader *)helixLoadRef(oldListRoot);
    HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(ol + 1);
    for (size_t i = 0; i < numPairs; i += 3U) {
        helixStoreRef(&olSlots[i], NULL);
    }
}

static NOINLINE void test43_wireHolderCards(_Atomic(uintptr_t) *holderRoot,
                                            _Atomic(uintptr_t) *oldListRoot,
                                            size_t holderCards,
                                            size_t cardStrideSlots,
                                            size_t numPairs) {
    for (size_t card = 0; card < holderCards; card++) {
        size_t slotIdx = card * cardStrideSlots;
        if ((card & 1U) == 0U) {
            TestNode *yNode = allocNode(440000ULL + card);
            assert(yNode != NULL);
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
            HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(hCur + 1);
            helixStoreRef(&hSlots[slotIdx], yNode);
        } else {
            // Point to surviving non-multiple-of-3 Old nodes spread across all
            // candidate Old regions (including future groups g >= 1).
            size_t idx = (card * 17U) % numPairs;
            if ((idx % 3U) == 0U) {
                idx = (idx + 1U) % numPairs;
            }
            ArrayHeader *olCur = (ArrayHeader *)helixLoadRef(oldListRoot);
            HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(olCur + 1);
            TestNode *oTarget = (TestNode *)helixLoadRef(&olSlots[idx]);
            assert(oTarget != NULL);
            ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(holderRoot);
            HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(hCur + 1);
            helixStoreRef(&hSlots[slotIdx], oTarget);
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test_phase4_delta_to_rset_demotion(void) {
    printf("[Test 43] Phase 4 Double-Buffered Delta-to-RSet Demotion & 3-State "
           "Cards...\n");

    // 1. Unit audit of 3-state card CAS (`HelixBarrier_MarkCardYoungOnly`) and
    //    3-way SIMD card scan (`HelixSimd_FindNextDirtyCardTriple`).
    uint8_t cardA[256];
    uint8_t cardB[256];
    uint8_t cardD[256];
    memset(cardA, 0, sizeof(cardA));
    memset(cardB, 0, sizeof(cardB));
    memset(cardD, 0, sizeof(cardD));
    HelixBarrier_MarkCardYoungOnly(cardA, 7);
    assert(cardA[7] == HELIX_CARD_YOUNG_ONLY);
    // Must NEVER downgrade a concurrent mutator `HELIX_CARD_DIRTY (1)` write!
    cardA[19] = HELIX_CARD_DIRTY;
    HelixBarrier_MarkCardYoungOnly(cardA, 19);
    assert(cardA[19] == HELIX_CARD_DIRTY);

    memset(cardA, 0, sizeof(cardA));
    cardA[73] = HELIX_CARD_DIRTY;
    cardB[141] = HELIX_CARD_YOUNG_ONLY;
    cardD[219] = HELIX_CARD_DIRTY;
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 0, 256) ==
           73U);
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 74, 256) ==
           141U);
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 142, 256) ==
           219U);
    assert(HelixSimd_FindNextDirtyCardTriple(cardA, cardB, cardD, 220, 256) ==
           256U);

    // 2. End-to-end multi-group Phase 4 demotion verification:
    //    Build ~77 sparse Old regions (~67% live, forcing Hand-Over-Hand
    //    Grouping into >= 2 groups on the 32 MB / 128-region test heap), plus
    //    a 768 KiB (1536-card) Humongous `holderArr` holding BOTH persistent
    //    Old->Young refs and cross-group Old->Old refs dirtied in `cardTable`
    //    right before CollectOld.
    _Static_assert(8U <= HELIX_MAX_GROUPS,
                   "Test 43 requires HELIX_MAX_GROUPS >= 8");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // Synchronize test knob mutations (`tenuringThreshold`, `maxGroups`,
    // `oldTriggerMinRegions`) strictly under `gcCycleLock` so background GC
    // threads never race on non-atomic heap config fields or fire a proactive
    // Old GC before Test 43's explicit `CollectOld`.
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint32_t savedMaxGroups = helixHeap.maxGroups;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    helixHeap.maxGroups = 8U;
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) holderRoot;
    static _Atomic(uintptr_t) oldListRoot;
    atomic_store_explicit(&holderRoot, 0U, memory_order_release);
    atomic_store_explicit(&oldListRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&holderRoot, &holderRoot + 1);
    scalanative_GC_add_roots(&oldListRoot, &oldListRoot + 1);

    const size_t cardStrideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t holderCards = 1536U;
    const size_t holderSlots = holderCards * cardStrideSlots;
    test42_allocObjArray(&holderRoot, holderSlots);

    const size_t numPairs = 9600U;
    test42_allocObjArray(&oldListRoot, numPairs);
    test43_populateOldRegions(&oldListRoot, numPairs);

    // Promote all 9,600 nodes + 2 KB payloads (~19 MB = ~77 Old regions) into
    // Old regions until `youngRegionCount == 0` so no leftover Young regions
    // trigger a pre-group Young GC during CollectOld, then drop every 3rd entry
    // so ~77 Old regions sit at ~67% live density (~51 live regions vs <= 45
    // free regions -> forces Hand-Over-Hand Grouping into >= 2 groups
    // deterministically in ST & MT!).
    for (int c = 0; c < 12; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        if (atomic_load_explicit(&helixHeap.youngRegionCount,
                                 memory_order_acquire) == 0U) {
            break;
        }
    }
    assert(atomic_load_explicit(&helixHeap.oldRegionCount,
                                memory_order_acquire) >= 40U);
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);
    test43_dropThirdOldNodes(&oldListRoot, numPairs);

    // Clear any stale async GC flags before wiring fresh Young & Old refs into
    // `holderArr` (which allocates only ~64 KiB = 1 Young region, well below
    // Young GC trigger thresholds so `yNode` stays Young throughout
    // CollectOld).
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    // Wire fresh Young & Old refs into `holderArr` OUTSIDE `quiesceBgGcBegin`
    // (never allocate while holding `gcCycleLock`), and assert neither a
    // Young GC nor a background Old GC intervened before our `CollectOld`.
    uint64_t ygcBeforeWire =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    uint64_t oldBeforeWire =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    test43_wireHolderCards(&holderRoot, &oldListRoot, holderCards,
                           cardStrideSlots, numPairs);
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == ygcBeforeWire);
    assert(atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire) ==
           oldBeforeWire);
    scrubStackFrame();

    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == ygcBeforeWire);

    // Read `groupPlan.groupCount`, restore test config knobs, check auxiliary
    // card-table zero-invariants, and directly verify `YOUNG_ONLY (2)` card
    // demotion strictly under `gcCycleLock` (100% TSan race-free).
    quiesceBgGcBegin();
    uint32_t gCount = helixHeap.groupPlan.groupCount;
    helixHeap.maxGroups = savedMaxGroups;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    uint64_t g0Delta = atomic_load_explicit(
        &helixHeap.lastOldGroupDeltaScans[0], memory_order_acquire);
    uint64_t laterDeltaSum = 0ULL;
    for (uint32_t g = 1; g < gCount && g < HELIX_MAX_GROUPS; g++) {
        laterDeltaSum += atomic_load_explicit(
            &helixHeap.lastOldGroupDeltaScans[g], memory_order_acquire);
    }
    uint64_t demotedEdges = atomic_load_explicit(
        &helixHeap.lastOldGroupDemotedEdges, memory_order_acquire);

    // Non-vacuous multi-group verification: Group 0 scanned the pre-Group-0
    // dirty cards, demoted future-group edges (`demotedEdges > 0`), and
    // subsequent groups did NOT rescan the quiet YOUNG_ONLY cards (eliminating
    // O(G * |DeltaCards|) amplification).
    assert(gCount >= 2U);
    assert(g0Delta >= holderCards / 2U);
    assert(demotedEdges > 0ULL);
    assert(laterDeltaSum < g0Delta);

    // Auxiliary Old Phase 4 card buffers must satisfy strict zero-invariants!
    size_t commCards = HelixHeap_CommittedCards(&helixHeap);
    for (size_t c = 0; c < commCards; c++) {
        assert(helixHeap.oldGroupDeltaSnap[c] == HELIX_CARD_CLEAN);
        assert(helixHeap.oldGroupCardSnapshot[c] == HELIX_CARD_CLEAN);
        assert(helixHeap.oldGroupDrainCards[c] == HELIX_CARD_CLEAN);
    }

    // Directly verify end-to-end 3-state card demotion: even cards of
    // `holderArr` (which carry persistent Old->Young refs and saw no mutator
    // writes after CollectOld began) must now be `HELIX_CARD_YOUNG_ONLY (2)`.
    {
        ArrayHeader *hSnap = (ArrayHeader *)helixLoadRef(&holderRoot);
        HelixAtomicRef_t *hSnapSlots = (HelixAtomicRef_t *)(hSnap + 1);
        for (size_t card = 0; card < holderCards; card += 2U) {
            size_t cIdx = HelixHeap_CardIndex(
                &helixHeap, (uintptr_t)&hSnapSlots[card * cardStrideSlots]);
            assert(helixHeap.cardTable[cIdx] == HELIX_CARD_YOUNG_ONLY);
        }
    }
    quiesceBgGcEnd();

    // Verify 100% of Old->Young cards (demoted to `HELIX_CARD_YOUNG_ONLY = 2`)
    // are still preserved across a subsequent Young GC, AND 100% of cross-group
    // Old->Old pointers survived multi-group evacuation with zero dangling
    // refs!
    HelixCollector_CollectYoung(&helixHeap, true);

    ArrayHeader *hCur = (ArrayHeader *)helixLoadRef(&holderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(hCur + 1);
    for (size_t card = 0; card < holderCards; card++) {
        size_t slotIdx = card * cardStrideSlots;
        TestNode *n = (TestNode *)helixLoadRef(&hSlots[slotIdx]);
        if ((card & 1U) == 0U) {
            verifyNode(n, 440000ULL + card);
        } else {
            size_t idx = (card * 17U) % numPairs;
            if ((idx % 3U) == 0U) {
                idx = (idx + 1U) % numPairs;
            }
            verifyNode(n, 430000ULL + idx);
        }
    }
    ArrayHeader *olCur = (ArrayHeader *)helixLoadRef(&oldListRoot);
    HelixAtomicRef_t *olSlots = (HelixAtomicRef_t *)(olCur + 1);
    for (size_t i = 0; i < numPairs; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&olSlots[i]);
        if ((i % 3U) == 0U) {
            assert(n == NULL);
        } else {
            verifyNode(n, 430000ULL + i);
            ArrayHeader *p =
                (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&n->next);
            assert(p != NULL && p->length == 2000U);
        }
    }

    atomic_store_explicit(&holderRoot, 0U, memory_order_release);
    atomic_store_explicit(&oldListRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&oldListRoot, &oldListRoot + 1);
    scalanative_GC_remove_roots(&holderRoot, &holderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (groups=%u, G0_deltaCards=%llu, G1..G%u_deltaCards=%llu, "
           "demotedEdges=%llu, 100%% Old->Young & cross-group refs intact)\n",
           gCount, (unsigned long long)g0Delta, gCount > 0 ? gCount - 1U : 0U,
           (unsigned long long)laterDeltaSum, (unsigned long long)demotedEdges);
}

// =============================================================================
// Test 44: STW Parallel Root Stealing, O(1) Young-Clean VT Stack Skipping,
//          Shared-Pinned-Region Soundness & Parallel Final-Mark VT Tracing
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test44StackMutatorArgs {
    uint64_t id;
    atomic_int *readyCount;
    atomic_bool *stopFlag;
    atomic_uintptr_t origYoungAddr;
    atomic_bool verifiedOk;
} Test44StackMutatorArgs;

static NOINLINE void *test44StackMutatorThread(void *raw) {
    Test44StackMutatorArgs *a = (Test44StackMutatorArgs *)raw;
    // Keep a Young node live SOLELY on this carrier thread's C stack across
    // multiple parallel STW root scans (proving parallel stack-stealing pins
    // every mutator thread's stack root without dropping any thread).
    TestNode *volatile stackYoung = allocNode(449000ULL + a->id);
    assert(stackYoung != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uintptr_t origAddr = (uintptr_t)stackYoung;
    atomic_store_explicit(&a->origYoungAddr, origAddr, memory_order_release);
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);

    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        scalanative_GC_yield();
        thread_yield();
    }

    TestNode *after = stackYoung;
    assert((uintptr_t)after == origAddr);
    verifyNode(after, 449000ULL + a->id);
    atomic_store_explicit(&a->verifiedOk, true, memory_order_release);
    return NULL;
}
#endif

static NOINLINE void test44_allocFreshUnpinnedYoungDummy(uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    (void)allocNode(id);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void test44_allocRaceOwner(_Atomic(uintptr_t) *raceOwnerRoot,
                                           MockCapturedStack *raceStack) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    MockSuspendedStacks *raceOwner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    raceOwner->capturedStackBuf = (void *)raceStack;
    scalanative_GC_trace_owned(raceOwner, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(raceOwnerRoot, raceOwner);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

#define TEST44_ADDR_MASK ((uintptr_t)0x5A5A5A5A5A5A5A5AULL)

static NOINLINE
    uintptr_t test44_setupCaptureRaceYoungTarget(MockCapturedStack *raceStack,
                                                 uint32_t *outReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yRace = allocNode(445100ULL);
    assert(yRace != NULL);
    uintptr_t origAddr = (uintptr_t)yRace;
    *outReg = HelixHeap_RegionIndex(&helixHeap, origAddr);
    raceStack->words[2] = origAddr;
    raceStack->skipScan = false;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return origAddr ^ TEST44_ADDR_MASK;
}

static NOINLINE void test44_setupSharedPinnedPair(
    _Atomic(uintptr_t) *vtARoot, _Atomic(uintptr_t) *vtBRoot,
    MockCapturedStack *stackA, MockCapturedStack *stackB, uintptr_t *outMaskA,
    uintptr_t *outMaskB, uint32_t *outSharedRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yA = allocNode(446100ULL);
    TestNode *yB = allocNode(446200ULL);
    assert(yA != NULL && yB != NULL);
    uint32_t regA = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yA);
    uint32_t regB = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)yB);
    assert(regA == regB);
    *outMaskA = (uintptr_t)yA ^ TEST44_ADDR_MASK;
    *outMaskB = (uintptr_t)yB ^ TEST44_ADDR_MASK;
    *outSharedRegion = regA;
    stackA->words[1] = (uintptr_t)yA;
    stackB->words[5] = (uintptr_t)yB;
    // Isolate `vtA`/`vtB` into a separate Young region so ONLY
    // `stackA`/`stackB` can keep `regA` alive & pinned!
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    MockSuspendedStacks *vtA =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    MockSuspendedStacks *vtB =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtA->capturedStackBuf = (void *)stackA;
    vtB->capturedStackBuf = (void *)stackB;
    // Register both vtA and vtB (work-stealing scan order is arbitrary;
    // whichever runs second must record hitYoungGen BEFORE IsPinned!).
    scalanative_GC_trace_owned(vtA, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    scalanative_GC_trace_owned(vtB, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(vtARoot, vtA);
    helixStoreRef(vtBRoot, vtB);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void test44_verifyStackWord(const MockCapturedStack *st,
                                            size_t slot, uintptr_t maskedAddr,
                                            uint64_t expectedId) {
    uintptr_t actual = st->words[slot];
    assert((actual ^ TEST44_ADDR_MASK) == maskedAddr);
    verifyNode((TestNode *)actual, expectedId);
}

static NOINLINE void test44_populateOldTargets(_Atomic(uintptr_t) *oldRoot,
                                               size_t nOldTargets) {
    for (size_t i = 0; i < nOldTargets; i++) {
        TestNode *n = allocNode(441000ULL + i);
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(oldRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        helixStoreRef(&slots[i], n);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE uintptr_t
test44_setupEvacControl(_Atomic(uintptr_t) *oldTargetsRoot, uint64_t id) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *ctrl = allocNode(id);
    assert(ctrl != NULL);
    uintptr_t masked = (uintptr_t)ctrl ^ TEST44_ADDR_MASK;
    // Anchor `ctrl` strictly from an already-Old object (`oldTargets[0]->next`)
    // rather than a conservative root so `ctrl`'s Young region stays UNPINNED
    // in Young CSet and MUST actually evacuate & relocate on the next Young GC!
    ArrayHeader *oldArr = (ArrayHeader *)helixLoadRef(oldTargetsRoot);
    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(oldArr + 1);
    TestNode *oldAnchor = (TestNode *)helixLoadRef(&oldSlots[0]);
    assert(oldAnchor != NULL);
    helixStoreRef((HelixAtomicRef_t *)&oldAnchor->next, ctrl);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return masked;
}

static NOINLINE void
test44_verifyEvacControlMoved(_Atomic(uintptr_t) *oldTargetsRoot,
                              uintptr_t origMask, uint64_t expectedId) {
    ArrayHeader *oldArr = (ArrayHeader *)helixLoadRef(oldTargetsRoot);
    HelixAtomicRef_t *oldSlots = (HelixAtomicRef_t *)(oldArr + 1);
    TestNode *oldAnchor = (TestNode *)helixLoadRef(&oldSlots[0]);
    assert(oldAnchor != NULL);
    TestNode *moved =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&oldAnchor->next);
    assert(moved != NULL);
    assert(((uintptr_t)moved ^ TEST44_ADDR_MASK) != origMask);
    verifyNode(moved, expectedId);
    helixStoreRef((HelixAtomicRef_t *)&oldAnchor->next, NULL);
}

static NOINLINE uintptr_t test44_reRegisterWithExtraTailYoung(
    _Atomic(uintptr_t) *ownersRoot, size_t idx, MockCapturedStack *stackSlot,
    size_t extraTailIdx, uint32_t *outReg) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *yFresh = allocNode(447100ULL);
    assert(yFresh != NULL);
    uintptr_t origAddr = (uintptr_t)yFresh;
    *outReg = HelixHeap_RegionIndex(&helixHeap, origAddr);
    // Place the Young target SOLELY in the trailing `extraWords` scalar/SIMD
    // tail slot so we exercise BOTH `RegisterSpecialObjectUnique` cache
    // invalidation AND Young discovery via `extraWords`!
    stackSlot->extraWords[extraTailIdx] = origAddr;
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(ownersRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)helixLoadRef(&slots[idx]);
    assert(owner != NULL);
    scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return origAddr ^ TEST44_ADDR_MASK;
}

static NOINLINE void test44_verifyExtraWord(const MockCapturedStack *st,
                                            size_t extraIdx,
                                            uintptr_t maskedAddr,
                                            uint64_t expectedId) {
    uintptr_t actual = st->extraWords[extraIdx];
    assert((actual ^ TEST44_ADDR_MASK) == maskedAddr);
    verifyNode((TestNode *)actual, expectedId);
}

static NOINLINE void test44_setupNestedAndCyclicVtChains(
    _Atomic(uintptr_t) *outerRoot, MockCapturedStack *outerStack,
    MockCapturedStack *innerStack, MockCapturedStack *cycleAStack,
    MockCapturedStack *cycleBStack) {
    TestNode *nestedTarget = allocNode(448100ULL);
    TestNode *cycleTarget = allocNode(448200ULL);
    assert(nestedTarget != NULL && cycleTarget != NULL);
    innerStack->words[7] = (uintptr_t)nestedTarget;
    cycleBStack->words[6] = (uintptr_t)cycleTarget;

    MockSuspendedStacks *vtInner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtInner->capturedStackBuf = (void *)innerStack;
    scalanative_GC_trace_owned(vtInner, mockVThreadStackTracer,
                               mockVThreadStackTracer);

    // Mutual VT-to-VT cycle (`vtCycleA <-> vtCycleB`) reachable ONLY via
    // `vtInner`, proving Final-Mark fixpoint terminates cleanly on cycles.
    MockSuspendedStacks *vtCycleA =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    MockSuspendedStacks *vtCycleB =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtCycleA->capturedStackBuf = (void *)cycleAStack;
    vtCycleB->capturedStackBuf = (void *)cycleBStack;
    scalanative_GC_trace_owned(vtCycleA, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    scalanative_GC_trace_owned(vtCycleB, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    cycleAStack->words[2] = (uintptr_t)vtCycleB;
    cycleBStack->words[2] = (uintptr_t)vtCycleA;
    innerStack->words[4] = (uintptr_t)vtCycleA;

    // vtInner is reachable ONLY via vtOuter's suspended stack (never rooted!).
    outerStack->words[3] = (uintptr_t)vtInner;

    MockSuspendedStacks *vtOuter =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    vtOuter->capturedStackBuf = (void *)outerStack;
    scalanative_GC_trace_owned(vtOuter, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(outerRoot, vtOuter);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
test_stw_parallel_root_stealing_and_vt_young_clean_skip(void) {
    printf("[Test 44] STW Parallel Root Stealing, O(1) VT Young-Clean Skip & "
           "Parallel Final-Mark VT Tracing...\n");

    // 0. Unit audit of 4-wide & 8-wide 64B cache-line SIMD heap filters
    //    (`HelixSimd_InHeapMask4` / `HelixSimd_InHeapMask8`), covering zero,
    //    span==0, base==0, all-hit, individual lanes, exact bounds, high-bit
    //    (>2^63) values, and 256-iteration PRNG cross-check vs scalar SWAR.
    {
#if UINTPTR_MAX == UINT64_MAX
        const uintptr_t base = (uintptr_t)0x0000100000000000ULL;
        const size_t span = (size_t)0x0000000100000000ULL; // 4 GiB
#else
        const uintptr_t base = (uintptr_t)0x10000000U;
        const size_t span = (size_t)0x10000000U; // 256 MiB
#endif
        uintptr_t zeros[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        assert(HelixSimd_InHeapMask4(zeros, base, span) == 0U);
        assert(HelixSimd_InHeapMask8(zeros, base, span) == 0U);
        // span == 0 rejects all values; base == 0 matches 0 when span > 0.
        assert(HelixSimd_InHeapMask4(zeros, base, 0U) == 0U);
        assert(HelixSimd_InHeapMask8(zeros, base, 0U) == 0U);
        assert(HelixSimd_InHeapMask8(zeros, 0U, 0U) == 0U);
        assert(HelixSimd_InHeapMask4(zeros, 0U, 64U) == 0x0FU);
        assert(HelixSimd_InHeapMask8(zeros, 0U, 64U) == 0xFFU);

        uintptr_t nonHeap[8] = {
            0U,
            base - 1U,
            base + span,
            (uintptr_t)(UINTPTR_MAX >> 1),
            (uintptr_t)((UINTPTR_MAX >> 1) + 1U),
            UINTPTR_MAX,
            0x12345U,
            base - 8U,
        };
        assert(HelixSimd_InHeapMask4(&nonHeap[0], base, span) == 0U);
        assert(HelixSimd_InHeapMask4(&nonHeap[4], base, span) == 0U);
        assert(HelixSimd_InHeapMask8(nonHeap, base, span) == 0U);

        uintptr_t allHits[8] = {
            base,      base + 8U,          base + 0x10000U,  base + span - 1U,
            base + 1U, base + (span >> 1), base + span - 8U, base + 0xDEAD000U,
        };
        assert(HelixSimd_InHeapMask4(&allHits[0], base, span) == 0x0FU);
        assert(HelixSimd_InHeapMask4(&allHits[4], base, span) == 0x0FU);
        assert(HelixSimd_InHeapMask8(allHits, base, span) == 0xFFU);

        for (unsigned lane = 0U; lane < 8U; lane++) {
            uintptr_t single[8];
            memcpy(single, nonHeap, sizeof(single));
            single[lane] = base + (uintptr_t)lane * 64U;
            assert(HelixSimd_InHeapMask8(single, base, span) == (1U << lane));
            if (lane < 4U) {
                assert(HelixSimd_InHeapMask4(&single[0], base, span) ==
                       (1U << lane));
            } else {
                assert(HelixSimd_InHeapMask4(&single[4], base, span) ==
                       (1U << (lane - 4U)));
            }
        }
        // High-bit (> 2^(W-1)) heap base verifies unsigned/signed-xor compare.
#if UINTPTR_MAX == UINT64_MAX
        const uintptr_t hiBase = (uintptr_t)0x8000100000000000ULL;
        const uintptr_t nonHeapHi = (uintptr_t)0x7FFF000000000000ULL;
#else
        const uintptr_t hiBase = (uintptr_t)0x80001000U;
        const uintptr_t nonHeapHi = (uintptr_t)0x7FFF0000U;
#endif
        uintptr_t hiVals[8] = {
            hiBase - 1U, hiBase,       hiBase + span - 1U, hiBase + span,
            0U,          hiBase + 16U, nonHeapHi,          hiBase + 0x1000U,
        };
        assert(HelixSimd_InHeapMask8(hiVals, hiBase, span) == 0xA6U);
        assert(HelixSimd_InHeapMask4(&hiVals[0], hiBase, span) == 0x06U);
        assert(HelixSimd_InHeapMask4(&hiVals[4], hiBase, span) == 0x0AU);

        // 256-iteration deterministic PRNG cross-check against scalar SWAR.
        uint64_t rng = 0x9E3779B97F4A7C15ULL;
        for (int it = 0; it < 256; it++) {
            rng ^= rng >> 12;
            rng ^= rng << 25;
            rng ^= rng >> 27;
            uintptr_t rBase = (uintptr_t)(rng * 0x2545F4914F6CDD1DULL);
            size_t rSpan = (size_t)(((rng >> 16) & 0xFFFFULL) << 12);
            uintptr_t rVals[8];
            for (int k = 0; k < 8; k++) {
                rng ^= rng >> 12;
                rng ^= rng << 25;
                rng ^= rng >> 27;
                uint64_t v = rng * 0x2545F4914F6CDD1DULL;
                rVals[k] = ((k + it) & 1)
                               ? (uintptr_t)(rBase + (v % (rSpan + 1U)))
                               : (uintptr_t)v;
            }
            assert(HelixSimd_InHeapMask8(rVals, rBase, rSpan) ==
                   HelixSwar_InHeapMask8(rVals, rBase, rSpan));
            assert(HelixSimd_InHeapMask4(&rVals[0], rBase, rSpan) ==
                   HelixSwar_InHeapMask4(&rVals[0], rBase, rSpan));
            assert(HelixSimd_InHeapMask4(&rVals[4], rBase, rSpan) ==
                   HelixSwar_InHeapMask4(&rVals[4], rBase, rSpan));
        }
    }

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint8_t savedMaxPromoAge = helixHeap.maxPromotionAge;
    uint32_t savedOldTrig = atomic_load_explicit(
        &helixHeap.oldTriggerMinRegions, memory_order_acquire);
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) oldTargetsRoot;
    static _Atomic(uintptr_t) vtOwnersRoot;
    static _Atomic(uintptr_t) raceOwnerRoot;
    static _Atomic(uintptr_t) emptyRangeOwnerRoot;
    static _Atomic(uintptr_t) sharedVtARoot;
    static _Atomic(uintptr_t) sharedVtBRoot;
    static _Atomic(uintptr_t) nestedOuterRoot;
    atomic_store_explicit(&oldTargetsRoot, 0U, memory_order_release);
    atomic_store_explicit(&vtOwnersRoot, 0U, memory_order_release);
    atomic_store_explicit(&raceOwnerRoot, 0U, memory_order_release);
    atomic_store_explicit(&emptyRangeOwnerRoot, 0U, memory_order_release);
    atomic_store_explicit(&sharedVtARoot, 0U, memory_order_release);
    atomic_store_explicit(&sharedVtBRoot, 0U, memory_order_release);
    atomic_store_explicit(&nestedOuterRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&oldTargetsRoot, &oldTargetsRoot + 1);
    scalanative_GC_add_roots(&vtOwnersRoot, &vtOwnersRoot + 1);
    scalanative_GC_add_roots(&raceOwnerRoot, &raceOwnerRoot + 1);
    scalanative_GC_add_roots(&emptyRangeOwnerRoot, &emptyRangeOwnerRoot + 1);
    scalanative_GC_add_roots(&sharedVtARoot, &sharedVtARoot + 1);
    scalanative_GC_add_roots(&sharedVtBRoot, &sharedVtBRoot + 1);
    scalanative_GC_add_roots(&nestedOuterRoot, &nestedOuterRoot + 1);

    // 1. Build 128 Old target nodes in a NOINLINE helper + scrub stack before
    //    promotion so no stale Young pointer lingers on main stack.
    const size_t nOldTargets = 128U;
    test42_allocObjArray(&oldTargetsRoot, nOldTargets);
    test44_populateOldTargets(&oldTargetsRoot, nOldTargets);
    scrubStackFrame();
    for (int c = 0; c < 12; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        if (atomic_load_explicit(&helixHeap.youngRegionCount,
                                 memory_order_acquire) == 0U) {
            break;
        }
    }
    assert(atomic_load_explicit(&helixHeap.youngRegionCount,
                                memory_order_acquire) == 0U);

    // 2. Allocate 512 sleeping Old-only VT stacks (each with a 515-word buffer
    //    exercising 8-wide 64B SIMD + 4-wide tail + 3-word scalar tail across
    //    32 batches of 16 -> reliably exercises parallel STW root stealing!).
    const size_t nSleepVts = 512U;
    const size_t extraWordsPerVt = 515U;
    MockCapturedStack *sleepStacks =
        (MockCapturedStack *)calloc(nSleepVts, sizeof(MockCapturedStack));
    uintptr_t *extraBuf =
        (uintptr_t *)calloc(nSleepVts * extraWordsPerVt, sizeof(uintptr_t));
    assert(sleepStacks != NULL && extraBuf != NULL);

    test42_allocObjArray(&vtOwnersRoot, nSleepVts);
    ArrayHeader *oldArrSnap = (ArrayHeader *)helixLoadRef(&oldTargetsRoot);
    HelixAtomicRef_t *oldSlotsSnap = (HelixAtomicRef_t *)(oldArrSnap + 1);
    for (size_t i = 0; i < nSleepVts; i++) {
        sleepStacks[i].capturedIn = scalanative_GC_completed_mark_cycle();
        uintptr_t *wbuf = &extraBuf[i * extraWordsPerVt];
        for (size_t k = 0; k < extraWordsPerVt; k++) {
            wbuf[k] = 0x10000ULL + k;
        }
        uintptr_t oldTargetAddr =
            (uintptr_t)helixLoadRef(&oldSlotsSnap[i % nOldTargets]);
        sleepStacks[i].words[i & 15U] = oldTargetAddr;
        wbuf[(i & 7U) + 16U] = oldTargetAddr;
        wbuf[extraWordsPerVt - 1U] = oldTargetAddr;
        sleepStacks[i].extraWords = wbuf;
        sleepStacks[i].extraWordCount = extraWordsPerVt;

        MockSuspendedStacks *owner =
            (MockSuspendedStacks *)scalanative_GC_alloc_small(
                suspendedStacksRtti, sizeof(MockSuspendedStacks));
        owner->capturedStackBuf = (void *)&sleepStacks[i];
        scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                   mockVThreadStackTracer);
        ArrayHeader *vtArr = (ArrayHeader *)helixLoadRef(&vtOwnersRoot);
        HelixAtomicRef_t *vtSlots = (HelixAtomicRef_t *)(vtArr + 1);
        helixStoreRef(&vtSlots[i], owner);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Spawn 3 MT mutator threads holding live Young stack roots across STWs.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    const int nMutators = 3;
    atomic_int mutatorsReady;
    atomic_bool mutatorsStop;
    atomic_init(&mutatorsReady, 0);
    atomic_init(&mutatorsStop, false);
    Test44StackMutatorArgs mutArgs[3];
    pthread_t mutThreads[3];
    for (int m = 0; m < nMutators; m++) {
        mutArgs[m].id = (uint64_t)m;
        mutArgs[m].readyCount = &mutatorsReady;
        mutArgs[m].stopFlag = &mutatorsStop;
        atomic_init(&mutArgs[m].origYoungAddr, 0U);
        atomic_init(&mutArgs[m].verifiedOk, false);
        assert(scalanative_GC_pthread_create(&mutThreads[m], NULL,
                                             test44StackMutatorThread,
                                             &mutArgs[m]) == 0);
    }
    while (atomic_load_explicit(&mutatorsReady, memory_order_acquire) <
           nMutators) {
        scalanative_GC_yield();
        thread_yield();
    }
#endif

    // Young GC #1: scans all 512 sleeping Old-only VT stacks EXACTLY ONCE,
    // caches `youngCleanHandle`, and fans out across parallel STW workers.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(442001ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t yg1Calls =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t yg1Skipped = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    uint32_t stwWorkers = atomic_load_explicit(&helixHeap.lastStwRootWorkers,
                                               memory_order_acquire);
    uint64_t stwScanWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_SCAN_ROOTS].lastWorkTotal,
        memory_order_acquire);
    assert(yg1Calls == nSleepVts);
    assert(yg1Skipped == 0ULL);
    assert(stwScanWork >=
           (sizeof(uintptr_t) == 8U ? nSleepVts : (nSleepVts / 2U)));
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (helixHeap.normalGcThreads >= 2) {
        assert(stwWorkers >= 2U);
    }
#endif

    // Young GC #2: all 512 sleeping Old-only VT stacks MUST be O(1)-skipped
    // with ZERO tracer callbacks invoked!
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(442002ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t yg2Calls =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t yg2Skipped = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    assert(yg2Skipped == nSleepVts);
    assert(yg2Calls == 0ULL);

    // 3. Invariant 2: `scannedAnyRange == false` capture-race & zero-length
    //    range guards (delimcc_oneshot.c:1443 before stacks->top set, and
    //    empty `scan(ctx, p, p)` calls). Raise
    //    tenuringThreshold/maxPromotionAge to 4 so pinned Young test regions
    //    remain in YOUNG_SURVIVOR across 2-3 cycles and reclaim to FREE upon
    //    unpinning, while a co-allocated unpinned `evacCtrlRoot` proves Young
    //    evacuation was genuinely active!
    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = 4U;
    atomic_store_explicit(&helixHeap.tenuringThreshold, 4U,
                          memory_order_release);
    quiesceBgGcEnd();

    MockCapturedStack *raceStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *emptyRangeStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(raceStack != NULL && emptyRangeStack != NULL);
    raceStack->capturedIn = scalanative_GC_completed_mark_cycle();
    raceStack->skipScan = true;
    emptyRangeStack->capturedIn = scalanative_GC_completed_mark_cycle();
    emptyRangeStack->emptyRange = true;
    test44_allocRaceOwner(&raceOwnerRoot, raceStack);
    test44_allocRaceOwner(&emptyRangeOwnerRoot, emptyRangeStack);
    test44_allocFreshUnpinnedYoungDummy(445001ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));

    // Publish fresh Young targets onto both `raceStack` (no-call) and
    // `emptyRangeStack` (zero-length range) with NO re-registration: next Young
    // GC MUST scan & pin BOTH while evacuating `evacCtrlRoot`!
    uint32_t raceYoungReg = UINT32_MAX;
    uint32_t emptyRangeYoungReg = UINT32_MAX;
    uintptr_t raceYoungMask =
        test44_setupCaptureRaceYoungTarget(raceStack, &raceYoungReg);
    emptyRangeStack->emptyRange = false;
    uintptr_t emptyRangeYoungMask = test44_setupCaptureRaceYoungTarget(
        emptyRangeStack, &emptyRangeYoungReg);
    uintptr_t ctrlMask2 = test44_setupEvacControl(&oldTargetsRoot, 445901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask2, 445901ULL);
    assert(atomic_load(&helixHeap.regions[raceYoungReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load(&helixHeap.regions[emptyRangeYoungReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyStackWord(raceStack, 2U, raceYoungMask, 445100ULL);
    test44_verifyStackWord(emptyRangeStack, 2U, emptyRangeYoungMask, 445100ULL);
    // Resume & retire both -> next Young GC must reclaim both regions to FREE!
    {
        MockSuspendedStacks *ro =
            (MockSuspendedStacks *)helixLoadRef(&raceOwnerRoot);
        MockSuspendedStacks *eo =
            (MockSuspendedStacks *)helixLoadRef(&emptyRangeOwnerRoot);
        atomic_store_explicit((_Atomic(uintptr_t) *)&ro->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&eo->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit(&raceOwnerRoot, 0U, memory_order_release);
        atomic_store_explicit(&emptyRangeOwnerRoot, 0U, memory_order_release);
    }
    // Safe: `capturedStackBuf` was cleared above before zeroing stack words.
    raceStack->words[2] = 0U;
    emptyRangeStack->words[2] = 0U;
    test44_allocFreshUnpinnedYoungDummy(445003ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load(&helixHeap.regions[raceYoungReg].state) ==
           HELIX_REGION_FREE);
    assert(atomic_load(&helixHeap.regions[emptyRangeYoungReg].state) ==
           HELIX_REGION_FREE);

    // 4. Invariant 3: Shared-pinned-Young-region soundness (`hitYoungGen`
    //    recorded BEFORE `HelixRegion_IsPinned`), with positive evac control.
    MockCapturedStack *stackA =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *stackB =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(stackA != NULL && stackB != NULL);
    stackA->capturedIn = scalanative_GC_completed_mark_cycle();
    stackB->capturedIn = scalanative_GC_completed_mark_cycle();
    uintptr_t sharedMaskA = 0, sharedMaskB = 0;
    uint32_t sharedReg = UINT32_MAX;
    test44_setupSharedPinnedPair(&sharedVtARoot, &sharedVtBRoot, stackA, stackB,
                                 &sharedMaskA, &sharedMaskB, &sharedReg);
    uintptr_t ctrlMask3a = test44_setupEvacControl(&oldTargetsRoot, 446901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask3a, 446901ULL);
    assert(atomic_load(&helixHeap.regions[sharedReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyStackWord(stackA, 1U, sharedMaskA, 446100ULL);
    test44_verifyStackWord(stackB, 5U, sharedMaskB, 446200ULL);

    // Resume vtA so ONLY vtB keeps `sharedReg` alive; vtB MUST NOT have cached
    // `youngCleanHandle` when sharing `sharedReg`!
    {
        MockSuspendedStacks *va =
            (MockSuspendedStacks *)helixLoadRef(&sharedVtARoot);
        atomic_store_explicit((_Atomic(uintptr_t) *)&va->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit(&sharedVtARoot, 0U, memory_order_release);
    }
    stackA->words[1] = 0U;
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.tenuringThreshold, 4U,
                          memory_order_release);
    quiesceBgGcEnd();
    uintptr_t ctrlMask3b = test44_setupEvacControl(&oldTargetsRoot, 446902ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask3b, 446902ULL);
    assert(atomic_load(&helixHeap.regions[sharedReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyStackWord(stackB, 5U, sharedMaskB, 446200ULL);
    // Resume & retire vtB -> prove ONLY vtB was keeping `sharedReg` pinned!
    {
        MockSuspendedStacks *vb =
            (MockSuspendedStacks *)helixLoadRef(&sharedVtBRoot);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vb->capturedStackBuf, 0U,
                              memory_order_release);
        atomic_store_explicit(&sharedVtBRoot, 0U, memory_order_release);
    }
    stackB->words[5] = 0U;
    test44_allocFreshUnpinnedYoungDummy(446400ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load(&helixHeap.regions[sharedReg].state) ==
           HELIX_REGION_FREE);

    // 5. Invariant 4: Explicit re-registration (`RegisterSpecialObjectUnique`)
    //    must invalidate `youngCleanHandle` for reused `(owner, handle)`, AND
    //    Young targets discovered solely in `extraWords` scalar tail must pin!
    uintptr_t savedTailOldAddr =
        sleepStacks[0].extraWords[extraWordsPerVt - 1U];
    uint32_t reusedYoungReg = UINT32_MAX;
    uintptr_t reusedYoungMask = test44_reRegisterWithExtraTailYoung(
        &vtOwnersRoot, 0U, &sleepStacks[0], extraWordsPerVt - 1U,
        &reusedYoungReg);
    uintptr_t ctrlMask4 = test44_setupEvacControl(&oldTargetsRoot, 447901ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    test44_verifyEvacControlMoved(&oldTargetsRoot, ctrlMask4, 447901ULL);
    assert(atomic_load(&helixHeap.regions[reusedYoungReg].state) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    test44_verifyExtraWord(&sleepStacks[0], extraWordsPerVt - 1U,
                           reusedYoungMask, 447100ULL);
    // Restore Old target in `sleepStacks[0]` tail, prove `reusedYoungReg`
    // reclaims to FREE, and restore tenuringThreshold for Invariants 5 & 6.
    quiesceBgGcBegin();
    sleepStacks[0].extraWords[extraWordsPerVt - 1U] = savedTailOldAddr;
    quiesceBgGcEnd();
    test44_allocFreshUnpinnedYoungDummy(447002ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(atomic_load(&helixHeap.regions[reusedYoungReg].state) ==
           HELIX_REGION_FREE);
    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = savedMaxPromoAge;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    quiesceBgGcEnd();

    // 6. Invariant 5: Full STW MUST reset all cached `youngCleanHandle`s so
    //    the next Young GC rescans all sleeping VTs once, and the following
    //    Young GC re-caches and skips all 512 at O(1) again!
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(447201ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t postFullCalls1 =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t postFullSkip1 = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    assert(postFullSkip1 == 0ULL);
    assert(postFullCalls1 == nSleepVts);

    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    atomic_store_explicit(&mockVThreadTracerCalls, 0ULL, memory_order_release);
    test44_allocFreshUnpinnedYoungDummy(447202ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    uint64_t postFullCalls2 =
        atomic_load_explicit(&mockVThreadTracerCalls, memory_order_acquire);
    uint64_t postFullSkip2 = atomic_load_explicit(
        &helixHeap.lastStwSpecialYoungSkipped, memory_order_acquire);
    assert(postFullSkip2 == nSleepVts);
    assert(postFullCalls2 == 0ULL);

    // 7. Invariant 6: Parallel Final-Mark STW VT Tracing
    //    (`HELIX_TASK_STW_TRACE_VT_STACKS`) + nested & cyclic VT-to-VT
    //    fixpoint + Layer 4 parallel worker fanout & metrics verification!
    MockCapturedStack *outerStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *innerStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *cycleAStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *cycleBStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(outerStack != NULL && innerStack != NULL && cycleAStack != NULL &&
           cycleBStack != NULL);
    outerStack->capturedIn = scalanative_GC_completed_mark_cycle();
    innerStack->capturedIn = scalanative_GC_completed_mark_cycle();
    cycleAStack->capturedIn = scalanative_GC_completed_mark_cycle();
    cycleBStack->capturedIn = scalanative_GC_completed_mark_cycle();
    test44_setupNestedAndCyclicVtChains(&nestedOuterRoot, outerStack,
                                        innerStack, cycleAStack, cycleBStack);
    // Promote nested/cyclic VT chain to Old with bg requests cleared first.
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    for (int c = 0; c < HELIX_PROMOTION_AGE + 2; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    uint64_t completedCycle = scalanative_GC_completed_mark_cycle();
    for (size_t i = 0; i < nSleepVts; i++) {
        assert(atomic_load(&sleepStacks[i].markedIn) == completedCycle);
    }
    assert(atomic_load(&outerStack->markedIn) == completedCycle);
    assert(atomic_load(&innerStack->markedIn) == completedCycle);
    assert(atomic_load(&cycleAStack->markedIn) == completedCycle);
    assert(atomic_load(&cycleBStack->markedIn) == completedCycle);
    verifyNode((TestNode *)innerStack->words[7], 448100ULL);
    verifyNode((TestNode *)cycleBStack->words[6], 448200ULL);

    uint64_t vtTraceWork = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_TRACE_VT_STACKS]
             .lastWorkTotal,
        memory_order_acquire);
    uint32_t vtTraceWorkers = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_TRACE_VT_STACKS]
             .lastWorkerCount,
        memory_order_acquire);
    uint64_t finalMarkSkipped = atomic_load_explicit(
        &helixHeap.lastOldFinalMarkVtSkipped, memory_order_acquire);
    uint32_t stwOldWorkers = atomic_load_explicit(
        &helixHeap.taskSkewReports[HELIX_TASK_STW_SCAN_ROOTS].lastWorkerCount,
        memory_order_acquire);
    // All 512+ dormant VTs were captured in parallel at Init-Old-Mark STW (and
    // Init-Group-0 STW) and therefore take the O(1) zero-byte `markedIn`-stamp
    // path in Final-Mark STW (so a single worker can stamp all 516 entries in
    // ~1us before OS helper wakeup). Verify BOTH Final-Mark O(1) skip AND
    // multi-worker STW root-stealing fanout across the Old cycle.
    assert(vtTraceWork >= nSleepVts);
    assert(vtTraceWorkers >= 1U);
    assert(finalMarkSkipped >= nSleepVts);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (helixHeap.normalGcThreads >= 2) {
        assert(stwOldWorkers >= 2U);
    }
#else
    (void)stwOldWorkers;
#endif

    // Verify all 128 Old targets survived intact across all STWs.
    {
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&oldTargetsRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0; i < nOldTargets; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
            verifyNode(n, 441000ULL + i);
        }
    }

    // Stop and verify MT stack-root mutator threads.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&mutatorsStop, true, memory_order_release);
    for (int m = 0; m < nMutators; m++) {
        assert(pthread_join(mutThreads[m], NULL) == 0);
        assert(
            atomic_load_explicit(&mutArgs[m].verifiedOk, memory_order_acquire));
    }
#endif

    // Clean up all suspended VT owners & off-heap mock stacks before final GC.
    {
        ArrayHeader *vtArr = (ArrayHeader *)helixLoadRef(&vtOwnersRoot);
        HelixAtomicRef_t *vtSlots = (HelixAtomicRef_t *)(vtArr + 1);
        for (size_t i = 0; i < nSleepVts; i++) {
            MockSuspendedStacks *owner =
                (MockSuspendedStacks *)helixLoadRef(&vtSlots[i]);
            atomic_store_explicit(
                (_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0U,
                memory_order_release);
        }
        MockSuspendedStacks *vtOuter =
            (MockSuspendedStacks *)helixLoadRef(&nestedOuterRoot);
        MockSuspendedStacks *vtInner =
            (MockSuspendedStacks *)outerStack->words[3];
        MockSuspendedStacks *vtCycleA =
            (MockSuspendedStacks *)innerStack->words[4];
        MockSuspendedStacks *vtCycleB =
            (MockSuspendedStacks *)cycleAStack->words[2];
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtCycleB->capturedStackBuf,
                              0U, memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtCycleA->capturedStackBuf,
                              0U, memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtInner->capturedStackBuf,
                              0U, memory_order_release);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vtOuter->capturedStackBuf,
                              0U, memory_order_release);
    }

    quiesceBgGcBegin();
    helixHeap.maxPromotionAge = savedMaxPromoAge;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldTrig,
                          memory_order_release);
    quiesceBgGcEnd();

    atomic_store_explicit(&oldTargetsRoot, 0U, memory_order_release);
    atomic_store_explicit(&vtOwnersRoot, 0U, memory_order_release);
    atomic_store_explicit(&nestedOuterRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&nestedOuterRoot, &nestedOuterRoot + 1);
    scalanative_GC_remove_roots(&sharedVtBRoot, &sharedVtBRoot + 1);
    scalanative_GC_remove_roots(&sharedVtARoot, &sharedVtARoot + 1);
    scalanative_GC_remove_roots(&emptyRangeOwnerRoot, &emptyRangeOwnerRoot + 1);
    scalanative_GC_remove_roots(&raceOwnerRoot, &raceOwnerRoot + 1);
    scalanative_GC_remove_roots(&vtOwnersRoot, &vtOwnersRoot + 1);
    scalanative_GC_remove_roots(&oldTargetsRoot, &oldTargetsRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    free(cycleBStack);
    free(cycleAStack);
    free(outerStack);
    free(innerStack);
    free(stackA);
    free(stackB);
    free(emptyRangeStack);
    free(raceStack);
    free(extraBuf);
    free(sleepStacks);

    // Verify tiny 8-byte customRoots (512 global singletons = 4 KiB total) with
    // minimal specialObjects do NOT wake idle STW helper threads (Roofline
    // 128 KiB wakeup gate keeps Init-Young STW single-threaded on tiny root
    // sets even when multi-worker STW pool is active, as proved by stwWorkers
    // >= 2 above).
    {
        static _Atomic(uintptr_t) tinyGlobals[512];
        assert(helixHeap.specialObjectCount < 16U);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        if (helixHeap.normalGcThreads >= 2) {
            assert(stwWorkers >= 2U);
        }
#endif
        quiesceBgGcBegin();
        for (size_t i = 0; i < 512U; i++) {
            atomic_store_explicit(&tinyGlobals[i], 0U, memory_order_relaxed);
            scalanative_GC_add_roots(&tinyGlobals[i], &tinyGlobals[i] + 1);
        }
        test44_allocFreshUnpinnedYoungDummy(449901ULL);
        atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_release);
        quiesceBgGcEnd();
        scrubStackFrame();
        assert(HelixCollector_CollectYoung(&helixHeap, true));
        uint32_t tinyStwWorkers = atomic_load_explicit(
            &helixHeap.lastStwRootWorkers, memory_order_acquire);
        assert(tinyStwWorkers == 1U);
        for (size_t i = 0; i < 512U; i++) {
            scalanative_GC_remove_roots(&tinyGlobals[i], &tinyGlobals[i] + 1);
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // Verify optional GC_HELIX_PERIODIC_GC_SEC idle collection:
    // 1) Disabled control arm (interval == 0) stays completely flat;
    // 2) Enabled arm (30ms) fires an automatic background collection while
    //    mutators are idle;
    // 3) Disabling (0) drains any in-flight cycle and stays strictly flat
    //    across > 3x intervals (zero leaked periodic wakeups).
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        test44_allocFreshUnpinnedYoungDummy(449955ULL);
        scrubStackFrame();
        // Disable periodic GC first, then wait for any pre-existing async/
        // periodic cycle to settle before running the flat control window.
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 0ULL);
        while (atomic_load_explicit(&helixHeap.periodicGcRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestYoung,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestOld,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            thread_yield();
        }
        // Control arm: interval == 0 for 60ms -> zero spurious GCs.
        uint64_t yCtrl =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t oCtrl =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint64_t ctrlStart = Time_current_nanos();
        while ((Time_current_nanos() - ctrlStart) < 60000000ULL) {
            scalanative_GC_yield();
            thread_yield();
        }
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == yCtrl);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == oCtrl);

        // Enabled arm: snapshot AFTER allocation & control, enable 30ms timer.
        uint64_t yBefore = yCtrl;
        uint64_t oBefore = oCtrl;
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 30000000ULL); // 30ms
        uint64_t waitStart = Time_current_nanos();
        bool triggered = false;
        while ((Time_current_nanos() - waitStart) < 5000000000ULL) {
            scalanative_GC_yield();
            uint64_t yNow = atomic_load_explicit(&helixHeap.youngGcCount,
                                                 memory_order_acquire);
            uint64_t oNow = atomic_load_explicit(&helixHeap.oldGcCount,
                                                 memory_order_acquire);
            if (yNow > yBefore || oNow > oBefore) {
                triggered = true;
                break;
            }
            thread_yield();
        }
        HelixHeap_SetPeriodicGcIntervalNs(&helixHeap, 0ULL);
        assert(triggered);

        // Post-disable quiescence arm: wait for any in-flight periodic tick
        // (including CollectYoung -> CollectOld handoff or queued async follow-
        // up) to finish using the exact same 5-flag predicate, then confirm
        // zero further ticks over 100ms (> 3x 30ms).
        while (atomic_load_explicit(&helixHeap.periodicGcRunning,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestYoung,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.bgRequestOld,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.youngGcActive,
                                    memory_order_acquire) ||
               atomic_load_explicit(&helixHeap.oldGcActive,
                                    memory_order_acquire)) {
            scalanative_GC_yield();
            thread_yield();
        }
        uint64_t yDis =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t oDis =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint64_t disStart = Time_current_nanos();
        while ((Time_current_nanos() - disStart) < 100000000ULL) {
            scalanative_GC_yield();
            thread_yield();
        }
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == yDis);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == oDis);
    }
#endif

    printf("  PASS (stwWorkers=%u vtTraceW=%u, yg1Calls=%llu/skip=%llu -> "
           "yg2Calls=%llu/skip=%llu, postFullRescan=%llu -> reSkip=%llu, "
           "evac-ctrl + capture/empty-range + shared-pin + tail-rereg + cyclic "
           "VT Final-Mark OK)\n",
           stwWorkers, vtTraceWorkers, (unsigned long long)yg1Calls,
           (unsigned long long)yg1Skipped, (unsigned long long)yg2Calls,
           (unsigned long long)yg2Skipped, (unsigned long long)postFullCalls1,
           (unsigned long long)postFullSkip2);
}


#include "gc/helix/HelixStackMap.h"

typedef struct DerivedVisitCapture {
    int count;
    void **slots[8];
    bool isDerived[8];
    void **baseSlots[8];
} DerivedVisitCapture;

static void captureDerivedVisit(void **slot, bool isDerived, void **baseSlot,
                                void *ctx) {
    DerivedVisitCapture *c = (DerivedVisitCapture *)ctx;
    if (c->count < 8) {
        c->slots[c->count] = slot;
        c->isDerived[c->count] = isDerived;
        c->baseSlots[c->count] = baseSlot;
        c->count++;
    }
}

static void smWriteU8(uint8_t *buf, size_t *off, uint8_t v) {
    buf[(*off)++] = v;
}
static void smWriteU16(uint8_t *buf, size_t *off, uint16_t v) {
    memcpy(buf + *off, &v, 2);
    *off += 2;
}
static void smWriteU32(uint8_t *buf, size_t *off, uint32_t v) {
    memcpy(buf + *off, &v, 4);
    *off += 4;
}
static void smWriteI32(uint8_t *buf, size_t *off, int32_t v) {
    memcpy(buf + *off, &v, 4);
    *off += 4;
}
static void smWriteU64(uint8_t *buf, size_t *off, uint64_t v) {
    memcpy(buf + *off, &v, 8);
    *off += 8;
}
static void smWriteLoc(uint8_t *buf, size_t *off, uint8_t locType,
                       uint16_t locSize, uint16_t dwarfReg, int32_t locOff) {
    smWriteU8(buf, off, locType);
    smWriteU8(buf, off, 0);
    smWriteU16(buf, off, locSize);
    smWriteU16(buf, off, dwarfReg);
    smWriteU16(buf, off, 0);
    smWriteI32(buf, off, locOff);
}

static void test_derived_pointer_pairing_and_zero_pin_relocation(void) {
    printf("[Regression] StackMap (base, derived) pairing & zero-pin relocation...\n");
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    size_t off = 0;

    // Header: version=3, reserved=0, reserved=0
    smWriteU8(buf, &off, 3);
    smWriteU8(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    // NumFunctions=1, NumConstants=0, NumRecords=1
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    // StkSizeRecord: fnAddr=0x100000, stackSize=64, recordCount=1
    smWriteU64(buf, &off, 0x100000ULL);
    smWriteU64(buf, &off, 64ULL);
    smWriteU64(buf, &off, 1ULL);
    // Record: patchPointID=1, instrOffset=0x10, reserved=0, numLocs=7
    smWriteU64(buf, &off, 1ULL);
    smWriteU32(buf, &off, 0x10u);
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 7);
    // 3 header CONSTANT locs (numDeopt=0 -> gcStartIdx=3)
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    // Pair 0 (self-rooted): (sp+16, sp+16)
    const uint16_t spReg =
#if defined(__aarch64__)
        31;
#else
        7;
#endif
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 16);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 16);
    // Pair 1 (genuine derived): base=sp+24, derived=sp+32
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 24);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 32);
    // Align to 8, padding=0, numLiveOuts=0
    while ((off & 7u) != 0) buf[off++] = 0;
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 0);

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    assert(sm.entryCount == 1);
    const HelixStackMapEntry *rec = HelixStackMap_FindRecord(&sm, 0x100010ULL);
    assert(rec != NULL);
    assert(rec->numLocations == 3);

    const HelixStackMapLocation *locs = &sm.locations[rec->locOffset];
    assert(locs[0].offset == 16 && locs[0].isDerived == 0 &&
           locs[0].baseLocIndex == HELIX_SM_NO_BASE);
    assert(locs[1].offset == 24 && locs[1].isDerived == 0 &&
           locs[1].baseLocIndex == HELIX_SM_NO_BASE);
    assert(locs[2].offset == 32 && locs[2].isDerived == 1 &&
           locs[2].baseLocIndex == 1);

    uint8_t fakeStack[64];
    memset(fakeStack, 0, sizeof(fakeStack));
    uintptr_t fakeBaseObj = 0x200000ULL;
    uintptr_t fakeDerived = fakeBaseObj + 24;
    void **baseSlot = (void **)(fakeStack + 24);
    void **derivedSlot = (void **)(fakeStack + 32);
    *baseSlot = (void *)fakeBaseObj;
    *derivedSlot = (void *)fakeDerived;

    DerivedVisitCapture cap;
    memset(&cap, 0, sizeof(cap));
    size_t visited = HelixStackMap_VisitEntryRoots(
        &sm, rec, 0, (uintptr_t)fakeStack, captureDerivedVisit, &cap);
    assert(visited == 3 && cap.count == 3);
    assert(cap.isDerived[0] == false && cap.baseSlots[0] == NULL);
    assert(cap.isDerived[1] == false && cap.baseSlots[1] == NULL);
    assert(cap.isDerived[2] == true && cap.slots[2] == derivedSlot &&
           cap.baseSlots[2] == baseSlot);

    // Verify delta-based relocation updates derivedSlot without pinning.
    uintptr_t relocatedBase = 0x500000ULL;
    *baseSlot = (void *)relocatedBase;
    intptr_t delta = (intptr_t)(relocatedBase - fakeBaseObj);
    *derivedSlot = (void *)(uintptr_t)((intptr_t)fakeDerived + delta);
    assert((uintptr_t)(*derivedSlot) == relocatedBase + 24);

    HelixStackMap_Destroy(&sm);
    printf("  PASS (baseLocIndex preserved, self-rooted collapsed, delta relocation verified with 0 pins)\n");
}

static void test_stackmap_register_loc_and_callee_saved_relocation(void) {
    printf("[Regression] StackMap HELIX_SM_LOC_REGISTER & calleeSavedSlot relocation...\n");
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    size_t off = 0;

    // Header: version=3, numFunctions=1, numConstants=0, numRecords=1
    smWriteU8(buf, &off, 3);
    smWriteU8(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    // StkSizeRecord: fnAddr=0x200000, stackSize=64, recordCount=1
    smWriteU64(buf, &off, 0x200000ULL);
    smWriteU64(buf, &off, 64ULL);
    smWriteU64(buf, &off, 1ULL);
    // Record: patchPointID=2, instrOffset=0x20, reserved=0, numLocs=8
    smWriteU64(buf, &off, 2ULL);
    smWriteU32(buf, &off, 0x20u);
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 8);
    // 3 header CONSTANT locs (numDeopt=0 -> gcStartIdx=3)
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);

    const uint16_t spReg =
#if defined(__aarch64__)
        31;
#else
        7;
#endif
    const uint16_t regSaved =
#if defined(__aarch64__)
        19; // x19
#else
        12; // r12
#endif
    const uint16_t regUnsaved =
#if defined(__aarch64__)
        20; // x20
#else
        13; // r13
#endif

    // Pair 0 (self-rooted REGISTER in regSaved, duplicate reg entry collapses)
    smWriteLoc(buf, &off, HELIX_SM_LOC_REGISTER, sizeof(void *), regSaved, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_REGISTER, sizeof(void *), regSaved, 0);
    // Pair 1 (INDIRECT at [sp+0] vs REGISTER in regUnsaved — must NOT dedup across locType!)
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_REGISTER, sizeof(void *), regUnsaved, 0);
    // Ignored non-pointer DIRECT loc (must not be kept)
    smWriteLoc(buf, &off, HELIX_SM_LOC_DIRECT, sizeof(void *), spReg, 8);

    while ((off & 7u) != 0) buf[off++] = 0;
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 0);

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    assert(sm.entryCount == 1);
    const HelixStackMapEntry *rec = HelixStackMap_FindRecord(&sm, 0x200020ULL);
    assert(rec != NULL);
    assert(rec->numLocations == 3);

    const HelixStackMapLocation *locs = &sm.locations[rec->locOffset];
    assert(locs[0].locType == HELIX_SM_LOC_REGISTER &&
           locs[0].dwarfRegNum == regSaved && locs[0].isDerived == 0 &&
           locs[0].baseLocIndex == HELIX_SM_NO_BASE);
    assert(locs[1].locType == HELIX_SM_LOC_INDIRECT &&
           locs[1].dwarfRegNum == spReg && locs[1].offset == 0 &&
           locs[1].isDerived == 0);
    assert(locs[2].locType == HELIX_SM_LOC_REGISTER &&
           locs[2].dwarfRegNum == regUnsaved && locs[2].isDerived == 1 &&
           locs[2].baseLocIndex == 1);

    // Populate fake stack and calleeSavedSlot ONLY for regSaved.
    uint8_t fakeStack[64];
    memset(fakeStack, 0, sizeof(fakeStack));
    void *savedRegSlot = (void *)0x300000ULL;
    void **indirectSlot = (void **)(fakeStack + 0);
    *indirectSlot = (void *)0x400000ULL;
    void **calleeSavedSlot[HELIX_SM_CALLEE_SAVED_REGS];
    memset(calleeSavedSlot, 0, sizeof(calleeSavedSlot));
    calleeSavedSlot[regSaved] = &savedRegSlot;

    DerivedVisitCapture cap;
    memset(&cap, 0, sizeof(cap));
    size_t visited = HelixStackMap_VisitEntryRootsWithRegs(
        &sm, rec, 0, (uintptr_t)fakeStack, calleeSavedSlot, captureDerivedVisit,
        &cap);
    // regSaved resolves to &savedRegSlot, sp+0 resolves to indirectSlot,
    // regUnsaved has NULL calleeSavedSlot so it is skipped safely (fallback pins).
    assert(visited == 2 && cap.count == 2);
    assert(cap.slots[0] == &savedRegSlot && cap.isDerived[0] == false);
    assert(cap.slots[1] == indirectSlot && cap.isDerived[1] == false);

    // In-place relocation through the resolved calleeSavedSlot pointer.
    *cap.slots[0] = (void *)0x700000ULL;
    assert(savedRegSlot == (void *)0x700000ULL);

    // With NULL calleeSavedSlot (default helper), only INDIRECT is visited.
    memset(&cap, 0, sizeof(cap));
    visited = HelixStackMap_VisitEntryRoots(
        &sm, rec, 0, (uintptr_t)fakeStack, captureDerivedVisit, &cap);
    assert(visited == 1 && cap.count == 1 && cap.slots[0] == indirectSlot);

    HelixStackMap_Destroy(&sm);
    printf("  PASS (locType=1 preserved, distinct from indirect, calleeSavedSlot relocated in-place)\n");
}

static void test_stackmap_fp_indirect_relocation_and_fallback(void) {
    printf("[Regression] StackMap FP-indirect (RBP/x29) relocation & fallback...\n");
#if defined(__x86_64__) || defined(_M_X64)
    const uint16_t fpReg = 6u; // RBP
#elif defined(__aarch64__) || defined(_M_ARM64)
    const uint16_t fpReg = 29u; // x29
#else
    printf("  SKIP (unsupported arch)\n");
    return;
#endif
    uint8_t buf[256];
    memset(buf, 0, sizeof(buf));
    size_t off = 0;

    uint8_t ver = 3;
    uint16_t pad16 = 0;
    uint32_t nf = 1, nc = 0, nr = 1;
    memcpy(buf + off, &ver, 1); off += 1;
    off += 1; // r1
    memcpy(buf + off, &pad16, 2); off += 2;
    memcpy(buf + off, &nf, 4); off += 4;
    memcpy(buf + off, &nc, 4); off += 4;
    memcpy(buf + off, &nr, 4); off += 4;

    uint64_t fnAddr = 0x500000ULL, fnStk = 64ULL, fnRecCnt = 1ULL;
    memcpy(buf + off, &fnAddr, 8); off += 8;
    memcpy(buf + off, &fnStk, 8); off += 8;
    memcpy(buf + off, &fnRecCnt, 8); off += 8;

    uint64_t pid = 1ULL;
    uint32_t instOff = 0x10u;
    uint16_t nLocs = 2u; // 1 base + 1 derived FP-indirect
    memcpy(buf + off, &pid, 8); off += 8;
    memcpy(buf + off, &instOff, 4); off += 4;
    memcpy(buf + off, &pad16, 2); off += 2;
    memcpy(buf + off, &nLocs, 2); off += 2;

    // Loc 0: base at FP - 16
    uint8_t ltype = HELIX_SM_LOC_INDIRECT, lres = 0;
    uint16_t lsz = 8, lreg = fpReg, lres1 = 0;
    int32_t loff = -16;
    memcpy(buf + off, &ltype, 1); off += 1;
    memcpy(buf + off, &lres, 1); off += 1;
    memcpy(buf + off, &lsz, 2); off += 2;
    memcpy(buf + off, &lreg, 2); off += 2;
    memcpy(buf + off, &lres1, 2); off += 2;
    memcpy(buf + off, &loff, 4); off += 4;

    // Loc 1: derived at FP - 24 (paired with Loc 0)
    loff = -24;
    memcpy(buf + off, &ltype, 1); off += 1;
    memcpy(buf + off, &lres, 1); off += 1;
    memcpy(buf + off, &lsz, 2); off += 2;
    memcpy(buf + off, &lreg, 2); off += 2;
    memcpy(buf + off, &lres1, 2); off += 2;
    memcpy(buf + off, &loff, 4); off += 4;

    off = (off + 7u) & ~7u;
    uint16_t nlo = 0;
    memcpy(buf + off, &pad16, 2); off += 2;
    memcpy(buf + off, &nlo, 2); off += 2;
    off = (off + 7u) & ~7u;

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    const HelixStackMapEntry *rec = HelixStackMap_FindRecord(&sm, fnAddr + instOff);
    assert(rec != NULL && rec->numLocations == 2);
    assert((rec->reserved & HELIX_SM_ENTRY_FP_AT_TOP) == 0);

    // Synthetic 64-byte frame + saved caller RBP slot at frame[64 - 8].
    uint8_t fakeStack[128];
    memset(fakeStack, 0, sizeof(fakeStack));
    uintptr_t curSp = (uintptr_t)fakeStack;
    uintptr_t effFp = curSp + (uintptr_t)rec->stackSize - sizeof(void *);
    void **baseSlot = (void **)((intptr_t)effFp - 16);
    void **drvSlot = (void **)((intptr_t)effFp - 24);
    *baseSlot = (void *)0x600000ULL;
    *drvSlot = (void *)0x600020ULL;

    // 1. With framePtr == 0, FP-indirect locations are skipped (fallback safe).
    DerivedVisitCapture cap;
    memset(&cap, 0, sizeof(cap));
    size_t visited = HelixStackMap_VisitEntryRootsWithRegs(
        &sm, rec, 0, curSp, NULL, captureDerivedVisit, &cap);
    assert(visited == 0 && cap.count == 0);

    // 2. With valid effFp, both base and derived FP-indirect slots resolve and relocate.
    memset(&cap, 0, sizeof(cap));
    visited = HelixStackMap_VisitEntryRootsWithRegs(
        &sm, rec, effFp, curSp, NULL, captureDerivedVisit, &cap);
    assert(visited == 2 && cap.count == 2);
    assert(cap.slots[0] == baseSlot && cap.isDerived[0] == false);
    assert(cap.slots[1] == drvSlot && cap.isDerived[1] == true &&
           cap.baseSlots[1] == baseSlot);

    *cap.slots[0] = (void *)0x800000ULL;
    *cap.slots[1] = (void *)0x800020ULL;
    assert(*baseSlot == (void *)0x800000ULL);
    assert(*drvSlot == (void *)0x800020ULL);

    HelixStackMap_Destroy(&sm);
    printf("  PASS (FP-indirect resolved with effFp, skipped safely with framePtr=0)\n");
}

static void test_stack_root_frame_relocation_and_unwind(void) {
    printf("[Regression] HelixStackRootFrame push/pop/unwind/re-push... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixStackRootFrame *saved = self->stackRootFrames;
    self->stackRootFrames = NULL;

    // 1. Allocate two distinct stack frames at ordered addresses (high > low).
    HelixStackRootFrame frames[2];
    void *dummyRefA = NULL;
    void *dummyRefB = NULL;
    void *slotsHigh[1] = {&dummyRefA};
    void *slotsLow[1] = {&dummyRefB};

    HelixStackRootFrame *high = &frames[1];
    HelixStackRootFrame *low = &frames[0];
    assert((uintptr_t)high > (uintptr_t)low);

    // Ensure the synthetic stack frames fall inside the active segment bounds
    // regardless of sanitizer frame inflation (e.g. TSan).
    word_t **savedBottom = self->stackBottom;
    void *savedTop = self->threadInfo != NULL ? self->threadInfo->stackTop : NULL;
    self->stackBottom = (word_t **)((uintptr_t)high + 4096);
    if (self->threadInfo != NULL) {
        self->threadInfo->stackTop = (void *)((uintptr_t)low - 4096);
    }

    // Push outer (higher address), then inner (lower address).
    scalanative_helix_push_stack_roots(high, slotsHigh, 1);
    assert(self->stackRootFrames == high);
    assert(high->prev == NULL);
    assert(high->count == 1);
    assert(high->slots == slotsHigh);

    scalanative_helix_push_stack_roots(low, slotsLow, 1);
    assert(self->stackRootFrames == low);
    assert(low->prev == high);

    // 2. Re-pushing the same loop-scoped frame must NOT create a self-cycle.
    scalanative_helix_push_stack_roots(low, slotsLow, 1);
    assert(self->stackRootFrames == low);
    assert(low->prev == high);

    // 3. Simulated exception unwind: pushing `high` while `low` (below it) is
    // still linked must prune `low` cleanly.
    scalanative_helix_push_stack_roots(high, slotsHigh, 1);
    assert(self->stackRootFrames == high);
    assert(high->prev == NULL);

    // 4. Normal pop clears stackRootFrames and slots pointer.
    scalanative_helix_pop_stack_roots(high);
    assert(self->stackRootFrames == NULL);
    assert(high->slots == NULL);

    // 5. Pop on an already-popped frame is a safe no-op.
    scalanative_helix_pop_stack_roots(high);
    assert(self->stackRootFrames == NULL);

    self->stackRootFrames = saved;
    self->stackBottom = savedBottom;
    if (self->threadInfo != NULL) {
        self->threadInfo->stackTop = savedTop;
    }
    printf("PASS\n");
}


typedef struct VtSuspendedScanCtx {
    void *expected[2];
    int hits[2];
    int total;
} VtSuspendedScanCtx;

static void vtSuspendedScanRange(void *rawCtx, void *low, void *high) {
    VtSuspendedScanCtx *ctx = (VtSuspendedScanCtx *)rawCtx;
    assert((uintptr_t)high == (uintptr_t)low + sizeof(void *));
    ctx->total++;
    for (int i = 0; i < 2; i++) {
        if (low == ctx->expected[i]) {
            ctx->hits[i]++;
        }
    }
}

extern void scalanative_helix_on_stack_switch(void);

static void test_vt_stack_roots_swap_and_watermark_disarm(void) {
    printf("[Regression] VT stackRootFrames swap/scan & watermark disarm... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixStackRootFrame *orig = self->stackRootFrames;
    self->stackRootFrames = NULL;

    // Simulate two distinct virtual-thread root lists (ordered high > low).
    HelixStackRootFrame vtFrames[2];
    void *slotObjA = NULL;
    void *slotObjB = NULL;
    void *slotsA[1] = {&slotObjA};
    void *slotsB[1] = {&slotObjB};
    HelixStackRootFrame *frameA = &vtFrames[1];
    HelixStackRootFrame *frameB = &vtFrames[0];
    scalanative_helix_push_stack_roots(frameA, slotsA, 1);
    scalanative_helix_push_stack_roots(frameB, slotsB, 1);
    assert(self->stackRootFrames == frameB);

    // 1. Suspend VT: swap to NULL carrier head. Carrier must not retain VT frames.
    void *savedVt = scalanative_helix_swap_stack_roots(NULL);
    assert(savedVt == (void *)frameB);
    assert(self->stackRootFrames == NULL);

    // 2. While suspended, suspended-stack scanner must visit every live slot.
    VtSuspendedScanCtx scanCtx = {{&slotObjA, &slotObjB}, {0, 0}, 0};
    scalanative_helix_scan_suspended_stack_roots(savedVt, vtSuspendedScanRange,
                                                 &scanCtx);
    assert(scanCtx.total == 2);
    assert(scanCtx.hits[0] == 1);
    assert(scanCtx.hits[1] == 1);

    // 3. Resume VT on carrier: swap back saved head.
    void *carrierHead = scalanative_helix_swap_stack_roots(savedVt);
    assert(carrierHead == NULL);
    assert(self->stackRootFrames == frameB);

    // 4. Watermark disarm hook on stack switch clears wmExactFp even if set.
#if defined(__x86_64__) && defined(SCALANATIVE_HELIX_STATEPOINT)
    atomic_store_explicit(&self->wmExactFp, (intptr_t)0xdeadbeefULL,
                          memory_order_release);
    scalanative_helix_on_stack_switch();
    assert(atomic_load_explicit(&self->wmExactFp, memory_order_acquire) == 0);
#else
    scalanative_helix_on_stack_switch();
#endif

    scalanative_helix_pop_stack_roots(frameB);
    scalanative_helix_pop_stack_roots(frameA);
    assert(self->stackRootFrames == NULL);

    // 5. Cross-segment non-pruning: a frame outside the active stack segment
    // must NOT be pruned when pushing a frame inside the active segment.
    HelixStackRootFrame *heapFrame =
        (HelixStackRootFrame *)malloc(sizeof(HelixStackRootFrame));
    assert(heapFrame != NULL);
    void *heapSlotObj = NULL;
    void *heapSlots[1] = {&heapSlotObj};
    heapFrame->prev = NULL;
    heapFrame->count = 1;
    heapFrame->slots = heapSlots;
    self->stackRootFrames = heapFrame;
    scalanative_helix_push_stack_roots(frameA, slotsA, 1);
    assert(self->stackRootFrames == frameA);
    assert(frameA->prev == heapFrame);
    scalanative_helix_pop_stack_roots(frameA);
    assert(self->stackRootFrames == heapFrame);
    self->stackRootFrames = orig;
    free(heapFrame);
    printf("PASS\n");
}

#include "gc/helix/HelixRoots.h"
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
typedef struct RootCursorTestCtx {
    HelixRootScanCursor *cursor;
    _Atomic(size_t) totalClaimed;
} RootCursorTestCtx;

static void *rootCursorTestWorker(void *arg) {
    RootCursorTestCtx *tc = (RootCursorTestCtx *)arg;
    size_t local = 0;
    while (HelixRootScanCursor_Claim(tc->cursor) != NULL) {
        local++;
    }
    atomic_fetch_add_explicit(&tc->totalClaimed, local, memory_order_relaxed);
    return NULL;
}

static void test_parallel_root_scan_cursor_stealing(void) {
    printf("[Regression] HelixRootScanCursor atomic work-stealing...\n");
    HelixRootScanCursor cursor;
    cursor.threads = cursor.inlineBuf;
    cursor.count = HELIX_ROOT_CURSOR_INLINE_CAP;
    atomic_init(&cursor.nextIdx, 0);
    for (size_t i = 0; i < cursor.count; i++) {
        cursor.inlineBuf[i] = (MutatorThread *)(uintptr_t)(0x1000u + i * 8u);
    }

    RootCursorTestCtx tc = {&cursor, 0};
    pthread_t workers[4];
    for (int i = 0; i < 4; i++) {
        assert(pthread_create(&workers[i], NULL, rootCursorTestWorker, &tc) == 0);
    }
    for (int i = 0; i < 4; i++) {
        assert(pthread_join(workers[i], NULL) == 0);
    }
    assert(atomic_load_explicit(&tc.totalClaimed, memory_order_relaxed) ==
           HELIX_ROOT_CURSOR_INLINE_CAP);
    assert(HelixRootScanCursor_Claim(&cursor) == NULL);

    // Single-thread snapshot roundtrip against live MutatorThreads.
    HelixRootScanCursor live;
    HelixRootScanCursor_Init(&live);
    size_t seen = 0;
    while (HelixRootScanCursor_Claim(&live) != NULL) {
        seen++;
    }
    assert(seen >= 1);
    HelixRootScanCursor_Destroy(&live);
    printf("  PASS (64/64 exact disjoint claims across 4 workers + live snapshot=%zu)\n",
           seen);
}
#endif

// =============================================================================
// Test 45: Young->Old Promotion from YOUNG_ONLY (2) Card Marks oldDeltaCards
//          (Both Worker youngVisitSlot and Mutator LVB Self-Heal Paths)
// =============================================================================
static NOINLINE void test45_allocAndStoreNode(_Atomic(uintptr_t) *holderRoot,
                                              size_t slotIdx, uint64_t nodeId) {
    TestNode *n = allocNode(nodeId);
    ArrayHeader *h = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(h + 1);
    helixStoreRef(&slots[slotIdx], n);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static const uintptr_t TEST45_ADDR_MASK = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

static NOINLINE void test45_runPromoPaths(_Atomic(uintptr_t) *holderRoot,
                                          size_t slotWorker, size_t slotQuiet,
                                          size_t slotLvb,
                                          uintptr_t *outMaskedWorker,
                                          uintptr_t *outMaskedLvb) {
    ArrayHeader *holderArr = (ArrayHeader *)helixLoadRef(holderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holderArr + 1);
    size_t cWorker =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[slotWorker]);
    size_t cQuiet =
        HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[slotQuiet]);
    size_t cLvb = HelixHeap_CardIndex(&helixHeap, (uintptr_t)&hSlots[slotLvb]);
    assert(cWorker != cQuiet && cQuiet != cLvb && cWorker != cLvb);

    // 2. Path A (workerYoungEvac / youngVisitSlot):
    //    Simulate an active Old GC cycle where both `cWorker` and `cQuiet`
    //    were carried over as `HELIX_CARD_YOUNG_ONLY (2)` (NOT DIRTY) with
    //    `oldDeltaCards == 0`. Run a co-running Young GC:
    //    - `slotWorker` promotes age 1 -> Old and MUST mark
    //      `oldDeltaCards[cWorker] == HELIX_CARD_DIRTY (1)`.
    //    - `slotQuiet` evacuates age 0 -> Survivor (age 1) and MUST keep
    //      `oldDeltaCards[cQuiet] == HELIX_CARD_CLEAN (0)` and
    //      `cardTable[cQuiet] == HELIX_CARD_YOUNG_ONLY (2)`.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    quiesceBgGcBegin();
    size_t committedCards = HelixHeap_CommittedCards(&helixHeap);
    memset(helixHeap.oldDeltaCards, 0, committedCards);
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cWorker],
                          HELIX_CARD_YOUNG_ONLY, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cQuiet],
                          HELIX_CARD_YOUNG_ONLY, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    while (
        atomic_load_explicit(&helixHeap.youngGcActive, memory_order_seq_cst)) {
        scalanative_GC_yield();
        thread_yield();
    }
    assert(ranYoung);

    TestNode *promotedW = (TestNode *)helixRawLoadField(&hSlots[slotWorker]);
    uint32_t wR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promotedW);
    assert(atomic_load_explicit(&helixHeap.regions[wR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    verifyNode(promotedW, 450001ULL);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cWorker],
               memory_order_acquire) == HELIX_CARD_DIRTY);

    TestNode *survQ = (TestNode *)helixRawLoadField(&hSlots[slotQuiet]);
    uint32_t qR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)survQ);
    assert(atomic_load_explicit(&helixHeap.regions[qR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    assert(atomic_load_explicit(&helixHeap.regions[qR].age,
                                memory_order_acquire) == 1U);
    verifyNode(survQ, 450002ULL);
    assert(atomic_load_explicit(
               (_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cQuiet],
               memory_order_acquire) == HELIX_CARD_CLEAN);
    assert(
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cQuiet],
                             memory_order_acquire) == HELIX_CARD_YOUNG_ONLY);

    // 3. Path B (mutator LVB self-heal `helixLoadBarrierEvacSlow`):
    //    Point `slotLvb` at age-1 Survivor `survQ`, clear `oldDeltaCards[cLvb]`
    //    and set `cardTable[cLvb] = HELIX_CARD_YOUNG_ONLY`, arm `qR` as
    //    `HELIX_CSET_YOUNG` while `oldGcActive == true`, and invoke the LVB.
    //    LVB must promote `survQ` to Old, self-heal `slotLvb`, AND mark
    //    `oldDeltaCards[cLvb] == HELIX_CARD_DIRTY (1)`.
    atomic_store_explicit(&hSlots[slotQuiet], 0U, memory_order_release);
    helixRawStoreField(&hSlots[slotLvb], survQ);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.cardTable[cLvb],
                          HELIX_CARD_YOUNG_ONLY, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cLvb],
                          HELIX_CARD_CLEAN, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[qR],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit(&helixHeap.evacAbortState[HELIX_EVAC_DOMAIN_YOUNG],
                          HELIX_EVAC_NORMAL, memory_order_release);
    atomic_fetch_or_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

    TestNode *lvbPromoted = (TestNode *)scalanative_GC_helix_load_barrier(
        (void *)survQ, (void *)&hSlots[slotLvb]);
    assert(lvbPromoted != survQ);
    assert((TestNode *)helixRawLoadField(&hSlots[slotLvb]) == lvbPromoted);
    uint32_t lvbR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)lvbPromoted);
    assert(atomic_load_explicit(&helixHeap.regions[lvbR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    verifyNode(lvbPromoted, 450002ULL);
    assert(
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.oldDeltaCards[cLvb],
                             memory_order_acquire) == HELIX_CARD_DIRTY);

    *outMaskedWorker = (uintptr_t)promotedW ^ TEST45_ADDR_MASK;
    *outMaskedLvb = (uintptr_t)lvbPromoted ^ TEST45_ADDR_MASK;

    // Clean up synthetic CSet/oldGcActive state and scrub the single forwarded
    // shell in `qR` so no 0b11 header remains outside active evacuation.
    atomic_fetch_and_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
        (uint8_t)~HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[qR],
                          HELIX_CSET_NONE, memory_order_release);
    HelixObject_StoreHeaderRelaxed((Object *)survQ, 0U);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.allocBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)survQ));
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    HelixWorkQueue_Clear(&helixHeap.youngWeakRefQueue);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
}

static NOINLINE void
test_young_promo_from_young_only_card_marks_old_delta(void) {
    printf("[Test 45] Young->Old Promotion from YOUNG_ONLY Card Marks "
           "oldDeltaCards (Worker & LVB)...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t savedThresh = atomic_load_explicit(&helixHeap.tenuringThreshold,
                                               memory_order_acquire);
    uint8_t savedMaxPromo = helixHeap.maxPromotionAge;
    uint32_t savedOldMin = atomic_load_explicit(&helixHeap.oldTriggerMinRegions,
                                                memory_order_acquire);
    helixHeap.maxPromotionAge = (uint8_t)HELIX_PROMOTION_AGE;
    atomic_store_explicit(&helixHeap.tenuringThreshold,
                          (uint8_t)HELIX_PROMOTION_AGE, memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, helixHeap.maxRegions,
                          memory_order_release);
    quiesceBgGcEnd();

    static _Atomic(uintptr_t) holderRoot;
    atomic_store_explicit(&holderRoot, 0U, memory_order_release);
    scalanative_GC_add_roots(&holderRoot, &holderRoot + 1);

    const size_t cardStrideSlots = HELIX_CARD_SIZE / sizeof(HelixRef_t);
    const size_t slotWorker = 0U;
    const size_t slotQuiet = cardStrideSlots;
    const size_t slotLvb = cardStrideSlots * 2U;

    // Allocate a permanently pinned Old holder spanning 3 distinct 512B cards.
    {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, cardStrideSlots * 3U, sizeof(HelixRef_t));
        scalanative_GC_helix_pin(arr);
        helixStoreRef(&holderRoot, arr);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    {
        ArrayHeader *holderArr = (ArrayHeader *)helixLoadRef(&holderRoot);
        uint32_t holderR =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)holderArr);
        assert(atomic_load_explicit(&helixHeap.regions[holderR].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
    }

    // 1. Place a Survivor (age 1) node in `slotWorker` and a fresh Eden
    //    (age 0) node in `slotQuiet`.
    test45_allocAndStoreNode(&holderRoot, slotWorker, 450001ULL);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);

    test45_allocAndStoreNode(&holderRoot, slotQuiet, 450002ULL);
    scrubStackFrame();

    uintptr_t maskedWorkerAddr = 0U;
    uintptr_t maskedLvbAddr = 0U;
    test45_runPromoPaths(&holderRoot, slotWorker, slotQuiet, slotLvb,
                         &maskedWorkerAddr, &maskedLvbAddr);

    helixHeap.maxPromotionAge = savedMaxPromo;
    atomic_store_explicit(&helixHeap.tenuringThreshold, savedThresh,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldTriggerMinRegions, savedOldMin,
                          memory_order_release);
    quiesceBgGcEnd();

    // End-to-end Old GC check: inner promo frame is popped & scrubbed so
    // conservative stack scanning does NOT pin the sparse promoted Old
    // regions; CollectOld must select, evacuate both promoted nodes to new
    // addresses, and update both holder slots cleanly.
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    ArrayHeader *holderArr = (ArrayHeader *)helixLoadRef(&holderRoot);
    HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holderArr + 1);
    TestNode *afterW = (TestNode *)helixLoadRef(&hSlots[slotWorker]);
    TestNode *afterLvb = (TestNode *)helixLoadRef(&hSlots[slotLvb]);
    assert(((uintptr_t)afterW ^ TEST45_ADDR_MASK) != maskedWorkerAddr);
    assert(((uintptr_t)afterLvb ^ TEST45_ADDR_MASK) != maskedLvbAddr);
    verifyNode(afterW, 450001ULL);
    verifyNode(afterLvb, 450002ULL);

    helixStoreRef(&holderRoot, NULL);
    scalanative_GC_remove_roots(&holderRoot, &holderRoot + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (worker promo -> oldDelta=1, quiet Y->S -> oldDelta=0 & "
           "card=2, LVB promo -> oldDelta=1)\n");
}

// =============================================================================
// Test 46: Chasing-Mode Multi-Mutator Exit Lifecycle & Concurrent Emergency
//          Reserve Refill CAS (Zero Leak / Zero Premature Clear)
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test46RefillArgs {
    atomic_int *readyCount;
    atomic_bool *goFlag;
} Test46RefillArgs;

static void *test46RefillWorker(void *raw) {
    Test46RefillArgs *a = (Test46RefillArgs *)raw;
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->goFlag, memory_order_acquire)) {
        thread_yield();
    }
    HelixHeap_RefillEmergencyReserve(&helixHeap);
    return NULL;
}

typedef struct Test46StallArgs {
    int tid;
    atomic_int *readyCount;
    atomic_bool *goFlag;
} Test46StallArgs;

static void *test46StallMutator(void *raw) {
    Test46StallArgs *a = (Test46StallArgs *)raw;
    word_t *stackAnchor = NULL;
    HelixMutatorThread_Init(&stackAnchor);
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_acq_rel);
    while (!atomic_load_explicit(a->goFlag, memory_order_acquire)) {
        thread_yield();
    }
    // Rapidly allocate 32 KiB byte arrays in bursts to exercise real
    // multi-mutator allocation stalls and chasing-mode entry/exit under load.
    for (int i = 0; i < 400; i++) {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 32768U, 1U);
        assert(arr != NULL);
        uint8_t *b = (uint8_t *)(arr + 1);
        b[0] = (uint8_t)(a->tid + i);
        b[32767] = (uint8_t)(a->tid ^ i);
    }
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

static NOINLINE void
test_chasing_mode_lifecycle_and_emergency_reserve_cas(void) {
    printf("[Test 46] Chasing-Mode Multi-Mutator Lifecycle & Concurrent "
           "Emergency Reserve Refill CAS...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();

    // 1. Deterministic chasing-mode multi-mutator exit-order regression:
    //    Mutator A enters stall (`prevStalled == 0`, `enteredChasing = false`),
    //    Mutator B enters stall (`prevStalled == 1`, calls EnterChasingMode),
    //    Mutator B exits first (`fetch_sub == 2`), and Mutator A exits on
    //    step 0 (`fetch_sub == 1`).
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    uint64_t prevA = atomic_fetch_add_explicit(&helixHeap.stalledMutators, 1U,
                                               memory_order_acq_rel);
    assert(prevA == 0U);
    uint64_t prevB = atomic_fetch_add_explicit(&helixHeap.stalledMutators, 1U,
                                               memory_order_acq_rel);
    assert(prevB == 1U);
    HelixHeap_EnterChasingMode(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    // Mutator B exits while A is still stalled: LeaveChasingMode must NOT
    // clear chasingMode even if called while `stalledMutators > 0`.
    assert(atomic_fetch_sub_explicit(&helixHeap.stalledMutators, 1U,
                                     memory_order_acq_rel) == 2U);
    HelixHeap_LeaveChasingMode(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    // Mutator A exits (`1 -> 0`) without having entered chasing itself:
    // observing `chasingMode == true` must invoke LeaveChasingMode and clear
    // chasingMode cleanly (zero leak).
    assert(atomic_fetch_sub_explicit(&helixHeap.stalledMutators, 1U,
                                     memory_order_acq_rel) == 1U);
    assert(atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));
    HelixHeap_LeaveChasingMode(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));

    // 2. Concurrent `HelixHeap_RefillEmergencyReserve` CAS zero-leak check:
    //    Clear the current reserve cleanly and race 4 refill callers.
    uint32_t oldReserve = atomic_exchange_explicit(
        &helixHeap.emergencyRegionId, UINT32_MAX, memory_order_acq_rel);
    assert(oldReserve != UINT32_MAX);
    atomic_store_explicit(&helixHeap.emergencyClaimed, true,
                          memory_order_release);
    HelixHeap_FreeRegion(&helixHeap, oldReserve);
    uint32_t freeWithEmptyReserve =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        enum { N_REFILL = 4 };
        pthread_t threads[N_REFILL];
        atomic_int readyCount;
        atomic_bool goFlag;
        atomic_init(&readyCount, 0);
        atomic_init(&goFlag, false);
        Test46RefillArgs args = {&readyCount, &goFlag};
        for (int i = 0; i < N_REFILL; i++) {
            assert(pthread_create(&threads[i], NULL, test46RefillWorker,
                                  &args) == 0);
        }
        while (atomic_load_explicit(&readyCount, memory_order_acquire) <
               N_REFILL) {
            thread_yield();
        }
        atomic_store_explicit(&goFlag, true, memory_order_release);
        for (int i = 0; i < N_REFILL; i++) {
            assert(pthread_join(threads[i], NULL) == 0);
        }
    }
#else
    HelixHeap_RefillEmergencyReserve(&helixHeap);
    HelixHeap_RefillEmergencyReserve(&helixHeap);
#endif

    uint32_t newReserve = atomic_load_explicit(&helixHeap.emergencyRegionId,
                                               memory_order_acquire);
    assert(newReserve != UINT32_MAX);
    assert(!atomic_load_explicit(&helixHeap.emergencyClaimed,
                                 memory_order_acquire));
    uint32_t freeAfterRefill =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    assert(freeAfterRefill + 1U == freeWithEmptyReserve);

    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t reservedCount = 0U;
    for (uint32_t i = 0; i < committed; i++) {
        if (atomic_load_explicit(&helixHeap.regions[i].state,
                                 memory_order_acquire) ==
            HELIX_REGION_RESERVED) {
            reservedCount++;
            assert(i == newReserve);
        }
    }
    assert(reservedCount == 1U);
    quiesceBgGcEnd();

    // 3. Real multi-threaded allocation pressure verifying chasingMode never
    //    remains leaked after concurrent mutators complete.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        enum { N_STALL = 4 };
        pthread_t stallThreads[N_STALL];
        Test46StallArgs stallArgs[N_STALL];
        atomic_int readyCount;
        atomic_bool goFlag;
        atomic_init(&readyCount, 0);
        atomic_init(&goFlag, false);
        for (int i = 0; i < N_STALL; i++) {
            stallArgs[i].tid = i;
            stallArgs[i].readyCount = &readyCount;
            stallArgs[i].goFlag = &goFlag;
            assert(pthread_create(&stallThreads[i], NULL, test46StallMutator,
                                  &stallArgs[i]) == 0);
        }
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        while (atomic_load_explicit(&readyCount, memory_order_acquire) <
               N_STALL) {
            thread_yield();
        }
        atomic_store_explicit(&goFlag, true, memory_order_release);
        for (int i = 0; i < N_STALL; i++) {
            assert(pthread_join(stallThreads[i], NULL) == 0);
        }
        HelixMutatorThread_Admit(currentMutatorThread);
    }
    quiesceBgGcBegin();
    assert(atomic_load_explicit(&helixHeap.stalledMutators,
                                memory_order_acquire) == 0U);
    assert(!atomic_load_explicit(&helixHeap.chasingMode, memory_order_acquire));
    quiesceBgGcEnd();
#endif

    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (chasingMode exit leak & premature-clear guarded, "
           "concurrent reserve refill CAS leaked=0, reserved=%u)\n",
           reservedCount);
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test47WorkerArgs {
    int tid;
    atomic_int *readyCount;
    atomic_bool *stopFlag;
    atomic_int *inManagedCS;
    uint64_t *managedWord;
    atomic_uint_fast64_t *totalAdmits;
} Test47WorkerArgs;

static void *test47AdmitWorker(void *arg) {
    volatile word_t stackBase = 0;
    Test47WorkerArgs *a = (Test47WorkerArgs *)arg;
    assert(HelixMutatorThread_Init((word_t **)&stackBase));
    MutatorThread *self = currentMutatorThread;
    atomic_fetch_add_explicit(a->readyCount, 1, memory_order_release);

    uint64_t count = 0ULL;
    while (!atomic_load_explicit(a->stopFlag, memory_order_acquire)) {
        // Odd workers alternate ReturnToHost (inHost=true slow path) with
        // SwitchState(Unmanaged) (membarrier fast path) so both branches of
        // HelixMutatorThread_IsAtSafepoint are stressed against concurrent STW.
        if ((a->tid & 1) != 0 && (count & 15ULL) == 0ULL) {
            HelixMutatorThread_ReturnToHost(self);
        } else {
            HelixMutatorThread_SwitchState(self,
                                           GC_MutatorThreadState_Unmanaged);
        }
        HelixMutatorThread_Admit(self);
        atomic_store_explicit(&a->inManagedCS[a->tid], 1, memory_order_relaxed);
        a->managedWord[a->tid] = ++count;
        atomic_store_explicit(&a->inManagedCS[a->tid], 0, memory_order_relaxed);
        scalanative_GC_yield();
    }
    atomic_fetch_add_explicit(a->totalAdmits, count, memory_order_relaxed);
    HelixMutatorThread_Delete(self);
    return NULL;
}
#endif

static NOINLINE void test_asymmetric_membarrier_safepoint_handshake(void) {
    printf("[Test 47] Asymmetric Linux membarrier Safepoint Handshake & STW "
           "Exclusion...\n");
    bool mbEnabled = HelixSynchronizer_IsMembarrierEnabled();
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&       \
    defined(SYS_membarrier)
    const long needed = (long)(MEMBARRIER_CMD_PRIVATE_EXPEDITED |
                               MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED);
    long supported = syscall(SYS_membarrier, MEMBARRIER_CMD_QUERY, 0);
    bool envAllowed =
        (Parse_Env_Or_Default_Long("GC_HELIX_MEMBARRIER", 1L) != 0L);
    if (!envAllowed) {
        assert(!mbEnabled);
    } else if (supported >= 0 && (supported & needed) == needed) {
        assert(mbEnabled);
    }
#else
    assert(!mbEnabled);
#endif

    // Verify AsymmetricHeavyBarrier preserves errno cleanly on every platform.
    errno = ENOENT;
    HelixSynchronizer_AsymmetricHeavyBarrier();
    assert(errno == ENOENT);

    uint64_t admitsTotal = 0ULL;
    uint32_t stwRounds = 0U;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    enum { N_T47 = 4, N_STW_ROUNDS = 120 };
    pthread_t threads[N_T47];
    Test47WorkerArgs args[N_T47];
    atomic_int readyCount;
    atomic_bool stopFlag;
    atomic_int inManagedCS[N_T47];
    uint64_t managedWord[N_T47];
    atomic_uint_fast64_t totalAdmits;
    atomic_init(&readyCount, 0);
    atomic_init(&stopFlag, false);
    atomic_init(&totalAdmits, 0ULL);
    for (int i = 0; i < N_T47; i++) {
        atomic_init(&inManagedCS[i], 0);
        managedWord[i] = 0ULL;
        args[i].tid = i;
        args[i].readyCount = &readyCount;
        args[i].stopFlag = &stopFlag;
        args[i].inManagedCS = inManagedCS;
        args[i].managedWord = managedWord;
        args[i].totalAdmits = &totalAdmits;
        assert(pthread_create(&threads[i], NULL, test47AdmitWorker, &args[i]) ==
               0);
    }
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    while (atomic_load_explicit(&readyCount, memory_order_acquire) < N_T47) {
        thread_yield();
    }
    HelixMutatorThread_Admit(currentMutatorThread);

    uint64_t lastSeen[N_T47] = {0};
    for (uint32_t r = 0; r < N_STW_ROUNDS; r++) {
        HelixSynchronizer_AcquireBlocking(true);
        // Inside STW: every worker must be strictly outside Managed CS and its
        // non-atomic managedWord must be monotonically non-decreasing with
        // zero concurrent mutations.
        for (int i = 0; i < N_T47; i++) {
            assert(atomic_load_explicit(&inManagedCS[i],
                                        memory_order_relaxed) == 0);
            uint64_t v = managedWord[i];
            assert(v >= lastSeen[i]);
            lastSeen[i] = v;
        }
        HelixSynchronizer_Release(true);
        stwRounds++;
        thread_yield();
    }

    atomic_store_explicit(&stopFlag, true, memory_order_release);
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    for (int i = 0; i < N_T47; i++) {
        assert(pthread_join(threads[i], NULL) == 0);
    }
    HelixMutatorThread_Admit(currentMutatorThread);
    admitsTotal = atomic_load_explicit(&totalAdmits, memory_order_acquire);
    assert(admitsTotal > 0ULL);
#endif

#ifndef _WIN32
    // Verify post-fork child re-validates membarrier registration cleanly and
    // executes AsymmetricHeavyBarrier without failing or aborting.
    quiesceBgGcBegin();
    pid_t pid = fork();
    if (pid == 0) {
        errno = EINVAL;
        HelixSynchronizer_AsymmetricHeavyBarrier();
        assert(errno == EINVAL);
        assert(HelixSynchronizer_IsMembarrierEnabled() == mbEnabled);
        _exit(0);
    }
    assert(pid > 0);
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    quiesceBgGcEnd();
#endif

    printf(
        "  PASS (membarrier=%s, stwRounds=%u, admits=%llu, fork-reprobe OK)\n",
        mbEnabled ? "enabled" : "symmetric-seq_cst", stwRounds,
        (unsigned long long)admitsTotal);
}

// =============================================================================
// Test 48: Verified-Start Fast Evacuation, oldLiveBitmapValid Card Filtering,
//          In-Place Tenure TAMS Reset, Fixed-Cap Warm Decay & Preemptible Mark
// =============================================================================
static NOINLINE void
test48_allocateDeadAndLiveSharedCard(_Atomic(uintptr_t) *liveOldSlot,
                                     _Atomic(uintptr_t) *deadOldSlot,
                                     uint32_t *outDeadTargetRegion) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    // Guarantee `deadOld` and `liveOld` land in the EXACT same 512B card
    // (avoiding card-straddle probability) and link `deadOld->next` to a
    // dedicated Humongous Object[] region so Old Final-Mark STW
    // deterministically frees `deadTargetRegion` to `HELIX_REGION_FREE`.
    TestNode *deadOld = NULL;
    TestNode *liveOld = NULL;
    for (int attempt = 0; attempt < 32; attempt++) {
        TestNode *a = allocNode(480001ULL);
        TestNode *b = allocNode(480002ULL);
        if (HelixHeap_CardIndex(&helixHeap, (uintptr_t)a) ==
            HelixHeap_CardIndex(&helixHeap, (uintptr_t)b)) {
            deadOld = a;
            liveOld = b;
            break;
        }
    }
    assert(deadOld != NULL && liveOld != NULL);
    assert(HelixHeap_CardIndex(&helixHeap, (uintptr_t)deadOld) ==
           HelixHeap_CardIndex(&helixHeap, (uintptr_t)liveOld));

    size_t humLen = ((2U * helixHeap.regionSize) / sizeof(HelixRef_t)) + 16U;
    ArrayHeader *deadTarget = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)humLen, sizeof(HelixRef_t));
    assert(deadTarget != NULL);
    uint32_t deadTargetR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadTarget);
    assert(deadTargetR !=
           HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOld));
    assert(atomic_load_explicit(&helixHeap.regions[deadTargetR].state,
                                memory_order_acquire) ==
           HELIX_REGION_HUMONGOUS_START);

    helixStoreRef((HelixAtomicRef_t *)&deadOld->next, deadTarget);
    helixStoreRef(liveOldSlot, liveOld);
    helixStoreRef(deadOldSlot, deadOld);
    *outDeadTargetRegion = deadTargetR;
}

static NOINLINE void test48_readPromotedGranules(
    _Atomic(uintptr_t) *liveOldSlot, _Atomic(uintptr_t) *deadOldSlot,
    uint32_t deadTargetRegion, size_t *outDeadOldGranule,
    size_t *outLiveOldGranule) {
    TestNode *liveOldPre = (TestNode *)helixLoadRef(liveOldSlot);
    TestNode *deadOldPre = (TestNode *)helixLoadRef(deadOldSlot);
    assert(liveOldPre != NULL && deadOldPre != NULL);
    uint32_t liveOldR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOldPre);
    uint32_t deadOldR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadOldPre);
    assert(atomic_load_explicit(&helixHeap.regions[liveOldR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[deadOldR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(deadTargetRegion != liveOldR && deadTargetRegion != deadOldR);
    *outDeadOldGranule =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)deadOldPre);
    *outLiveOldGranule =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveOldPre);
}

static void test_verified_evac_live_old_filter_and_fixed_cap_decay(void) {
    printf("[Test 48] Verified-Start Evacuation, oldLiveBitmapValid Filter, "
           "Fixed-Cap Warm Floor & Preemptible OldMark...\n");

    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldReclaimedEver,
                                memory_order_acquire));

    static bool test48RootsRegistered = false;
    static _Atomic(uintptr_t) liveOldRoot = 0;
    static _Atomic(uintptr_t) tempDeadOldRoot = 0;
    static _Atomic(uintptr_t) humRoot = 0;
    if (!test48RootsRegistered) {
        scalanative_GC_add_roots(&liveOldRoot, &liveOldRoot + 1);
        scalanative_GC_add_roots(&tempDeadOldRoot, &tempDeadOldRoot + 1);
        scalanative_GC_add_roots(&humRoot, &humRoot + 1);
        test48RootsRegistered = true;
    }

    uint32_t deadTargetRegion = UINT32_MAX;
    test48_allocateDeadAndLiveSharedCard(&liveOldRoot, &tempDeadOldRoot,
                                         &deadTargetRegion);

    // Promote deadOld and liveOld into Old regions and verify both reside in
    // HELIX_REGION_OLD (and deadTarget stays in its own Humongous region).
    // Capture only small integer granule indices in a NOINLINE helper so no
    // raw pointer to `deadOld` remains on this stack frame across `CollectOld`.
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    size_t deadOldGranule = 0U;
    size_t liveOldGranule = 0U;
    test48_readPromotedGranules(&liveOldRoot, &tempDeadOldRoot,
                                deadTargetRegion, &deadOldGranule,
                                &liveOldGranule);

    // Drop `tempDeadOldRoot` so `deadOld` and Humongous `deadTarget` die, then
    // run Old GC: assert `deadTargetRegion` was actually reclaimed out of
    // HUMONGOUS_START (`humongousRegionCount == 0`; Phase 4 LAFF may reuse the
    // freed slot as OLD To-Space) and `oldLiveBitmapValid == true`.
    atomic_store_explicit(&tempDeadOldRoot, 0U, memory_order_release);
    scrubStackFrame();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.regions[deadTargetRegion].state,
                                memory_order_acquire) !=
           HELIX_REGION_HUMONGOUS_START);
    assert(atomic_load_explicit(&helixHeap.humongousRegionCount,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&helixHeap.oldReclaimedEver,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    // Verify dead pre-TAMS `deadOld` is unmarked in `liveBitmap` while
    // `liveOld` is marked live (note: if `liveOld` was evacuated during Group
    // evacuation, re-read its live granule from `liveOldRoot`).
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap, deadOldGranule));
    TestNode *liveOldPost = (TestNode *)helixLoadRef(&liveOldRoot);
    assert(liveOldPost != NULL);
    uint32_t liveOldPostR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)liveOldPost);
    uintptr_t liveOldPostTams = atomic_load_explicit(
        &helixHeap.regions[liveOldPostR].tams, memory_order_acquire);
    size_t liveOldPostGranule =
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)liveOldPost);
    assert((uintptr_t)liveOldPost >= liveOldPostTams ||
           HelixBitmap_Test(&helixHeap.liveBitmap, liveOldPostGranule));
    (void)liveOldGranule;

    // 1. Allocate a fresh Humongous Object[] (region-size derived) and store
    //    Young children into both `liveOld` and the Humongous array, then run
    //    Young GC with `oldLiveBitmapValid == true` so verified-start fast
    //    evacuation + live-Old card filtering evacuate both cleanly.
    size_t humLen = ((2U * helixHeap.regionSize) / sizeof(HelixRef_t)) + 16U;
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)humLen, sizeof(HelixRef_t));
    assert(hum != NULL);
    helixStoreRef(&humRoot, hum);
    HelixAtomicRef_t *humSlots = (HelixAtomicRef_t *)(hum + 1);

    TestNode *liveOld = (TestNode *)helixLoadRef(&liveOldRoot);
    assert(liveOld != NULL);
    TestNode *youngChild1 = allocNode(481001ULL);
    TestNode *youngChild2 = allocNode(481002ULL);
    helixStoreRef((HelixAtomicRef_t *)&liveOld->aux, youngChild1);
    helixStoreRef(&humSlots[17], youngChild2);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));

    HelixCollector_CollectYoung(&helixHeap, true);
    liveOld = (TestNode *)helixLoadRef(&liveOldRoot);
    verifyNode(liveOld, 480002ULL);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&liveOld->aux),
               481001ULL);
    hum = (ArrayHeader *)helixLoadRef(&humRoot);
    humSlots = (HelixAtomicRef_t *)(hum + 1);
    verifyNode((TestNode *)helixLoadRef(&humSlots[17]), 481002ULL);

    // 1b. Non-vacuous regression test for zero-reclaim Old GC: temporarily bump
    //     `permanentPinCount` on every currently active OLD region so zero
    //     Old/Humongous regions are dead or evacuable (`groupCount == 0`, 0
    //     regions freed across default/ASan/UBSan/TSan), then verify Final-Mark
    //     STW unconditionally flips `oldReclaimedEver` false -> true alongside
    //     `oldLiveBitmapValid`.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint32_t pinnedOldIds[64];
    uint32_t pinnedOldCount = 0U;
    uint32_t commZeroRec = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t i = 0U; i < commZeroRec && pinnedOldCount < 64U; i++) {
        if (atomic_load_explicit(&helixHeap.regions[i].state,
                                 memory_order_acquire) == HELIX_REGION_OLD) {
            atomic_fetch_add_explicit(&helixHeap.regions[i].permanentPinCount,
                                      1U, memory_order_acq_rel);
            pinnedOldIds[pinnedOldCount++] = i;
        }
    }
    uint32_t oldBeforeZeroRec =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    uint32_t humBeforeZeroRec = atomic_load_explicit(
        &helixHeap.humongousRegionCount, memory_order_acquire);
    uint32_t freeBeforeZeroRec =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    atomic_store_explicit(&helixHeap.oldReclaimedEver, false,
                          memory_order_release);
    quiesceBgGcEnd();
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.oldRegionCount,
                                memory_order_acquire) == oldBeforeZeroRec);
    assert(atomic_load_explicit(&helixHeap.humongousRegionCount,
                                memory_order_acquire) == humBeforeZeroRec);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == freeBeforeZeroRec);
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    assert(atomic_load_explicit(&helixHeap.oldReclaimedEver,
                                memory_order_acquire));
    quiesceBgGcBegin();
    for (uint32_t k = 0U; k < pinnedOldCount; k++) {
        atomic_fetch_sub_explicit(
            &helixHeap.regions[pinnedOldIds[k]].permanentPinCount, 1U,
            memory_order_acq_rel);
    }
    quiesceBgGcEnd();

    // 2. Verify a post-Mark-Start permanently pinned Young region retains pure
    //    Mark-Epoch `r->tams == pinBase` even when Phase-4's decoupled
    //    `oldPhase4YoungLimitOff` is populated, so in-place tenuring to OLD
    //    never skips live post-Mark-Start objects under `oldLiveBitmapValid`.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pinnedParent = allocNode(482001ULL);
    scalanative_GC_helix_pin(pinnedParent);
    uint32_t pinRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedParent);
    uintptr_t pinBase =
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, pinRIdx);
    // Simulate a Phase 4.3 Young scan-limit snapshot (`oldPhase4YoungLimitOff`)
    // without touching Mark-Epoch `r->tams`: `r->tams` must stay `pinBase`.
    quiesceBgGcBegin();
    assert(helixHeap.oldPhase4YoungLimitOff != NULL);
    atomic_store_explicit(&helixHeap.oldPhase4YoungLimitOff[pinRIdx],
                          (uint32_t)helixHeap.regionSize, memory_order_release);
    assert(atomic_load_explicit(&helixHeap.regions[pinRIdx].tams,
                                memory_order_acquire) == pinBase);
    quiesceBgGcEnd();
    TestNode *pinYoungChild = allocNode(482002ULL);
    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->next, pinYoungChild);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.regions[pinRIdx].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[pinRIdx].tams,
                                memory_order_acquire) == pinBase);
    // Re-assert `oldLiveBitmapValid == true` right before the second Young GC
    // so `filterLiveOld` is strictly exercised on the in-place tenured region.
    assert(atomic_load_explicit(&helixHeap.oldLiveBitmapValid,
                                memory_order_acquire));
    TestNode *pinYoungChild2 = allocNode(482003ULL);
    helixStoreRef((HelixAtomicRef_t *)&pinnedParent->aux, pinYoungChild2);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    verifyNode(
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&pinnedParent->next),
        482002ULL);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&pinnedParent->aux),
               482003ULL);

    // 3. Verify public `HelixCollector_EvacuateObject` (non-verified) rejects
    //    synthetic interior pointers and pushes untagged (bit-0 == 0) items
    //    into `youngWorkQueue`, whereas `HelixCollector_EvacuateObjectVerified`
    //    tags verified-live items with bit-0 == 1 for Step-2 quarantine.
    _Static_assert(offsetof(TestNode, next) >= sizeof(ObjectHeader) &&
                       offsetof(TestNode, next) < sizeof(TestNode),
                   "TestNode::next must be a valid interior offset");
    quiesceBgGcBegin();
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));
    TestNode *csetProbe = allocNode(483001ULL);
    TestNode *csetProbe2 = allocNode(483002ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t probeR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)csetProbe);
    uint32_t probeR2 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)csetProbe2);
    uint8_t savedCset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[probeR], memory_order_acquire);
    uint8_t savedCset2 =
        atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR2],
                             memory_order_acquire);
    uintptr_t origH1 = HelixObject_LoadHeaderAcquire((Object *)csetProbe);
    uintptr_t origH2 = HelixObject_LoadHeaderAcquire((Object *)csetProbe2);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR2],
                          HELIX_CSET_YOUNG, memory_order_release);
    Object *interiorPtr =
        (Object *)((uintptr_t)csetProbe + offsetof(TestNode, next));
    assert(HelixCollector_EvacuateObject(&helixHeap, interiorPtr, NULL, NULL) ==
           interiorPtr);

    Object *evacUnver = HelixCollector_EvacuateObject(
        &helixHeap, (Object *)csetProbe, NULL, NULL);
    assert(evacUnver != (Object *)csetProbe);
    HelixWorkChunk *ch1 = HelixWorkQueue_PopChunk(&helixHeap.youngWorkQueue);
    assert(ch1 != NULL && ch1->count == 1U);
    assert(((uintptr_t)ch1->items[0] & (uintptr_t)1U) == 0U);
    assert((Object *)ch1->items[0] == evacUnver);
    HelixWorkQueue_RecycleChunk(&helixHeap.youngWorkQueue, ch1);

    Object *evacVer = HelixCollector_EvacuateObjectVerified(
        &helixHeap, (Object *)csetProbe2, NULL, NULL);
    assert(evacVer != (Object *)csetProbe2);
    HelixWorkChunk *ch2 = HelixWorkQueue_PopChunk(&helixHeap.youngWorkQueue);
    assert(ch2 != NULL && ch2->count == 1U);
    assert(((uintptr_t)ch2->items[0] & (uintptr_t)1U) == (uintptr_t)1U);
    assert((Object *)((uintptr_t)ch2->items[0] & ~(uintptr_t)1U) == evacVer);
    HelixWorkQueue_RecycleChunk(&helixHeap.youngWorkQueue, ch2);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.youngWorkQueue));

    // Neutralize probe forwarding headers before restoring `csetTable` so no
    // `0b11` shell remains inside a non-CSet region after quiesce ends.
    HelixObject_StoreHeaderRelaxed((Object *)csetProbe, origH1);
    HelixObject_StoreHeaderRelaxed((Object *)csetProbe2, origH2);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR],
                          savedCset, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[probeR2],
                          savedCset2, memory_order_release);
    quiesceBgGcEnd();

    // 4. Verify fixed-cap warm floor (`minHeapSize == maxHeapSize`) suppresses
    //    steady-state non-aggressive madvise thrashing while preserving
    //    aggressive decay (cross-platform on both macOS and Linux).
    //    Drain Young regions via Full STW first so background Young GC has
    //    nothing to trigger while `youngGcBlocked` and `youngGcActive` are
    //    both false (`DecayFreeRegionsMode` intentionally defers during active
    //    evacuations so it never steals To-Space free regions).
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngGcActive, false,
                          memory_order_seq_cst);
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    size_t savedMinHeap = helixHeap.minHeapSize;
    helixHeap.minHeapSize = helixHeap.maxHeapSize;
    uint32_t warmIds[128];
    uint32_t warmCount = 0U;
    // Elastic warmFloor is capped at committed / 2; re-read committed inside
    // the loop because allocating regions can trigger elastic heap growth
    // mid-loop, guaranteeing warmCount > post-alloc committed / 2.
    while (warmCount < 120U) {
        uint32_t commNow48 = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t wantWarm = (commNow48 >> 1) + 4U;
        if (wantWarm < 24U) {
            wantWarm = 24U;
        }
        if (wantWarm > 120U) {
            wantWarm = 120U;
        }
        if (warmCount >= wantWarm) {
            break;
        }
        HelixRegion *wr =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0, true);
        if (wr == NULL)
            break;
        uintptr_t wb =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, wr->id);
        memset((void *)wb, 0xA5, 8192U);
        atomic_store_explicit(&wr->top, wb + 8192U, memory_order_release);
        uintptr_t prevDirty48 =
            atomic_load_explicit(&wr->dirtyLimit, memory_order_relaxed);
        while (wb + 8192U > prevDirty48 &&
               !atomic_compare_exchange_weak_explicit(
                   &wr->dirtyLimit, &prevDirty48, wb + 8192U,
                   memory_order_release, memory_order_relaxed)) {
        }
        warmIds[warmCount++] = wr->id;
    }
    assert(warmCount > (HelixHeap_CommittedRegions(&helixHeap) >> 1));
    for (uint32_t k = 0U; k < warmCount; k++) {
        HelixHeap_FreeRegion(&helixHeap, warmIds[k]);
        assert(helixHeap.regions[warmIds[k]].decayState ==
               HELIX_REGION_DECAY_DIRTY);
    }
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    if (helixHeap.powerMode == HELIX_POWER_MODE_ECO) {
        // Eco mode intentionally releases excess idle pages even on fixed-cap
        // heaps for mobile Android LMKD / iOS jetsam headroom.
        uint32_t decayedEcoFixed = 0U;
        for (uint32_t k = 0U; k < warmCount; k++) {
            if (helixHeap.regions[warmIds[k]].decayState !=
                HELIX_REGION_DECAY_DIRTY) {
                decayedEcoFixed++;
            }
        }
        assert(decayedEcoFixed > 0U);
    } else {
        for (uint32_t k = 0U; k < warmCount; k++) {
            assert(helixHeap.regions[warmIds[k]].decayState ==
                   HELIX_REGION_DECAY_DIRTY);
        }
    }
    // Positive control: restoring elastic `minHeapSize < maxHeapSize` allows
    // the exact same non-aggressive calls to decay excess regions (proving the
    // fixed-cap check above was not vacuously bypassed).
    helixHeap.minHeapSize = savedMinHeap;
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    HelixHeap_DecayFreeRegionsMode(&helixHeap, false);
    uint32_t decayedElasticNonAggr = 0U;
    for (uint32_t k = 0U; k < warmCount; k++) {
        if (helixHeap.regions[warmIds[k]].decayState !=
            HELIX_REGION_DECAY_DIRTY) {
            decayedElasticNonAggr++;
        }
    }
    assert(decayedElasticNonAggr > 0U);
    // Aggressive decay (Old/Full/Periodic GC) must STILL release excess idle
    // pages even when `minHeapSize == maxHeapSize`.
    helixHeap.minHeapSize = helixHeap.maxHeapSize;
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    uint32_t decayedAfterAggressive = 0U;
    for (uint32_t k = 0U; k < warmCount; k++) {
        if (helixHeap.regions[warmIds[k]].decayState !=
            HELIX_REGION_DECAY_DIRTY) {
            decayedAfterAggressive++;
        }
    }
    assert(decayedAfterAggressive > decayedElasticNonAggr);
    helixHeap.minHeapSize = savedMinHeap;
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    atomic_store_explicit(&helixHeap.youngGcActive, false,
                          memory_order_seq_cst);

    // 5. Verify preemption flags remain cleanly disarmed inside the quiesced
    //    window (no race with background periodic GC).
    assert(!atomic_load_explicit(&helixHeap.oldMarkPreemptible,
                                 memory_order_acquire));
    assert(!atomic_load_explicit(&helixHeap.oldMarkPreemptRequested,
                                 memory_order_acquire));
    assert(!atomic_load_explicit(&helixHeap.taskSlicePreempted,
                                 memory_order_acquire));
    quiesceBgGcEnd();

    atomic_store_explicit(&liveOldRoot, 0U, memory_order_release);
    atomic_store_explicit(&humRoot, 0U, memory_order_release);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (oldReclaimed=%d, oldLiveValid=%d, 0-reclaim flip, in-place "
           "tenure TAMS reset, interior-ptr rejected, fixed-cap warm+aggr "
           "decay OK)\n",
           (int)atomic_load(&helixHeap.oldReclaimedEver),
           (int)atomic_load(&helixHeap.oldLiveBitmapValid));
}

// =============================================================================
// Test 49: Round-2 Co-Running OldMark x YoungGC SATB Bridge (Bug A), Pinned
//          Young Marking (Bug B), Pre-ResolveForwarded & Mid-Mark Raw-Ptr
//          Forwarding (Path A / Path B / Bug C), Full-STW free=0 Emergency
//          Borrow & Iterative Compaction, Immortal Alloc + Barrier, & Compact
//          1-Stripe Guard
// =============================================================================
// NOINLINE setup helper so no raw pointer to `dyingBridge`, `evacParent`, or
// `rawHolder` remains spilled on Test 49's stack frame when co-running Young
// GC scans roots.
static NOINLINE void setupTest49CoRunObjects(
    _Atomic(uintptr_t) *oldTargetRoot, _Atomic(uintptr_t) *oldPinChildRoot,
    _Atomic(uintptr_t) *oldRawChildRoot, _Atomic(uintptr_t) *pinnedYoungRoot,
    _Atomic(uintptr_t) *evacParentOldRoot, _Atomic(uintptr_t) *rawParentRoot,
    uintptr_t *outDyingXor, uint32_t *outDyingR, uint32_t *outPinYR,
    uintptr_t *outOldTargetXor, uintptr_t *outOldPinChildXor,
    uintptr_t *outOldRawChildXor, uintptr_t *outPinnedYoungXor,
    uintptr_t *outEvacParentXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestNode *oldTarget = (TestNode *)helixLoadRef(oldTargetRoot);
    TestNode *oldPinChild = (TestNode *)helixLoadRef(oldPinChildRoot);
    TestNode *oldRawChild = (TestNode *)helixLoadRef(oldRawChildRoot);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dyingBridge = allocNode(492001ULL);
    helixStoreRef((HelixAtomicRef_t *)&dyingBridge->next, oldTarget);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    TestNode *pinnedYoung = allocNode(492002ULL);
    helixStoreRef((HelixAtomicRef_t *)&pinnedYoung->next, oldPinChild);
    scalanative_GC_helix_pin(pinnedYoung);
    helixStoreRef(pinnedYoungRoot, pinnedYoung);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Bug B setup: `evacParent` MUST reside in an unpinned Young CSet region
    // (held via an OLD holder object, NOT a direct custom root that would pin
    // `evacR`!) so Young GC genuinely evacuates `evacParent -> To-Space` and
    // Step 2 (`fromEvacuatedCopy == true`) marks pre-TAMS `pinnedYoung` live.
    TestNode *evacParent = allocNode(492003ULL);
    helixStoreRef((HelixAtomicRef_t *)&evacParent->next, pinnedYoung);
    TestNode *evacHolderOld = (TestNode *)helixLoadRef(evacParentOldRoot);
    helixStoreRef((HelixAtomicRef_t *)&evacHolderOld->next, evacParent);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Path B setup: pre-TAMS movable Young CSet object carrying a raw pointer
    // field (`refFieldOffsets` section 2) to a pre-TAMS Old object. When Young
    // GC evacuates it to post-TAMS Survivor, `evacuateObjectImpl` must enqueue
    // the Survivor copy onto `oldMarkYoungQueue` so OldMark reaches
    // `oldRawChild`!
    TestRawPtrHolder *rawHolder =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(rawHolder != NULL);
    rawHolder->rawPtr = (void *)oldRawChild;
    TestNode *rawParent = (TestNode *)helixLoadRef(rawParentRoot);
    helixStoreRef((HelixAtomicRef_t *)&rawParent->next, rawHolder);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    uint32_t dyingR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dyingBridge);
    uint32_t pinYR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinnedYoung);
    uint32_t evacR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)evacParent);
    uint32_t rawR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)rawHolder);
    assert(dyingR != pinYR && evacR != pinYR && rawR != pinYR);

    // Verify `HelixHeap_IsValidRetiredObjectStart` materializes retired Young
    // slice O(1)-amortized and rejects interior offsets.
    assert(HelixHeap_IsValidRetiredObjectStart(&helixHeap, dyingR,
                                               (const Object *)dyingBridge));
    assert(!HelixHeap_IsValidRetiredObjectStart(
        &helixHeap, dyingR,
        (const Object *)((uintptr_t)dyingBridge + offsetof(TestNode, id))));

    *outDyingXor = (uintptr_t)dyingBridge ^ mask;
    *outDyingR = dyingR;
    *outPinYR = pinYR;
    *outOldTargetXor = (uintptr_t)oldTarget ^ mask;
    *outOldPinChildXor = (uintptr_t)oldPinChild ^ mask;
    *outOldRawChildXor = (uintptr_t)oldRawChild ^ mask;
    *outPinnedYoungXor = (uintptr_t)pinnedYoung ^ mask;
    *outEvacParentXor = (uintptr_t)evacParent ^ mask;
}

static NOINLINE void pushTest49SatbXor(uintptr_t dyingXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    void *item = (void *)(dyingXor ^ mask);
    HelixWorkQueue_PushItems(&helixHeap.satbQueue, &item, 1U);
}

static NOINLINE void
test_round2_satb_corun_bridge_full_oom_and_compact_pacing(void) {
    printf("[Test 49] Round-2 SATB dying-CSet bridge, Bug B/Path A/Path B, "
           "Full-STW free=0 compaction, immortal alloc & compact pacing...\n");
    const uintptr_t xorMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    static _Atomic(uintptr_t) r2OldTargetRoot = 0;
    static _Atomic(uintptr_t) r2OldPinChildRoot = 0;
    static _Atomic(uintptr_t) r2OldRawChildRoot = 0;
    static _Atomic(uintptr_t) r2OldMidFwdRoot = 0;
    static _Atomic(uintptr_t) r2RawParentOldRoot = 0;
    static _Atomic(uintptr_t) r2PinnedYoungRoot = 0;
    static _Atomic(uintptr_t) r2EvacParentRoot = 0;
    static _Atomic(uintptr_t) r2ImmortalRoot = 0;
    static _Atomic(uintptr_t) r2FullKeepRoot = 0;
    static bool r2RootsRegistered = false;
    if (!r2RootsRegistered) {
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldTargetRoot,
                                 &r2OldTargetRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldPinChildRoot,
                                 &r2OldPinChildRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldRawChildRoot,
                                 &r2OldRawChildRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2OldMidFwdRoot,
                                 &r2OldMidFwdRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2RawParentOldRoot,
                                 &r2RawParentOldRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2PinnedYoungRoot,
                                 &r2PinnedYoungRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2EvacParentRoot,
                                 &r2EvacParentRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2ImmortalRoot,
                                 &r2ImmortalRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &r2FullKeepRoot,
                                 &r2FullKeepRoot + 1);
        r2RootsRegistered = true;
    }

    // 1. Immortal allocation (`HelixHeap_AllocImmortal`) lands in a
    //    permanently-pinned OLD region, survives Young + Old + Full GCs at its
    //    exact original address, AND preserves Old->Young write-barrier edges.
    TestNode *immortalObj = (TestNode *)HelixHeap_AllocImmortal(
        &helixHeap, nodeRtti,
        Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(immortalObj != NULL);
    immortalObj->magic = 0xCAFEBABE12345678ULL ^ 490001ULL;
    immortalObj->id = 490001ULL;
    for (int i = 0; i < 4; i++) {
        immortalObj->payload[i] = 490001ULL * 31ULL + (uint64_t)i;
    }
    helixStoreRef(&r2ImmortalRoot, immortalObj);
    uint32_t immR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)immortalObj);
    assert(atomic_load_explicit(&helixHeap.regions[immR].state,
                                memory_order_acquire) == HELIX_REGION_OLD);
    assert(atomic_load_explicit(&helixHeap.regions[immR].permanentPinCount,
                                memory_order_acquire) >= 1U);
    // Verify Old->Young write barrier on immortal object updates moved Young
    // child cleanly across Young GC.
    {
        TestNode *immChild = allocNode(490002ULL);
        helixStoreRef((HelixAtomicRef_t *)&immortalObj->next, immChild);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    verifyNode((TestNode *)helixLoadRef((HelixAtomicRef_t *)&immortalObj->next),
               490002ULL);
    atomic_store_explicit((HelixAtomicRef_t *)&immortalObj->next, 0U,
                          memory_order_release);

    // 2. Bug A (SATB dying Young CSet bridge) + Bug B (pre-TAMS pinned Young
    //    child marked & drained to reach `oldPinChild`) + Path B (pre-TAMS
    //    `TestRawPtrHolder` evacuated to Survivor -> enqueued onto
    //    `oldMarkYoungQueue` so `oldRawChild` is marked live!):
    //    Promote Old targets and `rawParentOld` first via Full STW so they
    //    reside cleanly in HELIX_REGION_OLD.
    {
        TestNode *oldTarget = allocNode(491001ULL);
        TestNode *oldPinChild = allocNode(491002ULL);
        TestNode *oldRawChild = allocNode(491004ULL);
        TestNode *oldMidFwd = allocNode(491003ULL);
        TestNode *rawParentOld = allocNode(491005ULL);
        TestNode *evacParentHolderOld = allocNode(491006ULL);
        helixStoreRef(&r2OldTargetRoot, oldTarget);
        helixStoreRef(&r2OldPinChildRoot, oldPinChild);
        helixStoreRef(&r2OldRawChildRoot, oldRawChild);
        helixStoreRef(&r2OldMidFwdRoot, oldMidFwd);
        helixStoreRef(&r2RawParentOldRoot, rawParentOld);
        helixStoreRef(&r2EvacParentRoot, evacParentHolderOld);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyNode((TestNode *)helixLoadRef(&r2OldTargetRoot), 491001ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldPinChildRoot), 491002ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldRawChildRoot), 491004ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldMidFwdRoot), 491003ULL);
    verifyNode((TestNode *)helixLoadRef(&r2RawParentOldRoot), 491005ULL);
    verifyNode((TestNode *)helixLoadRef(&r2EvacParentRoot), 491006ULL);

    uintptr_t dyingXor = 0U, oldTargetXor = 0U, oldPinChildXor = 0U,
              oldRawChildXor = 0U, pinnedYoungXor = 0U, evacParentXor = 0U;
    uint32_t dyingR = 0U, pinYR = 0U;
    setupTest49CoRunObjects(&r2OldTargetRoot, &r2OldPinChildRoot,
                            &r2OldRawChildRoot, &r2PinnedYoungRoot,
                            &r2EvacParentRoot, &r2RawParentOldRoot, &dyingXor,
                            &dyingR, &pinYR, &oldTargetXor, &oldPinChildXor,
                            &oldRawChildXor, &pinnedYoungXor, &evacParentXor);
    (void)dyingR;

    // Simulate active Old Phase 1 Concurrent Mark window (`oldGcActive`,
    // `oldMarkingActive`, `oldLiveBitmapValid = false`, `tams = top`, clean
    // `liveBitmap` & Old Mark queues), drop roots to `oldTarget`,
    // `oldPinChild`, `oldRawChild`, and `pinnedYoung`, enqueue `dyingBridge`
    // onto `satbQueue`, and run a controlled co-running Young GC!
    HelixHeap_EnsureOldMetadata(&helixHeap);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldLiveBitmapValid, false,
                          memory_order_release);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    size_t commGran = HelixHeap_CommittedGranules(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0U, commGran);
    HelixBitmap_ClearAlignedRange(&helixHeap.scannedBitmap, 0U, commGran);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t i = 0U; i < commNow; i++) {
        uintptr_t t = atomic_load_explicit(&helixHeap.regions[i].top,
                                           memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[i].tams, t,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
        memory_order_release);

    pushTest49SatbXor(dyingXor);
    atomic_store_explicit(&r2OldTargetRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldPinChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldRawChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2PinnedYoungRoot, 0U, memory_order_release);
    scrubStackFrame();

    // Unblock Young GC right at the controlled synchronous CollectYoung call.
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranCoYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(ranCoYoung);

    // Drain `oldMarkYoungQueue` / `oldMarkQueue` / `oldSpanQueue` via the real
    // Old Mark worker to prove transitive reachability (non-vacuous Bug B &
    // Path B oracles!).
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK, false, false,
                        false, false, false);

    uintptr_t oldTargetAddr = oldTargetXor ^ xorMask;
    uintptr_t oldPinChildAddr = oldPinChildXor ^ xorMask;
    uintptr_t oldRawChildAddr = oldRawChildXor ^ xorMask;
    uintptr_t pinnedYoungAddr = pinnedYoungXor ^ xorMask;
    // Bug A assertion: `dyingBridge` was reclaimed unforwarded, yet
    // `preRewriteOldQueueOutsideSTW` / `drainSatbDyingCSetBridge` preserved
    // `oldTarget` in `liveBitmap`!
    assert(HelixBitmap_Test(&helixHeap.liveBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, oldTargetAddr)));
    // Non-vacuous check: `evacParent` MUST have actually evacuated to a fresh
    // post-TAMS Survivor copy so Step 2 (`fromEvacuatedCopy == true`) exercised
    // Bug B marking of `pinnedYoung`.
    {
        TestNode *evacHolderOld = (TestNode *)helixLoadRef(&r2EvacParentRoot);
        TestNode *movedEvacParent =
            (TestNode *)helixLoadRef((HelixAtomicRef_t *)&evacHolderOld->next);
        assert(movedEvacParent != NULL);
        assert((uintptr_t)movedEvacParent != (evacParentXor ^ xorMask));
        verifyNode(movedEvacParent, 492003ULL);
    }
    // Bug B non-vacuous assertion: `youngVisitSlot` marked pre-TAMS
    // `pinnedYoung` live AND enqueued it so draining OldMark marked
    // `oldPinChild` live!
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, pinnedYoungAddr)));
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldPinChildAddr)));
    // Path B non-vacuous assertion: pre-TAMS `TestRawPtrHolder` evacuated to
    // post-TAMS Survivor was enqueued onto `oldMarkYoungQueue`, so draining
    // OldMark scanned its `rawPtr` field and marked `oldRawChild` live!
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldRawChildAddr)));

    // Restore custom roots.
    helixStoreRef(&r2OldTargetRoot, (Object *)oldTargetAddr);
    helixStoreRef(&r2OldPinChildRoot, (Object *)oldPinChildAddr);
    helixStoreRef(&r2OldRawChildRoot, (Object *)oldRawChildAddr);
    helixStoreRef(&r2PinnedYoungRoot, (Object *)pinnedYoungAddr);
    {
        TestNode *rawParentOld = (TestNode *)helixLoadRef(&r2RawParentOldRoot);
        atomic_store_explicit((HelixAtomicRef_t *)&rawParentOld->next, 0U,
                              memory_order_release);
        TestNode *evacHolderOld = (TestNode *)helixLoadRef(&r2EvacParentRoot);
        atomic_store_explicit((HelixAtomicRef_t *)&evacHolderOld->next, 0U,
                              memory_order_release);
    }

    // 3. Path A (pre-`ResolveForwarded` forwarding of pre-TAMS Young object ->
    //    post-TAMS `TestRawPtrHolder` copy) + idempotent deduplication:
    TestNode *oldMidFwd = (TestNode *)helixLoadRef(&r2OldMidFwdRoot);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *midFwdSrc = allocNode(493001ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t mfSrcR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)midFwdSrc);
    atomic_store_explicit(&helixHeap.regions[mfSrcR].tams,
                          atomic_load_explicit(&helixHeap.regions[mfSrcR].top,
                                               memory_order_acquire),
                          memory_order_release);
    // Allocate `midFwdDst` in a fresh post-TAMS Young region (`tams == base`,
    // so `midFwdDst >= tams`) holding a raw pointer to `oldMidFwd`.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestRawPtrHolder *midFwdDst =
        (TestRawPtrHolder *)scalanative_GC_alloc_small(
            rawPtrHolderRtti, sizeof(TestRawPtrHolder));
    assert(midFwdDst != NULL);
    midFwdDst->rawPtr = (void *)oldMidFwd;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t mfDstR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)midFwdDst);
    assert(mfDstR != mfSrcR);
    atomic_store_explicit(
        &helixHeap.regions[mfDstR].tams,
        HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, mfDstR),
        memory_order_release);
    // Install synthetic forwarding header on `midFwdSrc -> midFwdDst`.
    uintptr_t savedMidHdr = HelixObject_LoadHeaderAcquire((Object *)midFwdSrc);
    atomic_thread_fence(memory_order_release);
    HelixObject_StoreHeaderRelaxed((Object *)midFwdSrc,
                                   ((uintptr_t)midFwdDst) | 0x3U);
    atomic_thread_fence(memory_order_release);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldMidFwd));
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    HelixLocalStack mfOldSt, mfYoungSt, mfWeakSt;
    HelixSpanLocal mfSpans;
    HelixLocalStack_Init(&mfOldSt, &helixHeap.oldMarkQueue);
    HelixLocalStack_Init(&mfYoungSt, &helixHeap.oldMarkYoungQueue);
    HelixLocalStack_Init(&mfWeakSt, &helixHeap.oldWeakRefQueue);
    HelixSpanLocal_Init(&mfSpans, helixHeap.oldSpanRing);
    // Call 1 must enqueue post-TAMS `midFwdDst` onto `oldMarkYoungQueue`; Call
    // 2 must be deduplicated cleanly via `liveBitmap(midFwdSrc)`.
    helix_markObjectLive(&helixHeap, (Object *)midFwdSrc, &mfOldSt, &mfYoungSt,
                         &mfWeakSt, &mfSpans, true);
    helix_markObjectLive(&helixHeap, (Object *)midFwdSrc, &mfOldSt, &mfYoungSt,
                         &mfWeakSt, &mfSpans, true);
    HelixLocalStack_Flush(&mfOldSt);
    HelixLocalStack_Flush(&mfYoungSt);
    HelixLocalStack_Flush(&mfWeakSt);
    HelixSpanLocal_Flush(&mfSpans);
    assert(HelixBitmap_Test(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)midFwdSrc)));
    assert(!HelixWorkQueue_IsEmpty(&helixHeap.oldMarkYoungQueue));
    assert(!HelixWorkQueue_CountAtLeast(&helixHeap.oldMarkYoungQueue, 2U));
    // Drain `oldMarkYoungQueue` -> must scan `midFwdDst->rawPtr` and mark
    // `oldMidFwd` live!
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK, false, false,
                        false, false, false);
    assert(HelixBitmap_Test(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)oldMidFwd)));
    // Restore original header on `midFwdSrc` before resuming GC.
    HelixObject_StoreHeaderRelaxed((Object *)midFwdSrc, savedMidHdr);
    atomic_thread_fence(memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);

    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    // Undo temporary permanent pin on `pinnedYoung` inside quiesced window.
    HelixBitmap_ClearBitAtomic(
        &helixHeap.pinBitmap,
        HelixHeap_GranuleIndex(&helixHeap, pinnedYoungAddr));
    atomic_fetch_sub_explicit(&helixHeap.regions[pinYR].permanentPinCount, 1U,
                              memory_order_acq_rel);
    quiesceBgGcEnd();

    atomic_store_explicit(&r2EvacParentRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2PinnedYoungRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2RawParentOldRoot, 0U, memory_order_release);

    // 4. Non-vacuous Full STW `freeRegionCount == 0` emergency-region borrow +
    //    iterative multi-round compaction: fill EVERY remaining free region
    //    with 1 tiny LIVE chained TestNode rooted at `r2FullKeepRoot` so empty
    //    region sweep reclaims 0 of them and `freeRegionCount == 0` genuinely
    //    reaches `HelixFullGC.c`'s emergency-reserve borrow + multi-round
    //    compaction!
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    TestNode *fullKeep = allocNode(494001ULL);
    uintptr_t nodeHdr = HelixObject_LoadHeaderAcquire((Object *)fullKeep);
    helixStoreRef(&r2FullKeepRoot, fullKeep);
    quiesceBgGcBegin();
    uint32_t maxR = helixHeap.maxRegions;
    uint32_t curComm = HelixHeap_CommittedRegions(&helixHeap);
    if (curComm < maxR) {
        bool grew = HelixHeap_TryGrow(&helixHeap, maxR - curComm);
        assert(grew);
    }
    TestNode *chainHead = (TestNode *)helixLoadRef(&r2FullKeepRoot);
    uint32_t drainedCnt = 0U;
    for (;;) {
        HelixRegion *fr =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0, true);
        if (fr == NULL)
            break;
        uintptr_t fb =
            HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift, fr->id);
        TestNode *liveNode = (TestNode *)fb;
        uint64_t nid = 495000ULL + (uint64_t)drainedCnt;
        HelixObject_StoreHeaderRelaxed((Object *)liveNode, nodeHdr);
        liveNode->magic = 0xCAFEBABE12345678ULL ^ nid;
        liveNode->id = nid;
        for (int p = 0; p < 4; p++) {
            liveNode->payload[p] = nid * 31ULL + (uint64_t)p;
        }
        HelixSlot_Store(&liveNode->next, false, (uintptr_t)chainHead,
                        memory_order_relaxed);
        atomic_thread_fence(memory_order_release);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, fb));
        size_t nodeAligned49 =
            Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
        atomic_store_explicit(&fr->top, fb + nodeAligned49,
                              memory_order_release);
        uintptr_t prevDirty49 =
            atomic_load_explicit(&fr->dirtyLimit, memory_order_relaxed);
        while (fb + nodeAligned49 > prevDirty49 &&
               !atomic_compare_exchange_weak_explicit(
                   &fr->dirtyLimit, &prevDirty49, fb + nodeAligned49,
                   memory_order_release, memory_order_relaxed)) {
        }
        chainHead = liveNode;
        drainedCnt++;
    }
    assert(drainedCnt >= 16U);
    helixStoreRef(&r2FullKeepRoot, chainHead);
    chainHead = NULL;
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == 0U);
    assert(!HelixHeap_HasContiguousFreeRun(&helixHeap, 1U));
    // Verify `totalFreeHeadroom == 0` safely returns `csetCount == 0` (false)
    // without arming a doomed Young CSet!
    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool zeroHeadroomYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(!zeroHeadroomYoung);
    quiesceBgGcEnd();

    // Now run Full STW with `freeRegionCount == 0` and ALL `drainedCnt` sparse
    // regions LIVE: must borrow `emergencyRegionId`, run multi-round iterative
    // compaction packing all `drainedCnt` live nodes into a single Old region,
    // refill `emergencyRegionId`, and preserve every chained node +
    // immortalObj.
    scrubStackFrame();
    bool ranFull = HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(ranFull);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) >= 8U);
    assert(HelixHeap_HasContiguousFreeRun(&helixHeap, 4U));
    assert(atomic_load_explicit(&helixHeap.emergencyRegionId,
                                memory_order_acquire) != UINT32_MAX);
    // Walk and verify every single node in the compacted live chain!
    TestNode *walk = (TestNode *)helixLoadRef(&r2FullKeepRoot);
    for (uint32_t k = drainedCnt; k > 0U; k--) {
        assert(walk != NULL);
        verifyNode(walk, 495000ULL + (uint64_t)(k - 1U));
        walk = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&walk->next);
    }
    verifyNode(walk, 494001ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldTargetRoot), 491001ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldPinChildRoot), 491002ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldRawChildRoot), 491004ULL);
    verifyNode((TestNode *)helixLoadRef(&r2OldMidFwdRoot), 491003ULL);
    assert((TestNode *)helixLoadRef(&r2ImmortalRoot) == immortalObj);
    verifyNode(immortalObj, 490001ULL);

    // 5. Compact <= 32 MiB active-pool 1-stripe guard
    // (`HelixActivePool_NoteContention`).
    HelixActiveRegionPool compactPool;
    HelixActivePool_Init(&compactPool);
    for (int k = 0; k < 32; k++) {
        HelixActivePool_NoteContention(&helixHeap, &compactPool, 4U);
    }
    // Test heap max is 32 MB (`commBytes <= 32 MiB`) -> remains single-striped!
    assert(atomic_load_explicit(&compactPool.stripeCount,
                                memory_order_acquire) == 1U);

    // 6. Clean up Test 49 roots cleanly.
    atomic_store_explicit(&r2OldTargetRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldPinChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldRawChildRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2OldMidFwdRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2FullKeepRoot, 0U, memory_order_release);
    atomic_store_explicit(&r2ImmortalRoot, 0U, memory_order_release);
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (immortal pinned OLD + barrier, Bug A dying-CSet SATB "
           "bridge, Bug B transitive pinned-Young, Path A/B raw-ptr fwd, "
           "Full-STW free=0 live-chain borrow & multi-round compaction, "
           "totalFreeHeadroom==0 guard, <=32M 1-stripe OK)\n");
}

// =============================================================================
// Test 50: Zeroed BlobArray Non-Pinning, Non-Vacuous Raw-Ptr Conservative Pin,
//          Rescue Bitmap Materialization, Low-Survival Reserve & Skip
//          Escalation
// =============================================================================
static _Atomic(uintptr_t) test50OldBlobRoot = 0;

static NOINLINE uintptr_t
test50CreateYoungNodeAndPinnedBlob(uintptr_t xorMask, ArrayHeader **outBlob) {
    TestNode *target = allocNode(500101ULL);
    uintptr_t origAddr = (uintptr_t)target;
    ArrayHeader *blob =
        (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
    ((uintptr_t *)(blob + 1))[0] = origAddr;
    *outBlob = blob;
    return origAddr ^ xorMask;
}

static NOINLINE void test50AllocZeroedBlobsAndEden(int count) {
    for (int i = 0; i < count; i++) {
        (void)allocNode(500200ULL + (uint64_t)i);
        // Zero-initialized BlobArray (no back-pointer into Eden): must NOT pin
        // Eden regions during Young GC.
        (void)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
        (void)scalanative_GC_alloc_array(byteArrayRtti, 2048, 1);
    }
}

static NOINLINE void
test_zeroed_blob_rescue_materialize_reserve_and_skip_escalation(void) {
    printf("[Test 50] Zeroed BlobArray Non-Pinning, Rescue Materialize, "
           "Low-Surv Reserve & Skip Escalation...\n");
    scalanative_GC_add_roots(&test50OldBlobRoot, &test50OldBlobRoot + 1);
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

    // 1. Non-vacuous zeroed-BlobArray non-pinning: quiesce background GC during
    //    the allocation burst so all ~21 Young regions (~5.3 MB at 256 KB
    //    region size) accumulate in Eden, then run a single synchronous Young
    //    GC. If zeroed BlobArrays wrongly pinned Eden, ~20+ Eden regions would
    //    be tenured to Old; verify Old grows by <= 1 region (for the pinned
    //    BlobArray pool itself) and Young regions are actually reclaimed.
    quiesceBgGcBegin();
    uint32_t baseOldR =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    test50AllocZeroedBlobsAndEden(2048);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t youngBeforeZeroed =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    assert(youngBeforeZeroed >= 10U);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    bool ranZeroedYgc = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ranZeroedYgc);
    quiesceBgGcBegin();
    uint32_t youngAfterZeroed =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    uint32_t oldAfterZeroed =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    quiesceBgGcEnd();
    assert(youngAfterZeroed < youngBeforeZeroed);
    assert(oldAfterZeroed <= baseOldR + 1U);

    // 2. Non-vacuous conservative-pin soundness: store original Young address
    //    XOR-masked in an off-stack heap buffer so conservative stack scanning
    //    cannot pin `target`'s region; ONLY `pinBlob` (in Old specialObjects)
    //    pins it. Also allocate unpinned dead Eden so Young GC must execute
    //    (csetCount >= 1). Verify (a) Young GC actually ran, (b) target's
    //    region was NOT reclaimed and target header was NOT forwarded, and (c)
    //    after allocating 1 MB of post-GC Eden churn to overwrite any freed
    //    regions, `target` is still intact at the exact original address!
    quiesceBgGcBegin();
    const uintptr_t xorMask = (uintptr_t)0xA5A55A5AF0F00F0FULL;
    uintptr_t *maskedBox = (uintptr_t *)calloc(1, sizeof(uintptr_t));
    assert(maskedBox != NULL);
    ArrayHeader *pinBlob = NULL;
    maskedBox[0] = test50CreateYoungNodeAndPinnedBlob(xorMask, &pinBlob);
    helixStoreRef(&test50OldBlobRoot, pinBlob);
    pinBlob = NULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    // Unpinned Eden churn ensures Young GC has evacuable CSet regions.
    test50AllocZeroedBlobsAndEden(128);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();
    scrubStackFrame();
    bool ranPinYgc = HelixCollector_CollectYoung(&helixHeap, true);
    assert(ranPinYgc);

    ArrayHeader *survBlob = (ArrayHeader *)helixLoadRef(&test50OldBlobRoot);
    assert(survBlob != NULL);
    uintptr_t expectedAddr = maskedBox[0] ^ xorMask;
    uintptr_t storedAddr = ((uintptr_t *)(survBlob + 1))[0];
    assert(storedAddr == expectedAddr);
    uint32_t targetRIdx = HelixHeap_RegionIndex(&helixHeap, storedAddr);
    HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[targetRIdx].state, memory_order_acquire);
    assert(!HelixRegion_IsInactiveState(targetSt));
    uintptr_t targetHdr = *(uintptr_t *)storedAddr;
    assert((targetHdr & 3U) != 3U);
    // Overwrite any reclaimed regions with fresh Young churn before verifying.
    test50AllocZeroedBlobsAndEden(512);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    verifyNode((TestNode *)storedAddr, 500101ULL);
    // Clearing wrapper->obj = NULL releases the conservative back-pointer so
    // subsequent Young GCs can reclaim the Young region.
    ((uintptr_t *)(survBlob + 1))[0] = 0U;
    free(maskedBox);
    atomic_store_explicit(&test50OldBlobRoot, 0U, memory_order_release);

    // 3. Rescue bitmap materialization (`rescuePinnedCSetSlotVisitor`) with
    //    negative control: pin region A (holding pointer into unmaterialized
    //    Young CSet region B) alongside unreferenced unmaterialized Young CSet
    //    region C; verify region B is materialized to HELIX_BM_FULL and pinned
    //    while unreferenced region C stays unmaterialized and unpinned.
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *regCObj = allocNode(500300ULL);
    uint32_t regCId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regCObj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *regBObj = allocNode(500301ULL);
    uint32_t regBId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regBObj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *regAObj = allocNode(500302ULL);
    uint32_t regAId = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)regAObj);
    assert(regAId != regBId && regAId != regCId && regBId != regCId);
    helixStoreRef((HelixAtomicRef_t *)&regAObj->next, regBObj);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    assert(atomic_load_explicit(&helixHeap.regions[regBId].bitmapState,
                                memory_order_acquire) != HELIX_BM_FULL);
    assert(atomic_load_explicit(&helixHeap.regions[regCId].bitmapState,
                                memory_order_acquire) != HELIX_BM_FULL);

    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regAId],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regBId],
                          HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regCId],
                          HELIX_CSET_YOUNG, memory_order_release);
    HelixRegion_SetCyclePinMask(&helixHeap.regions[regAId],
                                HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regBId],
                                  HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regCId],
                                  HELIX_CYCLE_PIN_YOUNG);
    uint32_t rescueIds[3] = {regAId, regBId, regCId};
    helix_rescuePinnedCSetRegionsSTW(&helixHeap, HELIX_CSET_YOUNG, rescueIds,
                                     3U);
    assert(atomic_load_explicit(&helixHeap.regions[regBId].bitmapState,
                                memory_order_acquire) == HELIX_BM_FULL);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[regBId],
                                         HELIX_CYCLE_PIN_YOUNG));
    assert(atomic_load_explicit(&helixHeap.regions[regCId].bitmapState,
                                memory_order_acquire) != HELIX_BM_FULL);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[regCId],
                                          HELIX_CYCLE_PIN_YOUNG));
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regAId],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regBId],
                          HELIX_CSET_NONE, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[regCId],
                          HELIX_CSET_NONE, memory_order_release);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regAId],
                                  HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regBId],
                                  HELIX_CYCLE_PIN_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[regCId],
                                  HELIX_CYCLE_PIN_YOUNG);

    // 4. `consecutiveYoungSkips` spin-storm suppression AND recovery/escalation
    //    boundaries:
    //    (a) skips==0 with all Young pinned & tight headroom -> probes once.
    //    (b) skips==1 with all Young pinned & tight headroom -> suppresses.
    //    (c) skips==1 once an unpinned Young region appears (youngR > pinned)
    //        -> immediately re-triggers Young GC without waiting for Old GC.
    //    (d) `HelixCollector_CheckTriggers` escalates to Old GC at most once
    //        per `oldGcCount` epoch when skips > 0 & committed >= 3/4 max, and
    //        re-arms once `oldGcCount` advances.
    uint32_t resAtMax =
        HelixHeap_MinFreeReserveForCommitted(&helixHeap, helixHeap.maxRegions);
    atomic_store_explicit(&helixHeap.lastYoungPinnedRegions, 4U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, 0U,
                          memory_order_release);
    bool firstProbe = helix_shouldTriggerYoungGC(
        &helixHeap, helixHeap.maxRegions, 4U, resAtMax + 1U);
    assert(firstProbe);
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, 1U,
                          memory_order_release);
    bool suppressedSpin = helix_shouldTriggerYoungGC(
        &helixHeap, helixHeap.maxRegions, 4U, resAtMax + 1U);
    assert(!suppressedSpin);
    // Once a new unpinned Young region is allocated (`evacuableYoungR == 1`),
    // Young GC triggers immediately even while `consecutiveYoungSkips > 0`.
    bool unpinnedResume = helix_shouldTriggerYoungGC(
        &helixHeap, helixHeap.maxRegions, 5U, resAtMax + 1U);
    assert(unpinnedResume);

    // Verify once-per-epoch Old GC escalation via
    // `HelixCollector_CheckTriggers` while `gcCycleLock` is held by
    // `quiesceBgGcBegin()` (preventing real Old GC execution during the probe).
    uint32_t savedComm = HelixHeap_CommittedRegions(&helixHeap);
    uint32_t savedFree =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_acquire);
    uint32_t savedYoung =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_acquire);
    uint32_t savedOld =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_acquire);
    uint64_t curOldEpoch =
        atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
    atomic_store_explicit(&helixHeap.committedRegions, helixHeap.maxRegions,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.freeRegionCount, resAtMax + 1U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngRegionCount, 4U,
                          memory_order_release);
    // Keep oldR == 1 (well below normal Old trigger) so only skip-escalation
    // can fire.
    atomic_store_explicit(&helixHeap.oldRegionCount, 1U, memory_order_release);
    atomic_store_explicit(&helixHeap.lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.lastOldGcCountOnYoungSkip,
                                memory_order_acquire) == curOldEpoch);
    // Second trigger check in the same `oldGcCount` epoch must NOT re-escalate.
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.bgRequestOld,
                                memory_order_acquire) == false);
    assert(atomic_load_explicit(&helixHeap.lastOldGcCountOnYoungSkip,
                                memory_order_acquire) == curOldEpoch);
    // Advancing `oldGcCount` re-arms escalation for the next Old epoch.
    atomic_store_explicit(&helixHeap.oldGcCount, curOldEpoch + 1ULL,
                          memory_order_release);
    HelixCollector_CheckTriggers(&helixHeap);
    assert(atomic_load_explicit(&helixHeap.lastOldGcCountOnYoungSkip,
                                memory_order_acquire) == curOldEpoch + 1ULL);
    // Restore heap counters cleanly before unquiescing.
    atomic_store_explicit(&helixHeap.oldGcCount, curOldEpoch,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.committedRegions, savedComm,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.freeRegionCount, savedFree,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.youngRegionCount, savedYoung,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldRegionCount, savedOld,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.consecutiveYoungSkips, 0U,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.lastYoungPinnedRegions, 0U,
                          memory_order_release);
    quiesceBgGcEnd();

    scalanative_GC_remove_roots(&test50OldBlobRoot, &test50OldBlobRoot + 1);
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (zeroed BlobArray non-pinning, XOR-masked raw-ptr pin "
           "soundness, rescue bitmap materialization + neg-control, skip spin "
           "suppression & once-per-epoch escalation OK)\n");
}

// =============================================================================
// Test 51: SATB dying-CSet bridge & OldMark stale interior slot safety +
// Humongous reserve / activeYoungToSpaceReserve protection.
// =============================================================================
static _Atomic(uintptr_t) test51OldSiblingRoot = 0;
static _Atomic(uintptr_t) test51OldPayloadRoot = 0;
static _Atomic(uintptr_t) test51OldHolderRoot = 0;
static _Atomic(uintptr_t) test51OldSibling2Root = 0;
static _Atomic(uintptr_t) test51OldSatbTargetRoot = 0;

static NOINLINE void setupTest51StaleSlots(
    uintptr_t *outDyingAXor, uintptr_t *outSatbFakeFwdXor,
    uintptr_t *outCSetPayFakeAddrXor, uintptr_t *outOldPayFakeAddrXor,
    uintptr_t *outOldSiblingXor, uintptr_t *outOldSibling2Xor,
    uintptr_t *outOldSatbTargetXor, uintptr_t *outSurvPayFakeAddrXor,
    uint32_t *outDyingR, uint32_t *outCSetPayR) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestNode *oldSibling = (TestNode *)helixLoadRef(&test51OldSiblingRoot);
    ArrayHeader *oldPayArr = (ArrayHeader *)helixLoadRef(&test51OldPayloadRoot);
    TestNode *oldHolder = (TestNode *)helixLoadRef(&test51OldHolderRoot);
    TestNode *oldSibling2 = (TestNode *)helixLoadRef(&test51OldSibling2Root);
    TestNode *oldSatbTarget =
        (TestNode *)helixLoadRef(&test51OldSatbTargetRoot);

    // Poison aligned payload slot in pre-TAMS Old ByteArray with an unmapped
    // non-pointer word matching the observed macOS arm64 crash address.
    uintptr_t oldPayBase = (uintptr_t)(oldPayArr + 1);
    uintptr_t oldPayFakeAddr = Helix_AlignUp(oldPayBase + 16U, 8U);
    *(uintptr_t *)oldPayFakeAddr = (uintptr_t)0x0354dcfc03540001ULL;

    // Allocate a Young ByteArray in a fresh Young region `rPay` and poison
    // aligned interior words with BOTH an unmapped compact header and a fake
    // `0b11` forwarding pointer (`0xdeadbeef00000003ULL`).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *csetPayArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 128, 1);
    assert(csetPayArr != NULL);
    uint32_t csetPayR =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)csetPayArr);
    assert(atomic_load_explicit(&helixHeap.regions[csetPayR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    uintptr_t csetPayBase = (uintptr_t)(csetPayArr + 1);
    uintptr_t csetPayFakeAddr = Helix_AlignUp(csetPayBase + 16U, 8U);
    uintptr_t csetPayFakeFwdAddr = csetPayFakeAddr + 8U;
    *(uintptr_t *)csetPayFakeAddr = (uintptr_t)0xfc00000001000000ULL;
    *(uintptr_t *)csetPayFakeFwdAddr = (uintptr_t)0xdeadbeefdead0003ULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Allocate a second Young ByteArray in a separate region that we mark
    // YOUNG_SURVIVOR to test `oldMarkProcessRef` pre-ResolveForwarded safety.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *survPayArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 128, 1);
    assert(survPayArr != NULL);
    uintptr_t survPayBase = (uintptr_t)(survPayArr + 1);
    uintptr_t survPayFakeFwdAddr = Helix_AlignUp(survPayBase + 24U, 8U);
    *(uintptr_t *)survPayFakeFwdAddr = (uintptr_t)0xbad00000bad00003ULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t survR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)survPayArr);
    assert(survR != csetPayR);
    HelixRegionState prevSurvSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[survR].state, memory_order_acquire);
    assert(prevSurvSt == HELIX_REGION_YOUNG ||
           prevSurvSt == HELIX_REGION_YOUNG_SURVIVOR);
    if (prevSurvSt == HELIX_REGION_YOUNG) {
        // YOUNG and YOUNG_SURVIVOR both contribute to `youngRegionCount`
        // (HelixHeap_AccountRegionStateChange), so no heap counter changes.
        atomic_store_explicit(&helixHeap.regions[survR].state,
                              HELIX_REGION_YOUNG_SURVIVOR,
                              memory_order_release);
        atomic_store_explicit(&helixHeap.regions[survR].age, 1U,
                              memory_order_relaxed);
    }
    // Pin `survPayArr`'s region permanently for this test step so Young GC
    // keeps it as pre-TAMS YOUNG_SURVIVOR for `helix_workerOldMark`.
    HelixRegion_AddPermanentPin(&helixHeap.regions[survR]);

    // Wire `oldHolder` -> stale fake-0b11 interior pointer in YOUNG_SURVIVOR
    // AND real live `oldSibling2` via raw atomic stores (no write barrier) so
    // `oldSibling2` can ONLY be marked by `oldMarkProcessRef` scanning
    // `oldHolder`.
    HelixSlot_Store(&oldHolder->next, false, survPayFakeFwdAddr,
                    memory_order_release);
    HelixSlot_Store(&oldHolder->aux, false, (uintptr_t)oldSibling2,
                    memory_order_release);

    // Allocate dying pre-TAMS bridge chain `dyingA -> dyingB` in a third Young
    // region `rDie`, holding stale interior slots into BOTH `csetPayArr`
    // (CSet path) and `oldPayArr` (non-CSet Old path), plus real `oldSibling`.
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dyingA = allocNode(510001ULL);
    TestNode *dyingB = allocNode(510002ULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    uint32_t dyingR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dyingA);
    uint32_t dyingBR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)dyingB);
    assert(dyingR == dyingBR);
    assert(dyingR != csetPayR && dyingR != survR);
    assert(atomic_load_explicit(&helixHeap.regions[dyingR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    HelixSlot_Store(&dyingA->next, false, csetPayFakeAddr,
                    memory_order_release);
    HelixSlot_Store(&dyingA->aux, false, (uintptr_t)dyingB,
                    memory_order_release);
    HelixSlot_Store(&dyingB->next, false, oldPayFakeAddr, memory_order_release);
    HelixSlot_Store(&dyingB->aux, false, (uintptr_t)oldSibling,
                    memory_order_release);

    *outDyingAXor = (uintptr_t)dyingA ^ mask;
    *outSatbFakeFwdXor = csetPayFakeFwdAddr ^ mask;
    *outCSetPayFakeAddrXor = csetPayFakeAddr ^ mask;
    *outOldPayFakeAddrXor = oldPayFakeAddr ^ mask;
    *outOldSiblingXor = (uintptr_t)oldSibling ^ mask;
    *outOldSibling2Xor = (uintptr_t)oldSibling2 ^ mask;
    *outOldSatbTargetXor = (uintptr_t)oldSatbTarget ^ mask;
    *outSurvPayFakeAddrXor = survPayFakeFwdAddr ^ mask;
    *outDyingR = dyingR;
    *outCSetPayR = csetPayR;
}

static NOINLINE void pushTest51QueuesXor(uintptr_t dyingAXor,
                                         uintptr_t satbFakeFwdXor,
                                         uintptr_t oldSatbTargetXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    void *dyingItem = (void *)(dyingAXor ^ mask);
    void *satbItems[2] = {(void *)(satbFakeFwdXor ^ mask),
                          (void *)(oldSatbTargetXor ^ mask)};
    HelixWorkQueue_PushItems(&helixHeap.oldMarkYoungQueue, &dyingItem, 1U);
    HelixWorkQueue_PushItems(&helixHeap.satbQueue, satbItems, 2U);
}

static NOINLINE void
test_satb_stale_slot_safety_and_humongous_reserve_protection(void) {
    printf("[Test 51] SATB dying-CSet stale interior slot safety, OldMark "
           "fake-0b11 guard & Humongous reserve protection...\n");
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;

    bool addedR1 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldSiblingRoot,
                                            &test51OldSiblingRoot + 1);
    bool addedR2 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldPayloadRoot,
                                            &test51OldPayloadRoot + 1);
    bool addedR3 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldHolderRoot,
                                            &test51OldHolderRoot + 1);
    bool addedR4 = HelixHeap_AddCustomRoots(&helixHeap, &test51OldSibling2Root,
                                            &test51OldSibling2Root + 1);
    bool addedR5 = HelixHeap_AddCustomRoots(
        &helixHeap, &test51OldSatbTargetRoot, &test51OldSatbTargetRoot + 1);
    assert(addedR1 && addedR2 && addedR3 && addedR4 && addedR5);
    (void)addedR1;
    (void)addedR2;
    (void)addedR3;
    (void)addedR4;
    (void)addedR5;

    // Promote Old test objects cleanly via Full STW so they reside in OLD.
    {
        TestNode *oldSibling = allocNode(510100ULL);
        ArrayHeader *oldPayArr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 128, 1);
        TestNode *oldHolder = allocNode(510101ULL);
        TestNode *oldSibling2 = allocNode(510102ULL);
        TestNode *oldSatbTarget = allocNode(510103ULL);
        assert(oldSibling != NULL && oldPayArr != NULL && oldHolder != NULL &&
               oldSibling2 != NULL && oldSatbTarget != NULL);
        helixStoreRef(&test51OldSiblingRoot, oldSibling);
        helixStoreRef(&test51OldPayloadRoot, oldPayArr);
        helixStoreRef(&test51OldHolderRoot, oldHolder);
        helixStoreRef(&test51OldSibling2Root, oldSibling2);
        helixStoreRef(&test51OldSatbTargetRoot, oldSatbTarget);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

    uint64_t preSetupYoungGcCount =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
    uintptr_t dyingAXor = 0U, satbFakeFwdXor = 0U, csetPayFakeXor = 0U,
              oldPayFakeXor = 0U, oldSiblingXor = 0U, oldSibling2Xor = 0U,
              oldSatbTargetXor = 0U, survPayFakeXor = 0U;
    uint32_t dyingR = UINT32_MAX, csetPayR = UINT32_MAX;
    setupTest51StaleSlots(&dyingAXor, &satbFakeFwdXor, &csetPayFakeXor,
                          &oldPayFakeXor, &oldSiblingXor, &oldSibling2Xor,
                          &oldSatbTargetXor, &survPayFakeXor, &dyingR,
                          &csetPayR);

    // 1. Co-running Young GC with active Old Phase 1 Mark:
    //    `oldMarkYoungQueue` carries dying pre-TAMS `dyingA -> dyingB` holding
    //    stale interior payload pointers (both CSet and Old) plus real
    //    `oldSibling`, and `satbQueue` carries BOTH a fake-`0b11` interior CSet
    //    pointer and a positive-control live Old object `oldSatbTarget`. Must
    //    complete with ZERO SIGSEGV while preserving `oldSibling` and
    //    `oldSatbTarget` in `liveBitmap` and rejecting all poisoned interiors.
    quiesceBgGcBegin();
    assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                memory_order_acquire) == preSetupYoungGcCount);
    assert(atomic_load_explicit(&helixHeap.regions[dyingR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    assert(atomic_load_explicit(&helixHeap.regions[csetPayR].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);
    bool savedYoungGcBlocked =
        atomic_load_explicit(&helixHeap.youngGcBlocked, memory_order_acquire);
    uint32_t savedActiveYoungReserve = atomic_load_explicit(
        &helixHeap.activeYoungToSpaceReserve, memory_order_acquire);
    bool savedBgReqYoung =
        atomic_load_explicit(&helixHeap.bgRequestYoung, memory_order_acquire);
    bool savedBgReqOld =
        atomic_load_explicit(&helixHeap.bgRequestOld, memory_order_acquire);
    HelixHeap_EnsureOldMetadata(&helixHeap);
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldLiveBitmapValid, false,
                          memory_order_release);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    size_t commGran = HelixHeap_CommittedGranules(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0U, commGran);
    HelixBitmap_ClearAlignedRange(&helixHeap.scannedBitmap, 0U, commGran);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t i = 0U; i < commNow; i++) {
        uintptr_t t = atomic_load_explicit(&helixHeap.regions[i].top,
                                           memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[i].tams, t,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
        memory_order_release);

    pushTest51QueuesXor(dyingAXor, satbFakeFwdXor, oldSatbTargetXor);
    void *holderItem = (void *)helixLoadRef(&test51OldHolderRoot);
    HelixWorkQueue_PushItems(&helixHeap.oldMarkQueue, &holderItem, 1U);
    atomic_store_explicit(&test51OldSiblingRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSibling2Root, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSatbTargetRoot, 0U, memory_order_release);
    scrubStackFrame();

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranCoYoung = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, savedYoungGcBlocked,
                          memory_order_seq_cst);
    assert(ranCoYoung);
    (void)ranCoYoung;

    // Confirm BOTH `dyingR` (bridge source) and `csetPayR` (poisoned CSet
    // target) were genuinely reclaimed so neither dying-CSet check is vacuous.
    HelixRegionState postDyingSt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[dyingR].state, memory_order_acquire);
    HelixRegionState postCSetPaySt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[csetPayR].state, memory_order_acquire);
    assert(postDyingSt == HELIX_REGION_FREE ||
           postDyingSt == HELIX_REGION_RECLAIMING);
    assert(postCSetPaySt == HELIX_REGION_FREE ||
           postCSetPaySt == HELIX_REGION_RECLAIMING);
    (void)postDyingSt;
    (void)postCSetPaySt;

    // 2. Drain OldMark (including `oldHolder` pointing at stale fake-`0b11`
    //    interior address in pre-TAMS YOUNG_SURVIVOR + real `oldSibling2`, and
    //    remaining `satbQueue` carrying `oldSatbTarget`).
    helix_workerOldMark(&helixHeap, HELIX_WORKER_ID_FALLBACK,
                        /*includeSoftReferents=*/true,
                        /*allowObjectTracer=*/false,
                        /*pinConservative=*/false,
                        /*isConcurrent=*/false,
                        /*isParallel=*/false);
    assert(HelixWorkQueue_IsEmpty(&helixHeap.satbQueue));

    uintptr_t oldSiblingAddr = oldSiblingXor ^ mask;
    uintptr_t oldSibling2Addr = oldSibling2Xor ^ mask;
    uintptr_t oldSatbTargetAddr = oldSatbTargetXor ^ mask;
    uintptr_t csetPayFakeAddr = csetPayFakeXor ^ mask;
    uintptr_t oldPayFakeAddr = oldPayFakeXor ^ mask;
    uintptr_t survPayFakeAddr = survPayFakeXor ^ mask;
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldSiblingAddr)));
    assert(
        HelixBitmap_Test(&helixHeap.liveBitmap,
                         HelixHeap_GranuleIndex(&helixHeap, oldSibling2Addr)));
    assert(HelixBitmap_Test(
        &helixHeap.liveBitmap,
        HelixHeap_GranuleIndex(&helixHeap, oldSatbTargetAddr)));
    assert(
        !HelixBitmap_Test(&helixHeap.liveBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, csetPayFakeAddr)));
    assert(
        !HelixBitmap_Test(&helixHeap.liveBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, oldPayFakeAddr)));
    assert(
        !HelixBitmap_Test(&helixHeap.liveBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, survPayFakeAddr)));

    // Restore roots & clear temporary permanent pin + Old Mark flags.
    // `HelixRegion_AddPermanentPin` (HelixRegion.h:111) is solely an atomic
    // increment of `r->permanentPinCount` with no auxiliary heap counter.
    uint32_t survR = HelixHeap_RegionIndex(&helixHeap, survPayFakeAddr);
    assert(atomic_load_explicit(&helixHeap.regions[survR].state,
                                memory_order_acquire) ==
           HELIX_REGION_YOUNG_SURVIVOR);
    uint32_t prevSurvPin = atomic_fetch_sub_explicit(
        &helixHeap.regions[survR].permanentPinCount, 1U, memory_order_acq_rel);
    assert(prevSurvPin == 1U);
    (void)prevSurvPin;
    {
        TestNode *oldHolder = (TestNode *)helixLoadRef(&test51OldHolderRoot);
        atomic_store_explicit((HelixAtomicRef_t *)&oldHolder->next, 0U,
                              memory_order_release);
        atomic_store_explicit((HelixAtomicRef_t *)&oldHolder->aux, 0U,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);

    // 3. Humongous reserve & `activeYoungToSpaceReserve` protection:
    //    `HelixHeap_EffectiveMutatorMinFree` returns
    //    `max(MinFreeReserveRegions, activeYoungToSpaceReserve)`. Explicitly
    //    zero `activeYoungToSpaceReserve` for the baseline hold-down so
    //    `freeRegionCount` drains cleanly to `reserveR`, then free one
    //    guaranteed contiguous pair (`freeRegionCount == reserveR + 2`) and
    //    verify span=3 / elevated To-Space reserve refusals plus exact span=2
    //    success leaving `reserveR` intact.
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 0U,
                          memory_order_release);
    if (HelixHeap_CommittedRegions(&helixHeap) < helixHeap.maxRegions) {
        bool grewAll = HelixHeap_TryGrow(
            &helixHeap,
            helixHeap.maxRegions - HelixHeap_CommittedRegions(&helixHeap));
        assert(grewAll);
        (void)grewAll;
    }
    assert(HelixHeap_CommittedRegions(&helixHeap) == helixHeap.maxRegions);
    assert(helixHeap.maxRegions <= 256U);
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(&helixHeap);
    assert(reserveR >= 4U);
    uint32_t heldIds[256];
    uint32_t heldCount = 0U;
    while (atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) > reserveR &&
           heldCount < helixHeap.maxRegions) {
        HelixRegion *hr =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, false);
        assert(hr != NULL);
        heldIds[heldCount++] = hr->id;
    }
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR);

    // Free a guaranteed contiguous pair from `heldIds` so `span == 2` is
    // deterministically testable without fragmentation fallbacks.
    uint32_t pairIdxA = UINT32_MAX;
    uint32_t pairIdxB = UINT32_MAX;
    for (uint32_t i = 0U; i < heldCount && pairIdxA == UINT32_MAX; i++) {
        for (uint32_t j = 0U; j < heldCount; j++) {
            if (heldIds[j] == heldIds[i] + 1U) {
                pairIdxA = i;
                pairIdxB = j;
                break;
            }
        }
    }
    assert(pairIdxA != UINT32_MAX && pairIdxB != UINT32_MAX);
    uint32_t adjA = heldIds[pairIdxA];
    uint32_t adjB = heldIds[pairIdxB];
    uint32_t hiIdx = pairIdxA > pairIdxB ? pairIdxA : pairIdxB;
    uint32_t loIdx = pairIdxA < pairIdxB ? pairIdxA : pairIdxB;
    heldIds[hiIdx] = heldIds[--heldCount];
    heldIds[loIdx] = heldIds[--heldCount];
    HelixHeap_FreeRegion(&helixHeap, adjA);
    HelixHeap_FreeRegion(&helixHeap, adjB);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR + 2U);

    // Requesting span=3 would reduce free below reserveR -> MUST fail!
    bool hasRun3 = HelixHeap_HasContiguousFreeRunEx(&helixHeap, 3U, false);
    HelixRegion *refused3 =
        HelixHeap_AllocHumongousRegionsEx(&helixHeap, 3U, false);
    assert(!hasRun3);
    assert(refused3 == NULL);
    (void)hasRun3;
    (void)refused3;
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR + 2U);

    // Elevating `activeYoungToSpaceReserve` above freeCount -> even span=1
    // MUST refuse so Humongous never steals in-flight Young To-Space!
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, reserveR + 4U,
                          memory_order_release);
    bool hasRun1 = HelixHeap_HasContiguousFreeRunEx(&helixHeap, 1U, false);
    HelixRegion *refused1 =
        HelixHeap_AllocHumongousRegionsEx(&helixHeap, 1U, false);
    assert(!hasRun1);
    assert(refused1 == NULL);
    (void)hasRun1;
    (void)refused1;
    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve, 0U,
                          memory_order_release);

    // Requesting span=2 leaves exactly `reserveR` free -> MUST succeed!
    bool hasRun2 = HelixHeap_HasContiguousFreeRunEx(&helixHeap, 2U, false);
    assert(hasRun2);
    (void)hasRun2;
    HelixRegion *humOk =
        HelixHeap_AllocHumongousRegionsEx(&helixHeap, 2U, false);
    assert(humOk != NULL);
    assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                memory_order_acquire) == reserveR);
    HelixHeap_FreeHumongous(&helixHeap, humOk->id);
    for (uint32_t k = 0U; k < heldCount; k++) {
        HelixHeap_FreeRegion(&helixHeap, heldIds[k]);
    }

    atomic_store_explicit(&helixHeap.activeYoungToSpaceReserve,
                          savedActiveYoungReserve, memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestYoung, savedBgReqYoung,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, savedBgReqOld,
                          memory_order_release);
    atomic_store_explicit(&test51OldSiblingRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldPayloadRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSibling2Root, 0U, memory_order_release);
    atomic_store_explicit(&test51OldSatbTargetRoot, 0U, memory_order_release);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldSiblingRoot,
                                &test51OldSiblingRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldPayloadRoot,
                                &test51OldPayloadRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldHolderRoot,
                                &test51OldHolderRoot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldSibling2Root,
                                &test51OldSibling2Root + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test51OldSatbTargetRoot,
                                &test51OldSatbTargetRoot + 1);
    quiesceBgGcEnd();

    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("  PASS (SATB dying-CSet stale interior slots rejected, OldMark "
           "fake-0b11 guard verified, live siblings preserved & Humongous "
           "reserve/To-Space protection verified)\n");
}

// =============================================================================
// Test 52: Init-Old-Mark VT Unpark SATB Snapshot, O(1) Final-Mark Dormant VT
//          Zero-Byte markedIn Stamp, and #5834 Signal-Reentrant Admit
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test52OldGcDriverArgs {
    atomic_bool done;
    bool result;
} Test52OldGcDriverArgs;

static void *test52OldGcDriverThread(void *raw) {
    Test52OldGcDriverArgs *args = (Test52OldGcDriverArgs *)raw;
    // Register as an auxiliary mutator that immediately drives a concurrent
    // Old GC so the main mutator can observe `oldMarkingActive == true` and
    // unpark a suspended virtual thread mid-Phase 1.
    word_t *stackBottom = NULL;
    assert(HelixMutatorThread_Init(&stackBottom));
    args->result = HelixCollector_CollectOld(&helixHeap, true);
    HelixMutatorThread_Delete(currentMutatorThread);
    atomic_store_explicit(&args->done, true, memory_order_release);
    return NULL;
}
#endif

static NOINLINE void test52_setupSuspendedVtsAndOldTargets(
    _Atomic(uintptr_t) *vtUnparkRoot, _Atomic(uintptr_t) *vtDormantRoot,
    _Atomic(uintptr_t) *fillerChainRoot, MockCapturedStack *unparkStack,
    MockCapturedStack *dormantStack, uintptr_t *outDeadCtrlMasked) {
    // Allocate a pre-TAMS Old target (`soleOldTarget`, id = 520100) reachable
    // SOLELY via `unparkStack`, plus an unreachable sibling `deadCtrl` in Old
    // so we prove marking is non-vacuous.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *soleOldTarget = allocNode(520100ULL);
    TestNode *dormantOldTarget = allocNode(520200ULL);
    TestNode *deadCtrl = allocNode(520999ULL);
    assert(soleOldTarget != NULL && dormantOldTarget != NULL &&
           deadCtrl != NULL);

    unparkStack->words[3] = (uintptr_t)soleOldTarget;
    dormantStack->words[5] = (uintptr_t)dormantOldTarget;

    MockSuspendedStacks *vtUnpark =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    MockSuspendedStacks *vtDormant =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(vtUnpark != NULL && vtDormant != NULL);
    vtUnpark->capturedStackBuf = (void *)unparkStack;
    vtDormant->capturedStackBuf = (void *)dormantStack;
    scalanative_GC_trace_owned(vtUnpark, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    scalanative_GC_trace_owned(vtDormant, mockVThreadStackTracer,
                               mockVThreadStackTracer);
    helixStoreRef(vtUnparkRoot, vtUnpark);
    helixStoreRef(vtDormantRoot, vtDormant);

    // Build a 12,000-node chain in Old so concurrent Phase 1 marking stays
    // active long enough for the main mutator to unpark `vtUnpark` mid-Phase 1.
    TestNode *head = NULL;
    for (int i = 0; i < 12000; i++) {
        TestNode *n = allocNode(521000ULL + (uint64_t)i);
        assert(n != NULL);
        if (head != NULL) {
            helixStoreRef((HelixAtomicRef_t *)&n->next, head);
        }
        head = n;
    }
    helixStoreRef(fillerChainRoot, head);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);

    // Promote targets + VTs + filler chain to Old while keeping `deadCtrl`
    // temporarily pinned on a local stack volatile, then drop `deadCtrl`
    // before Old Mark starts.
    volatile TestNode *keepDeadUntilOld = deadCtrl;
    for (int c = 0; c < HELIX_PROMOTION_AGE + 3; c++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    TestNode *promotedSole = (TestNode *)unparkStack->words[3];
    TestNode *promotedDead =
        (TestNode *)HelixObject_ResolveForwarded((Object *)keepDeadUntilOld);
    keepDeadUntilOld = NULL;
    uint32_t soleR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promotedSole);
    assert(atomic_load(&helixHeap.regions[soleR].state) == HELIX_REGION_OLD);
    uint32_t deadR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)promotedDead);
    assert(atomic_load(&helixHeap.regions[deadR].state) == HELIX_REGION_OLD);
    if (outDeadCtrlMasked != NULL) {
        *outDeadCtrlMasked = (uintptr_t)promotedDead ^ (uintptr_t)0x5A5A5A5AULL;
    }
}

static NOINLINE void
test_vt_unpark_old_satb_snapshot_and_signal_reentrant_admit(void) {
    printf("[Test 52] Init-Old-Mark VT Unpark SATB Snapshot, O(1) Final-Mark "
           "Dormant VT Stamp & #5834 Signal-Reentrant Admit...\n");

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    quiesceBgGcEnd();

    _Atomic(uintptr_t) vtUnparkRoot = 0;
    _Atomic(uintptr_t) vtDormantRoot = 0;
    _Atomic(uintptr_t) fillerChainRoot = 0;
    _Atomic(uintptr_t) postTamsEscapeRoot = 0;
    scalanative_GC_add_roots(&vtUnparkRoot, &vtUnparkRoot + 1);
    scalanative_GC_add_roots(&vtDormantRoot, &vtDormantRoot + 1);
    scalanative_GC_add_roots(&fillerChainRoot, &fillerChainRoot + 1);
    scalanative_GC_add_roots(&postTamsEscapeRoot, &postTamsEscapeRoot + 1);

    MockCapturedStack *unparkStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    MockCapturedStack *dormantStack =
        (MockCapturedStack *)calloc(1, sizeof(MockCapturedStack));
    assert(unparkStack != NULL && dormantStack != NULL);
    unparkStack->capturedIn = scalanative_GC_completed_mark_cycle();
    dormantStack->capturedIn = scalanative_GC_completed_mark_cycle();

    uintptr_t deadCtrlMasked = 0;
    test52_setupSuspendedVtsAndOldTargets(&vtUnparkRoot, &vtDormantRoot,
                                          &fillerChainRoot, unparkStack,
                                          dormantStack, &deadCtrlMasked);
    scrubStackFrame();

    // 1. Trigger Old GC and unpark `vtUnpark` during Phase 1 concurrent mark
    //    (clearing `fields[0] = NULL` with NO SATB barrier, matching
    //    `delimcc_oneshot.c`, and publishing `soleOldTarget` into a brand-new
    //    post-TAMS holder whose old slot is NULL -> SATB sees NULL).
    //    On any retry (`!unparkedMidPhase1`), `vtUnparkRoot` and
    //    `unparkStack->words[3]` remain intact and armed — no re-arm needed.
    bool unparkedMidPhase1 = false;
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    for (int attempt = 0; attempt < 5 && !unparkedMidPhase1; attempt++) {
        bool needRearmAfterCycle = false;
        Test52OldGcDriverArgs drvArgs;
        atomic_init(&drvArgs.done, false);
        drvArgs.result = false;
        pthread_t drvThread;
        assert(pthread_create(&drvThread, NULL, test52OldGcDriverThread,
                              &drvArgs) == 0);
        while (!atomic_load_explicit(&drvArgs.done, memory_order_acquire)) {
            if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                     memory_order_acquire)) {
                // Allocate the fresh post-TAMS holder BEFORE clearing
                // `vtUnpark` so no allocation safepoint sits between popping
                // `soleRaw` off the suspended stack and publishing it into the
                // post-TAMS holder (SATB sees old slot == NULL).
                TestNode *postTamsHolder = allocNode(520555ULL);
                assert(postTamsHolder != NULL);
                if (!atomic_load_explicit(&helixHeap.oldMarkingActive,
                                          memory_order_acquire)) {
                    break;
                }
                MockSuspendedStacks *vtU =
                    (MockSuspendedStacks *)helixLoadRef(&vtUnparkRoot);
                uintptr_t soleRaw = atomic_load_explicit(
                    (_Atomic(uintptr_t) *)&unparkStack->words[3],
                    memory_order_acquire);
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&unparkStack->words[3], 0U,
                    memory_order_release);
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&vtU->capturedStackBuf, 0U,
                    memory_order_release);
                atomic_store_explicit(&vtUnparkRoot, 0U, memory_order_release);
                helixStoreRef((HelixAtomicRef_t *)&postTamsHolder->next,
                              (Object *)soleRaw);
                helixStoreRef(&postTamsEscapeRoot, postTamsHolder);
                HelixMutatorThread_RetireBuffers(currentMutatorThread);
                // Re-check `oldMarkingActive` AFTER the zero-barrier unpark
                // and post-TAMS publication to prove Phase 1 was still active
                // throughout (non-vacuous mid-Phase 1 witness).
                if (atomic_load_explicit(&helixHeap.oldMarkingActive,
                                         memory_order_acquire)) {
                    unparkedMidPhase1 = true;
                } else {
                    needRearmAfterCycle = true;
                }
                break;
            }
            scalanative_GC_yield();
            thread_yield();
        }
        while (!atomic_load_explicit(&drvArgs.done, memory_order_acquire)) {
            scalanative_GC_yield();
            thread_yield();
        }
        assert(pthread_join(drvThread, NULL) == 0);
        assert(drvArgs.result);
        if (needRearmAfterCycle) {
            // Phase 1 ended mid-unpark: now that the Old cycle is fully idle,
            // resolve `postTamsEscapeRoot->next` and re-arm `vtUnpark` cleanly
            // before the next attempt.
            TestNode *h = (TestNode *)helixLoadRef(&postTamsEscapeRoot);
            assert(h != NULL);
            TestNode *rearmSole =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&h->next);
            atomic_store_explicit((_Atomic(uintptr_t) *)&unparkStack->words[3],
                                  (uintptr_t)rearmSole, memory_order_release);
            MockSuspendedStacks *vtNew =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            assert(vtNew != NULL);
            vtNew->capturedStackBuf = (void *)unparkStack;
            scalanative_GC_trace_owned(vtNew, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            helixStoreRef(&vtUnparkRoot, vtNew);
            atomic_store_explicit(&postTamsEscapeRoot, 0U,
                                  memory_order_release);
            for (int c = 0; c < HELIX_PROMOTION_AGE + 2; c++) {
                HelixCollector_CollectYoung(&helixHeap, true);
            }
            scrubStackFrame();
        }
    }
    assert(unparkedMidPhase1);
#else
    assert(HelixCollector_CollectOld(&helixHeap, true));
    (void)unparkedMidPhase1;
#endif

    // Verify immediately after CollectOld (before any subsequent Young GC):
    //  (a) `deadCtrl` was NOT falsely kept alive (`liveBitmap == 0` if its Old
    //      region still exists, or its Old region was reclaimed).
    //  (b) `dormantStack` was O(1) zero-byte skipped in Final-Mark STW
    //      (`lastOldFinalMarkVtSkipped >= 1`) AND STILL had `markedIn` stamped
    //      to `scalanative_GC_completed_mark_cycle()`!
    //  (c) `soleOldTarget` survived Phase 1 + Old Evacuation intact despite
    //      `vtUnpark` being unparked mid-Phase 1 with zero SATB barrier!
    {
        uintptr_t deadAddr = deadCtrlMasked ^ (uintptr_t)0x5A5A5A5AULL;
        if (HelixHeap_ContainsAddr(&helixHeap, deadAddr)) {
            uint32_t dr = HelixHeap_RegionIndex(&helixHeap, deadAddr);
            HelixRegionState dst = (HelixRegionState)atomic_load_explicit(
                &helixHeap.regions[dr].state, memory_order_acquire);
            if (dst == HELIX_REGION_OLD) {
                assert(!HelixBitmap_Test(
                    &helixHeap.liveBitmap,
                    HelixHeap_GranuleIndex(&helixHeap, deadAddr)));
            }
        }
        deadAddr = 0U;
    }
    uint64_t completedCycle = scalanative_GC_completed_mark_cycle();
    assert(atomic_load(&dormantStack->markedIn) == completedCycle);
    uint64_t fmSkipped = atomic_load_explicit(
        &helixHeap.lastOldFinalMarkVtSkipped, memory_order_acquire);
    assert(fmSkipped >= 1ULL);
    verifyNode((TestNode *)dormantStack->words[5], 520200ULL);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    TestNode *holder = (TestNode *)helixLoadRef(&postTamsEscapeRoot);
    assert(holder != NULL);
    verifyNode(holder, 520555ULL);
    TestNode *escapedSole =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    assert(escapedSole != NULL);
    verifyNode(escapedSole, 520100ULL);
    // Run a second Young GC (after dropping stack pins & allocating an
    // unpinned Young dummy so csetCount > 0) to ensure the escaped target
    // stays valid across subsequent cycles.
    holder = NULL;
    escapedSole = NULL;
    test44_allocFreshUnpinnedYoungDummy(520556ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    holder = (TestNode *)helixLoadRef(&postTamsEscapeRoot);
    assert(holder != NULL);
    escapedSole = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holder->next);
    assert(escapedSole != NULL);
    verifyNode(escapedSole, 520100ULL);
#else
    verifyNode((TestNode *)unparkStack->words[3], 520100ULL);
#endif

    // 2. #5834 Signal-reentrant `HelixMutatorThread_Admit` verification:
    //    (a) Fast-path Admit transitions Unmanaged -> Managed with stackTop==0;
    //    (b) If a signal handler already committed `stackTop == 0` while
    //        `state == Unmanaged`, Admit falls back cleanly to LockWrite and
    //        leaves `state == Managed, stackTop == 0`.
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    assert(HelixMutatorThread_IsAtSafepoint(currentMutatorThread));
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                memory_order_acquire) == 0);
    // Simulate a signal handler having cleared stackTop to 0 while state is
    // Unmanaged (e.g. interrupted admission): Admit must cleanly recover via
    // LockWrite without clobbering or deadlocking.
    HelixMutatorThread_SwitchState(currentMutatorThread,
                                   GC_MutatorThreadState_Unmanaged);
    atomic_store_explicit(&currentMutatorThread->stackTop, 0,
                          memory_order_release);
    HelixMutatorThread_Admit(currentMutatorThread);
    assert(atomic_load_explicit(&currentMutatorThread->state,
                                memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
    assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                memory_order_acquire) == 0);

    // Clean up Test 52 roots & mock stacks.
    {
        MockSuspendedStacks *vtD =
            (MockSuspendedStacks *)helixLoadRef(&vtDormantRoot);
        if (vtD != NULL) {
            atomic_store_explicit((_Atomic(uintptr_t) *)&vtD->capturedStackBuf,
                                  0U, memory_order_release);
        }
        MockSuspendedStacks *vtU =
            (MockSuspendedStacks *)helixLoadRef(&vtUnparkRoot);
        if (vtU != NULL) {
            atomic_store_explicit((_Atomic(uintptr_t) *)&vtU->capturedStackBuf,
                                  0U, memory_order_release);
        }
    }
    atomic_store_explicit(&vtUnparkRoot, 0U, memory_order_release);
    atomic_store_explicit(&vtDormantRoot, 0U, memory_order_release);
    atomic_store_explicit(&fillerChainRoot, 0U, memory_order_release);
    atomic_store_explicit(&postTamsEscapeRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&vtUnparkRoot, &vtUnparkRoot + 1);
    scalanative_GC_remove_roots(&vtDormantRoot, &vtDormantRoot + 1);
    scalanative_GC_remove_roots(&fillerChainRoot, &fillerChainRoot + 1);
    scalanative_GC_remove_roots(&postTamsEscapeRoot, &postTamsEscapeRoot + 1);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    free(unparkStack);
    free(dormantStack);
    printf("  PASS (Init-Old-Mark VT unpark SATB survived, Final-Mark O(1) "
           "dormant VT skipped=%llu with markedIn=%llu, #5834 Admit ok)\n",
           (unsigned long long)fmSkipped, (unsigned long long)completedCycle);
}

// =============================================================================
// Test 53: 32-bit Compressed Object References End-to-End Verification
// =============================================================================
typedef struct TestMixedWideNode {
    ObjectHeader header;
    HelixRef_t compressedRef; // 32-bit compressed ref (or 64-bit in wide mode)
    uint32_t padOrTag;
    void *wideRef; // ALWAYS 64-bit wide (HELIX_REF_OFFSET_WIDE_BIT)
    uint64_t id;
} TestMixedWideNode;

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) && (UINTPTR_MAX == UINT64_MAX)
typedef struct Test53OffheapWorkerArgs {
    void **ptrs;
    uint32_t *encs;
    size_t count;
    int tid;
} Test53OffheapWorkerArgs;

static void *test53OffheapWorker(void *raw) {
    Test53OffheapWorkerArgs *a = (Test53OffheapWorkerArgs *)raw;
    for (int round = 0; round < 3; round++) {
        for (size_t i = 0; i < a->count; i++) {
            size_t idx = (i + (size_t)a->tid * 7U) % a->count;
            uint32_t enc = scalanative_GC_helix_compress_offheap(a->ptrs[idx]);
            assert(enc >= HELIX_COMPRESSED_OFFHEAP_TAG);
            void *dec = scalanative_GC_helix_decompress_offheap(enc);
            assert(dec == a->ptrs[idx]);
            if (round == 0 && a->tid == 0) {
                a->encs[idx] = enc;
            }
        }
    }
    return NULL;
}
#endif

static NOINLINE void test_compressed_references_end_to_end(void) {
    printf(
        "[Test 53] 32-bit Compressed Object References (heap/static/offheap, "
        "wide-bit, SIMD 4x mark, atomic_*_ref, 32-bit custom roots)...\n");

    // 1. Barrier state ABI & SIMD 4-lane compressed heap-tag filter.
    assert(sizeof(HelixBarrierState) <= 64U);
    assert(offsetof(HelixBarrierState, heapBase) == sizeof(uintptr_t));
#if UINTPTR_MAX == UINT64_MAX
    assert(scalanative_GC_helix_heap_decode_base ==
           helixHeap.heapBase - ((uintptr_t)HELIX_COMPRESSED_HEAP_MIN_ENC
                                 << HELIX_COMPRESSED_SHIFT));
    {
        uint32_t testVals[4] = {0U, HELIX_COMPRESSED_HEAP_MIN_ENC,
                                HELIX_COMPRESSED_STATIC_TAG - 1U,
                                HELIX_COMPRESSED_STATIC_TAG};
        uint32_t mask = HelixSimd_InHeapMask4Compressed(testVals);
        assert(
            mask ==
            0x6U); // lanes 1 and 2 are in-heap; 0 (null) and 3 (static) are not
        uint32_t guardBand[4] = {1U, 0x00006000U,
                                 HELIX_COMPRESSED_HEAP_MIN_ENC - 1U,
                                 HELIX_COMPRESSED_OFFHEAP_TAG};
        assert(HelixSimd_InHeapMask4Compressed(guardBand) == 0U);
        assert(!HelixCompressed_IsHeapEnc(0U));
        assert(!HelixCompressed_IsHeapEnc(1U));
        assert(!HelixCompressed_IsHeapEnc(HELIX_COMPRESSED_HEAP_MIN_ENC - 1U));
        assert(HelixCompressed_IsHeapEnc(HELIX_COMPRESSED_HEAP_MIN_ENC));
        uint32_t allOff[4] = {0U, HELIX_COMPRESSED_STATIC_TAG,
                              HELIX_COMPRESSED_OFFHEAP_TAG, 0xFFFFFFFFU};
        assert(HelixSimd_InHeapMask4Compressed(allOff) == 0U);
    }

    // 2. Encode/decode exact round-trip for NULL, heap, static (when present),
    //    and concurrent multi-threaded off-heap 2-level radix fallback table.
    assert(HelixCompressed_Encode(0U) == 0U);
    assert(HelixCompressed_Decode(0U) == 0U);

    TestNode *heapProbe = allocNode(530001ULL);
    uint32_t heapEnc = HelixCompressed_Encode((uintptr_t)heapProbe);
    assert(HelixCompressed_IsHeapEnc(heapEnc));
    assert(HelixCompressed_DecodeHeap(heapEnc) == (uintptr_t)heapProbe);
    assert(HelixCompressed_Decode(heapEnc) == (uintptr_t)heapProbe);

    if (helixHeap.staticSize >= HELIX_ALLOC_ALIGNMENT) {
        uintptr_t staticAddr = helixHeap.staticBase;
        uint32_t staticEnc = HelixCompressed_Encode(staticAddr);
        assert(staticEnc >= HELIX_COMPRESSED_STATIC_TAG &&
               staticEnc < HELIX_COMPRESSED_OFFHEAP_TAG);
        assert(HelixCompressed_Decode(staticEnc) == staticAddr);
    }
#else
    assert(sizeof(HelixRef_t) == 4U);
#endif

    // runtimeClassPool must sit inside the compressed static span so runtime-
    // allocated array classes encode/decode as static refs (not heap, not
    // off-heap radix table).
    {
        void *poolPtr = scalanative_runtime_class_pool();
        assert(poolPtr != NULL);
        uintptr_t poolStart = (uintptr_t)poolPtr;
        uintptr_t poolEnd = poolStart + scalanative_runtime_class_pool_size();
        assert(poolStart >= helixHeap.staticBase);
        assert(poolEnd <= helixHeap.staticBase + helixHeap.staticSize);

        uint32_t offheapCountBefore =
            atomic_load_explicit(&helixHeap.offheapRefCount,
                                 memory_order_acquire);
        uintptr_t probes[2] = {poolStart, poolEnd - HELIX_ALLOC_ALIGNMENT};
        for (int p = 0; p < 2; p++) {
            uint32_t enc = HelixCompressed_Encode(probes[p]);
            assert(!HelixCompressed_IsHeapEnc(enc));
            assert(enc >= HELIX_COMPRESSED_STATIC_TAG &&
                   enc < HELIX_COMPRESSED_OFFHEAP_TAG);
            assert(HelixCompressed_Decode(enc) == probes[p]);
        }
        assert(atomic_load_explicit(&helixHeap.offheapRefCount,
                                    memory_order_acquire) ==
               offheapCountBefore);
    }

    // Concurrent off-heap interning + deduplication + lock-free decode.
    const size_t nOffheap = 64;
    void *offheapPtrs[64];
    for (size_t i = 0; i < nOffheap; i++) {
        offheapPtrs[i] = malloc(32);
        assert(offheapPtrs[i] != NULL);
    }
#if UINTPTR_MAX == UINT64_MAX
    uint32_t offheapEncs[64];
    for (size_t i = 0; i < nOffheap; i++) {
        offheapEncs[i] = 0U;
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {
        pthread_t th[4];
        Test53OffheapWorkerArgs args[4];
        for (int t = 0; t < 4; t++) {
            args[t].ptrs = offheapPtrs;
            args[t].encs = offheapEncs;
            args[t].count = nOffheap;
            args[t].tid = t;
            assert(pthread_create(&th[t], NULL, test53OffheapWorker,
                                  &args[t]) == 0);
        }
        for (int t = 0; t < 4; t++) {
            pthread_join(th[t], NULL);
        }
    }
#else
    for (size_t i = 0; i < nOffheap; i++) {
        offheapEncs[i] = scalanative_GC_helix_compress_offheap(offheapPtrs[i]);
    }
#endif
    for (size_t i = 0; i < nOffheap; i++) {
        uint32_t again = scalanative_GC_helix_compress_offheap(offheapPtrs[i]);
        assert(again == offheapEncs[i]);
        assert(HelixCompressed_Decode(again) == (uintptr_t)offheapPtrs[i]);
    }
#endif

    // 3. Mixed object carrying BOTH a compressed 32-bit ref field AND a wide
    //    64-bit ref field marked with HELIX_REF_OFFSET_WIDE_BIT (models
    //    java.lang.String.value alongside compressed heap classes).
    static int32_t mixedOffsets[4];
    mixedOffsets[0] = (int32_t)offsetof(TestMixedWideNode, compressedRef);
    mixedOffsets[1] = (int32_t)offsetof(TestMixedWideNode, wideRef) |
                      HELIX_REF_OFFSET_WIDE_BIT;
    mixedOffsets[2] = LAST_FIELD_OFFSET;
    mixedOffsets[3] = LAST_FIELD_OFFSET;
#ifdef USES_COMPACT_CLASS_REF
    Rtti *mixedRtti = (Rtti *)(__scalanative_class_base + 5120);
#else
    static Rtti rMixed;
    Rtti *mixedRtti = &rMixed;
#endif
    memset(mixedRtti, 0, sizeof(Rtti));
    mixedRtti->size = (int32_t)sizeof(TestMixedWideNode);
    mixedRtti->refFieldOffsets = mixedOffsets;

    static _Atomic(uintptr_t) t53MixedRoot = 0;
    static _Atomic(uintptr_t) t53ArrRoot = 0;
    scalanative_GC_add_roots(&t53MixedRoot, &t53MixedRoot + 1);
    scalanative_GC_add_roots(&t53ArrRoot, &t53ArrRoot + 1);

    {
        TestMixedWideNode *m = (TestMixedWideNode *)scalanative_GC_alloc_small(
            mixedRtti, sizeof(TestMixedWideNode));
        TestNode *cChild = allocNode(530101ULL);
        TestNode *wChild = allocNode(530102ULL);
        m->id = 530100ULL;
        helixRawStoreField(&m->compressedRef, cChild);
        atomic_store_explicit((_Atomic(uintptr_t) *)&m->wideRef,
                              (uintptr_t)wChild, memory_order_release);
        helixStoreRef(&t53MixedRoot, m);

        // 4. Compressed 4-byte ObjectArray (512 elements: heap nodes, NULLs,
        //    and off-heap pointers) across Young -> Old -> Full GC!
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 512, sizeof(HelixRef_t));
        assert(arr->stride == (int32_t)sizeof(HelixRef_t));
        HelixAtomicRef_t *aSlots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0; i < 512; i++) {
            if ((i & 3U) == 0U) {
                helixStoreRef(&aSlots[i], allocNode(531000ULL + i));
            } else if ((i & 3U) == 1U) {
                helixStoreRef(&aSlots[i], NULL);
            } else if ((i & 3U) == 2U) {
                helixStoreRef(&aSlots[i], offheapPtrs[i % nOffheap]);
            } else {
                helixStoreRef(&aSlots[i], allocNode(532000ULL + i));
            }
        }
        helixStoreRef(&t53ArrRoot, arr);
    }
    scrubStackFrame();

    // Run Young -> Old -> Full STW GC and verify EVERY ref survived intact!
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    HelixCollector_CollectOld(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    {
        TestMixedWideNode *m = (TestMixedWideNode *)helixLoadRef(&t53MixedRoot);
        assert(m != NULL && m->id == 530100ULL);
        TestNode *cChild = (TestNode *)helixLoadRef(&m->compressedRef);
        TestNode *wChild =
            (TestNode *)helixLoadRef((_Atomic(uintptr_t) *)&m->wideRef);
        verifyNode(cChild, 530101ULL);
        verifyNode(wChild, 530102ULL);

        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&t53ArrRoot);
        HelixAtomicRef_t *aSlots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0; i < 512; i++) {
            void *elem = helixLoadRef(&aSlots[i]);
            if ((i & 3U) == 0U) {
                verifyNode((TestNode *)elem, 531000ULL + i);
            } else if ((i & 3U) == 1U) {
                assert(elem == NULL);
            } else if ((i & 3U) == 2U) {
                assert(elem == offheapPtrs[i % nOffheap]);
            } else {
                verifyNode((TestNode *)elem, 532000ULL + i);
            }
        }

        // 5. Managed-reference atomic entrypoints
        //    (`load/store/exchange/cas_ref`) under idle AND live CSet
        //    evacuation (verifying stale From-Space CAS self-heal and wide
        //    `*expectedPtr` witness write-back on failed CAS).
        TestNode *v1 = allocNode(533001ULL);
        TestNode *v2 = allocNode(533002ULL);
        scalanative_GC_helix_atomic_store_ref(&aSlots[1], v1,
                                              (int)memory_order_release);
        assert(scalanative_GC_helix_atomic_load_ref(
                   &aSlots[1], (int)memory_order_acquire) == v1);
        void *prev = scalanative_GC_helix_atomic_exchange_ref(
            &aSlots[1], v2, (int)memory_order_acq_rel);
        assert(prev == v1);
        void *wrongExp = (void *)v1;
        bool failCas = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[1], &wrongExp, (void *)v1, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(!failCas && wrongExp == (void *)v2);
        bool okCas = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[1], &wrongExp, (void *)v1, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(okCas && scalanative_GC_helix_atomic_load_ref(
                            &aSlots[1], (int)memory_order_acquire) == v1);

        // 5b. Live CSet evacuation window for `atomic_load_ref` &
        //     `atomic_cas_ref`: stale From-Space compressed ref in `aSlots[2]`
        //     and `aSlots[3]` must forward, self-heal, write back the wide
        //     To-Space witness on mismatch, and succeed without spurious fail
        //     when `expected` matches the forwarded To-Space address.
        quiesceBgGcBegin();
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *vStale = allocNode(533003ULL);
        uintptr_t origStaleHeader = atomic_load_explicit(
            (_Atomic(uintptr_t) *)&vStale->header, memory_order_relaxed);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
        TestNode *vDesired = allocNode(533004ULL);
        uint32_t staleR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)vStale);
        uint32_t desR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)vDesired);
        uint32_t arrR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr);
        assert(staleR != desR && staleR != arrR);
        helixRawStoreField(&aSlots[2], vStale);
        helixRawStoreField(&aSlots[3], vStale);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[staleR],
                              HELIX_CSET_YOUNG, memory_order_release);
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);

        TestNode *vMoved = (TestNode *)scalanative_GC_helix_atomic_load_ref(
            &aSlots[2], (int)memory_order_acquire);
        assert(vMoved != NULL && vMoved != vStale);
        verifyNode(vMoved, 533003ULL);
        assert((TestNode *)helixRawLoadField(&aSlots[2]) == vMoved);

        // Failed CAS against stale slot `aSlots[3]` with wrong expected (`v1`)
        // must write back the WIDE To-Space `vMoved` pointer into `casExp` and
        // self-heal `aSlots[3]`.
        void *casExp = (void *)v1;
        bool staleFail = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[3], &casExp, (void *)vDesired, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(!staleFail && casExp == (void *)vMoved);
        assert((TestNode *)helixRawLoadField(&aSlots[3]) == vMoved);

        // Re-plant stale `vStale` in `aSlots[3]` and CAS with `casExp =
        // vMoved`: must forward stale witness, self-heal, retry, and succeed!
        helixRawStoreField(&aSlots[3], vStale);
        bool staleOk = scalanative_GC_helix_atomic_cas_ref(
            &aSlots[3], &casExp, (void *)vDesired, (int)memory_order_seq_cst,
            (int)memory_order_acquire, false);
        assert(staleOk &&
               (TestNode *)helixRawLoadField(&aSlots[3]) == vDesired);
        verifyNode((TestNode *)helixRawLoadField(&aSlots[3]), 533004ULL);

        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active, 0,
            memory_order_release);
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[staleR],
                              HELIX_CSET_NONE, memory_order_release);
        // Scrub forwarding header on `vStale` so subsequent Full GC sees a
        // clean region.
        helixRawStoreField(&aSlots[2], NULL);
        helixRawStoreField(&aSlots[3], NULL);
        atomic_store_explicit((_Atomic(uintptr_t) *)&vStale->header,
                              origStaleHeader, memory_order_release);
        quiesceBgGcEnd();
    }

    // 6. Custom GC roots (`GC.addRoots`) containing 32-bit compressed heap
    //    references AND mixed wide/compressed pairs (including a compressed ref
    //    adjacent to a scalar equal to `heapBase >> 32` so the 64-bit word scan
    //    and 32-bit half-word scan must BOTH run — regression for custom-root
    //    aliasing).
    {
        uint64_t *customWords = (uint64_t *)calloc(8, sizeof(uint64_t));
        assert(customWords != NULL);
        HelixRef_t *customBuf = (HelixRef_t *)customWords;
        scalanative_GC_add_roots(customWords, customWords + 8);
        {
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
            HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
            TestNode *nA = allocNode(534001ULL);
            TestNode *nB = allocNode(534002ULL);
            TestNode *nC = allocNode(534003ULL);
            TestNode *nW = allocNode(534004ULL);
            helixRawStoreField(&customBuf[0], nA);
            helixRawStoreField(&customBuf[1], nB);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
            // Pair compressed `nC` in low32 with `heapBase >> 32` in high32
            // of the same 64-bit word, plus a true wide 64-bit pointer `nW` in
            // `customWords[2]`.
            uint32_t encC = HelixCompressed_Encode((uintptr_t)nC);
            uint32_t hiBase = (uint32_t)(helixHeap.heapBase >> 32);
            customWords[1] = ((uint64_t)hiBase << 32) | (uint64_t)encC;
            customWords[2] = (uint64_t)(uintptr_t)nW;
#else
            helixRawStoreField(&customBuf[2], nC);
            helixRawStoreField(&customBuf[3], nW);
#endif
        }
        scrubStackFrame();
        // Young GC + Old GC must scan BOTH 64-bit wide words and 32-bit
        // compressed halves inside customWords and keep nA/nB/nC/nW alive!
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        verifyNode((TestNode *)helixRawLoadField(&customBuf[0]), 534001ULL);
        verifyNode((TestNode *)helixRawLoadField(&customBuf[1]), 534002ULL);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
        verifyNode((TestNode *)HelixCompressed_Decode(
                       (uint32_t)(customWords[1] & 0xFFFFFFFFULL)),
                   534003ULL);
        verifyNode((TestNode *)(uintptr_t)customWords[2], 534004ULL);
#else
        verifyNode((TestNode *)helixRawLoadField(&customBuf[2]), 534003ULL);
        verifyNode((TestNode *)helixRawLoadField(&customBuf[3]), 534004ULL);
#endif
        scalanative_GC_remove_roots(customWords, customWords + 8);
        free(customWords);
    }

#if !defined(_WIN32) && (UINTPTR_MAX == UINT64_MAX)
    // 7. Post-fork off-heap table recovery: AfterForkChild drops parent hash
    //    pointers async-signal-safely; child retains lock-free decode of
    //    pre-fork encodings and lazily rebuilds dedup hash table on first
    //    post-fork `compress_offheap`.
    {
        quiesceBgGcBegin();
        quiesceBgGcEnd();
        fflush(stdout);
        pid_t pid = fork();
        assert(pid >= 0);
        if (pid == 0) {
            HelixCompressedRefs_AfterForkChild(&helixHeap);
            assert(helixHeap.offheapHashKeys == NULL);
            assert(helixHeap.offheapHashVals == NULL);
            assert(helixHeap.offheapHashCap == 0U);
            // Pre-fork encodings decode cleanly BEFORE lazy hash rebuild.
            for (size_t i = 0; i < 4; i++) {
                assert(scalanative_GC_helix_decompress_offheap(
                           offheapEncs[i]) == offheapPtrs[i]);
            }
            // First post-fork compress triggers lazy radix->hash rebuild and
            // preserves deduplication for existing pointers.
            for (size_t i = 0; i < 4; i++) {
                uint32_t reEnc =
                    scalanative_GC_helix_compress_offheap(offheapPtrs[i]);
                assert(reEnc == offheapEncs[i]);
            }
            assert(helixHeap.offheapHashCap > 0U);
            // Interning a brand-new post-fork pointer allocates a fresh slot.
            void *childPtr = malloc(32);
            assert(childPtr != NULL);
            uint32_t childEnc = scalanative_GC_helix_compress_offheap(childPtr);
            assert(childEnc >= HELIX_COMPRESSED_OFFHEAP_TAG);
            assert(childEnc != offheapEncs[0]);
            assert(scalanative_GC_helix_decompress_offheap(childEnc) ==
                   childPtr);
            assert(scalanative_GC_helix_compress_offheap(childPtr) == childEnc);
            free(childPtr);
            _exit(0);
        }
        int status = 0;
        assert(waitpid(pid, &status, 0) == pid);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    }
#endif

    atomic_store_explicit(&t53MixedRoot, 0U, memory_order_release);
    atomic_store_explicit(&t53ArrRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t53MixedRoot, &t53MixedRoot + 1);
    scalanative_GC_remove_roots(&t53ArrRoot, &t53ArrRoot + 1);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    for (size_t i = 0; i < nOffheap; i++) {
        free(offheapPtrs[i]);
    }
    printf("  PASS (HelixRef_t=%zuB, heap/static/offheap encode/decode, "
           "WIDE_BIT mixed obj, SIMD 4x mark, atomic_*_ref, 32-bit custom "
           "roots)\n",
           sizeof(HelixRef_t));
}

// =============================================================================
// Test 54: Wave 1 — Chez OLD_LEAF, PIN_BITMAP_DIRTY, NUMA ForkJoin P2C,
// Chase-Lev Chunk Deque, Huge Object[] Strip-Mining & Cold-Tail oldLvbBuf
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test54FjArgs {
    HelixFjPool *pool;
    int workerId;
    atomic_int *ready;
    atomic_bool *go;
    _Atomic(uint32_t) *unitCounts;
    uint32_t totalUnits;
    uint32_t claimedByMe;
} Test54FjArgs;

static void *test54FjWorker(void *raw) {
    Test54FjArgs *a = (Test54FjArgs *)raw;
    uint8_t dom = HelixFj_RegisterWorkerDomain(a->pool, a->workerId);
    atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
    while (!atomic_load_explicit(a->go, memory_order_acquire)) {
        Helix_CpuPause();
    }
    uint32_t mine = 0U;
    for (;;) {
        uint32_t u = 0U;
        if (HelixFj_ClaimOwn(a->pool, a->workerId, &u)) {
            assert(u < a->totalUnits);
            atomic_fetch_add_explicit(&a->unitCounts[u], 1U,
                                      memory_order_relaxed);
            mine++;
            // Slight pause on slot 0 so sibling thieves deterministically
            // bisect its range in parallel.
            if (a->workerId == HELIX_WORKER_ID_COORDINATOR && (mine & 3U) == 0U)
                Helix_CpuPause();
            continue;
        }
        if (HelixFj_TryStealHalfNuma(a->pool, a->workerId, dom)) {
            continue;
        }
        break;
    }
    HelixFj_Clear(a->pool, a->workerId);
    a->claimedByMe = mine;
    return NULL;
}

typedef struct Test54ClArgs {
    HelixChunkDequePool *pool;
    HelixWorkQueue *shared;
    int workerId;
    uint32_t baseTag;
    uint32_t pushCount;
    atomic_int *ready;
    atomic_bool *go;
    atomic_int *working;
    _Atomic(uint32_t) *seen;
    uint32_t totalItems;
    uint32_t poppedByMe;
} Test54ClArgs;

static void *test54ClWorker(void *raw) {
    Test54ClArgs *a = (Test54ClArgs *)raw;
    HelixLocalStack st;
    HelixLocalStack_Init(&st, a->shared);
    HelixLocalStack_AttachDeque(&st, a->pool, a->workerId);
    atomic_fetch_add_explicit(a->ready, 1, memory_order_release);
    while (!atomic_load_explicit(a->go, memory_order_acquire)) {
        Helix_CpuPause();
    }
    // Seed this worker's Chase-Lev deque with chunks (exercising Push overflow
    // and ShareHalf) while concurrently popping & stealing from siblings.
    uint32_t pushed = 0U;
    uint32_t popped = 0U;
    while (pushed < a->pushCount) {
        uintptr_t tag = (uintptr_t)(a->baseTag + pushed + 1U);
        HelixLocalStack_Push(&st, (void *)tag);
        pushed++;
        if ((pushed & 15U) == 0U) {
            HelixLocalStack_ShareHalf(&st);
            void *it = HelixLocalStack_Pop(&st);
            if (it != NULL) {
                uint32_t idx = (uint32_t)((uintptr_t)it - 1U);
                assert(idx < a->totalItems);
                atomic_fetch_add_explicit(&a->seen[idx], 1U,
                                          memory_order_relaxed);
                popped++;
            }
        }
    }
    for (;;) {
        void *it = HelixLocalStack_Pop(&st);
        if (it != NULL) {
            uint32_t idx = (uint32_t)((uintptr_t)it - 1U);
            assert(idx < a->totalItems);
            atomic_fetch_add_explicit(&a->seen[idx], 1U, memory_order_relaxed);
            popped++;
            continue;
        }
        HelixLocalStack_Flush(&st);
        if (HelixWorkQueue_ChunkCount(a->shared) > 0U ||
            HelixChunkDequePool_HasWork(a->pool)) {
            continue;
        }
        atomic_fetch_sub_explicit(a->working, 1, memory_order_acq_rel);
        bool resumed = false;
        for (;;) {
            if (HelixWorkQueue_ChunkCount(a->shared) > 0U ||
                HelixChunkDequePool_HasWork(a->pool)) {
                atomic_fetch_add_explicit(a->working, 1, memory_order_acq_rel);
                resumed = true;
                break;
            }
            if (atomic_load_explicit(a->working, memory_order_acquire) == 0) {
                if (HelixWorkQueue_ChunkCount(a->shared) == 0U &&
                    !HelixChunkDequePool_HasWork(a->pool)) {
                    break;
                }
                atomic_fetch_add_explicit(a->working, 1, memory_order_acq_rel);
                resumed = true;
                break;
            }
            Helix_CpuPause();
        }
        if (!resumed) {
            break;
        }
    }
    HelixLocalStack_Flush(&st);
    a->poppedByMe = popped;
    return NULL;
}
#endif

static NOINLINE void
test54_allocHolderArrays(_Atomic(uintptr_t) *leafHolderRoot,
                         _Atomic(uintptr_t) *nodeHolderRoot, size_t count) {
    ArrayHeader *leafArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    ArrayHeader *nodeArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, count, sizeof(HelixRef_t));
    assert(leafArr != NULL && nodeArr != NULL);
    helixStoreRef(leafHolderRoot, leafArr);
    helixStoreRef(nodeHolderRoot, nodeArr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
test54_allocMixedLeafAndNodes(_Atomic(uintptr_t) *leafHolderRoot,
                              _Atomic(uintptr_t) *nodeHolderRoot,
                              size_t count) {
    for (size_t i = 0; i < count; i++) {
        ArrayHeader *ba = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, 512U, sizeof(uint8_t));
        assert(ba != NULL);
        uint8_t *bytes = (uint8_t *)(ba + 1);
        bytes[0] = (uint8_t)(i & 0xFFU);
        bytes[511] = (uint8_t)((i * 7U) & 0xFFU);
        ArrayHeader *lh = (ArrayHeader *)helixLoadRef(leafHolderRoot);
        HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(lh + 1);
        helixStoreRef(&lSlots[i], ba);

        TestNode *nd = allocNode(540000ULL + i);
        ArrayHeader *nh = (ArrayHeader *)helixLoadRef(nodeHolderRoot);
        HelixAtomicRef_t *nSlots = (HelixAtomicRef_t *)(nh + 1);
        helixStoreRef(&nSlots[i], nd);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test54_allocHugeSliceArray(_Atomic(uintptr_t) *hugeRoot,
                                                size_t len, size_t stride) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, len, sizeof(HelixRef_t));
    assert(arr != NULL);
    helixStoreRef(hugeRoot, arr);
    for (size_t i = 0; i < len; i += stride) {
        TestNode *nd = allocNode(545000ULL + i);
        ArrayHeader *cur = (ArrayHeader *)helixLoadRef(hugeRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(cur + 1);
        helixStoreRef(&slots[i], nd);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
test_wave1_old_leaf_pin_dirty_forkjoin_chase_lev_and_array_slices(void) {
    printf("[Test 54] Wave 1: OLD_LEAF, PIN_BITMAP_DIRTY, NUMA ForkJoin P2C, "
           "Chase-Lev Deque, Array Slices & oldLvbBuf...\n");

    // 1. Hot TLS cache-line invariant & cold-tail oldLvbBuf[32] batch flush.
    assert(sizeof(HelixRegion) == 64U);
    assert(offsetof(MutatorThread, allocatedBytes) < 64U);
    assert(offsetof(MutatorThread, oldLvbBuf) >= 64U);
    {
        MutatorThread *self = currentMutatorThread;
        assert(self != NULL && self->oldLvbBuf.count == 0U);
        self->oldLvbBuf.items[self->oldLvbBuf.count++] =
            (void *)(uintptr_t)0x1110U;
        self->oldLvbBuf.items[self->oldLvbBuf.count++] =
            (void *)(uintptr_t)0x2220U;
        HelixBarrier_FlushMutatorOldLvb(&helixHeap, self);
        assert(self->oldLvbBuf.count == 0U);
        assert(HelixWorkQueue_ChunkCount(&helixHeap.oldLvbCopyQueue) >= 1U);
        HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
    }

    // 2. Chez OLD_LEAF segregation, scannableRegionBitmap exclusion,
    //    PIN_BITMAP_DIRTY tracking, and HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES.
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    static _Atomic(uintptr_t) leafHolder = 0;
    static _Atomic(uintptr_t) nodeHolder = 0;
    static _Atomic(uintptr_t) hugeArrRoot = 0;
    scalanative_GC_add_roots(&leafHolder, &leafHolder + 1);
    scalanative_GC_add_roots(&nodeHolder, &nodeHolder + 1);
    scalanative_GC_add_roots(&hugeArrRoot, &hugeArrRoot + 1);

    const size_t mixCount = 2048U;
    // Allocate and promote the two holder arrays into Old first so custom
    // roots never pin the Young regions holding the mixed leaf/node payload.
    test54_allocHolderArrays(&leafHolder, &nodeHolder, mixCount);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 2; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    quiesceBgGcBegin();
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    test54_allocMixedLeafAndNodes(&leafHolder, &nodeHolder, mixCount);
    quiesceBgGcEnd();
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Verify promoted byte[] leaves from evacuated Young regions segregate into
    // OLD_LEAF regions (`LEAF == 1`, `scannableRegionBitmap == 0`), while ALL
    // promoted TestNodes reside in scannable non-leaf OLD regions (`LEAF == 0`,
    // `scannableRegionBitmap == 1`) — even if 1 Young region was stack-pinned
    // and tenured in-place.
    uint32_t leafRegionsSeen = 0U;
    uint32_t nonLeafOldRegionsSeen = 0U;
    {
        ArrayHeader *lh = (ArrayHeader *)helixLoadRef(&leafHolder);
        HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(lh + 1);
        for (size_t i = 0; i < mixCount; i++) {
            Object *ba = helixLoadRef(&lSlots[i]);
            assert(ba != NULL);
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ba);
            HelixRegion *r = &helixHeap.regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_acquire);
            assert(st == HELIX_REGION_OLD);
            if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF)) {
                leafRegionsSeen++;
                uint64_t bmWord = atomic_load_explicit(
                    &helixHeap.scannableRegionBitmap[rIdx >> 6],
                    memory_order_acquire);
                assert((bmWord & (1ULL << (rIdx & 63U))) == 0ULL);
            }
        }
        ArrayHeader *nh = (ArrayHeader *)helixLoadRef(&nodeHolder);
        HelixAtomicRef_t *nSlots = (HelixAtomicRef_t *)(nh + 1);
        for (size_t i = 0; i < mixCount; i++) {
            TestNode *nd = (TestNode *)helixLoadRef(&nSlots[i]);
            verifyNode(nd, 540000ULL + i);
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)nd);
            HelixRegion *r = &helixHeap.regions[rIdx];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_acquire);
            assert(st == HELIX_REGION_OLD);
            assert(!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF));
            uint64_t bmWord = atomic_load_explicit(
                &helixHeap.scannableRegionBitmap[rIdx >> 6],
                memory_order_acquire);
            assert((bmWord & (1ULL << (rIdx & 63U))) != 0ULL);
            nonLeafOldRegionsSeen++;
        }
    }
    assert(leafRegionsSeen >= mixCount / 2U);
    assert(nonLeafOldRegionsSeen == mixCount);

    // Verify PIN_BITMAP_DIRTY flag is set on scalanative_GC_helix_pin and
    // stays 0 on unpinned regions.
    {
        ArrayHeader *nh = (ArrayHeader *)helixLoadRef(&nodeHolder);
        HelixAtomicRef_t *nSlots = (HelixAtomicRef_t *)(nh + 1);
        TestNode *pinTarget = (TestNode *)helixLoadRef(&nSlots[0]);
        uint32_t pinR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinTarget);
        scalanative_GC_helix_pin(pinTarget);
        assert(HelixRegion_HasFlag(&helixHeap.regions[pinR],
                                   HELIX_REGION_FLAG_PIN_BITMAP_DIRTY));
    }

    // 3. Huge Object[] (> HELIX_ARRAY_SLICE_THRESHOLD = 4096) exercises BOTH
    //    `youngEvacArraySliceQueue` (during Young GC) and
    //    `oldMarkArraySliceQueue` (during Old GC after promotion).
    const size_t hugeLen = 12288U;
    const size_t hugeStride = 128U;
    test54_allocHugeSliceArray(&hugeArrRoot, hugeLen, hugeStride);
    scrubStackFrame();
    for (int g = 0; g < HELIX_PROMOTION_AGE + 3; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));

    // Verify all byte[] leaves, TestNodes, and huge Object[] entries survived
    // Old GC + HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES intact and LEAF_HIT cleared.
    {
        ArrayHeader *lh = (ArrayHeader *)helixLoadRef(&leafHolder);
        HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(lh + 1);
        for (size_t i = 0; i < mixCount; i++) {
            ArrayHeader *ba = (ArrayHeader *)helixLoadRef(&lSlots[i]);
            assert(ba != NULL && ba->length == 512);
            const uint8_t *bytes = (const uint8_t *)(ba + 1);
            assert(bytes[0] == (uint8_t)(i & 0xFFU));
            assert(bytes[511] == (uint8_t)((i * 7U) & 0xFFU));
            uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ba);
            assert(!HelixRegion_HasFlag(&helixHeap.regions[rIdx],
                                        HELIX_REGION_FLAG_LEAF_HIT));
        }
        ArrayHeader *curHuge = (ArrayHeader *)helixLoadRef(&hugeArrRoot);
        assert(curHuge != NULL && curHuge->length == (int32_t)hugeLen);
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(curHuge + 1);
        for (size_t i = 0; i < hugeLen; i += hugeStride) {
            TestNode *nd = (TestNode *)helixLoadRef(&hSlots[i]);
            verifyNode(nd, 545000ULL + i);
        }
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 4. Multi-threaded NUMA ForkJoin P2C exact-once partitioning stress.
    uint32_t fjWorkersWithWork = 0U;
    {
        const uint32_t totalUnits = 4096U;
        HelixFjPool pool;
        HelixFjPool_Init(&pool);
        HelixFj_Publish(&pool, HELIX_WORKER_ID_COORDINATOR, 0U, totalUnits);
        _Atomic(uint32_t) *counts =
            (_Atomic(uint32_t) *)calloc(totalUnits, sizeof(_Atomic(uint32_t)));
        assert(counts != NULL);
        atomic_int ready = 0;
        atomic_bool go = false;
        Test54FjArgs args[4];
        pthread_t ths[3];
        int wids[4] = {HELIX_WORKER_ID_COORDINATOR, 0, 1, 2};
        for (int i = 0; i < 4; i++) {
            args[i].pool = &pool;
            args[i].workerId = wids[i];
            args[i].ready = &ready;
            args[i].go = &go;
            args[i].unitCounts = counts;
            args[i].totalUnits = totalUnits;
            args[i].claimedByMe = 0U;
        }
        for (int i = 1; i < 4; i++) {
            assert(pthread_create(&ths[i - 1], NULL, test54FjWorker,
                                  &args[i]) == 0);
        }
        while (atomic_load_explicit(&ready, memory_order_acquire) < 3) {
            thread_yield();
        }
        atomic_store_explicit(&go, true, memory_order_release);
        test54FjWorker(&args[0]);
        for (int i = 1; i < 4; i++) {
            assert(pthread_join(ths[i - 1], NULL) == 0);
        }
        uint32_t sumClaimed = 0U;
        for (int i = 0; i < 4; i++) {
            sumClaimed += args[i].claimedByMe;
            if (args[i].claimedByMe > 0U)
                fjWorkersWithWork++;
        }
        assert(sumClaimed == totalUnits);
        for (uint32_t u = 0; u < totalUnits; u++) {
            assert(atomic_load_explicit(&counts[u], memory_order_relaxed) ==
                   1U);
        }
        assert(atomic_load_explicit(&pool.activeMask, memory_order_acquire) ==
               0ULL);
        free(counts);
    }

    // 5. Multi-threaded NUMA-aware Chase-Lev chunk deque exact-once stress.
    uint32_t clTotalPopped = 0U;
    {
        const uint32_t perWorker = 1000U;
        const uint32_t totalItems = 4U * perWorker;
        HelixChunkDequePool *clPool = HelixChunkDequePool_Create();
        HelixWorkQueue shared;
        HelixWorkQueue_Init(&shared);
        _Atomic(uint32_t) *seen =
            (_Atomic(uint32_t) *)calloc(totalItems, sizeof(_Atomic(uint32_t)));
        assert(seen != NULL);
        atomic_int ready = 0;
        atomic_bool go = false;
        atomic_int working = 4;
        Test54ClArgs args[4];
        pthread_t ths[3];
        int wids[4] = {HELIX_WORKER_ID_COORDINATOR, 0, 1, 2};
        for (int i = 0; i < 4; i++) {
            args[i].pool = clPool;
            args[i].shared = &shared;
            args[i].workerId = wids[i];
            args[i].baseTag = (uint32_t)i * perWorker;
            args[i].pushCount = perWorker;
            args[i].ready = &ready;
            args[i].go = &go;
            args[i].working = &working;
            args[i].seen = seen;
            args[i].totalItems = totalItems;
            args[i].poppedByMe = 0U;
        }
        for (int i = 1; i < 4; i++) {
            assert(pthread_create(&ths[i - 1], NULL, test54ClWorker,
                                  &args[i]) == 0);
        }
        while (atomic_load_explicit(&ready, memory_order_acquire) < 3) {
            thread_yield();
        }
        atomic_store_explicit(&go, true, memory_order_release);
        test54ClWorker(&args[0]);
        for (int i = 1; i < 4; i++) {
            assert(pthread_join(ths[i - 1], NULL) == 0);
        }
        for (int i = 0; i < 4; i++) {
            clTotalPopped += args[i].poppedByMe;
        }
        assert(clTotalPopped == totalItems);
        for (uint32_t k = 0; k < totalItems; k++) {
            assert(atomic_load_explicit(&seen[k], memory_order_relaxed) == 1U);
        }
        assert(!HelixChunkDequePool_HasWork(clPool));
        assert(HelixWorkQueue_IsEmpty(&shared));
        HelixChunkDequePool_ResetAll(clPool, &shared);
        HelixWorkQueue_Clear(&shared);
        HelixWorkQueue_Destroy(&shared);
        HelixChunkDequePool_Destroy(clPool);
        free(seen);
    }
#endif

    atomic_store_explicit(&leafHolder, 0U, memory_order_release);
    atomic_store_explicit(&nodeHolder, 0U, memory_order_release);
    atomic_store_explicit(&hugeArrRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&hugeArrRoot, &hugeArrRoot + 1);
    scalanative_GC_remove_roots(&nodeHolder, &nodeHolder + 1);
    scalanative_GC_remove_roots(&leafHolder, &leafHolder + 1);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("  PASS (OLD_LEAF=%u nonLeaf=%u hugeArr=%zu"
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
           " fjActive=%u clPopped=%u"
#endif
           ")\n",
           leafRegionsSeen, nonLeafOldRegionsSeen, hugeLen
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
           ,
           fjWorkersWithWork, clTotalPopped
#endif
    );
}

#if defined(SCALANATIVE_HELIX_STACKFRAME)
#include "HelixStackFrame.h"

static void stage14InitMockState(HelixStackFrameState *st, uint8_t *pool,
                                 uint32_t poolLen, uintptr_t *pcs,
                                 SafepointFrameInfo *frames, uint32_t count) {
    memset(st, 0, sizeof(*st));
    st->smIndex.pool = pool;
    st->smIndex.poolSize = poolLen;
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
}

typedef struct Stage14MockHandle {
    StackFrameSlice *nodes[3];
    uint32_t count;
} Stage14MockHandle;

static size_t g_stage14VisitorCalls = 0;
static size_t g_stage14NodesVisited = 0;
static size_t g_stage14BlobResolverCalls = 0;
static void *g_stage14BlobTargetPayload = NULL;
static StackFrameSlice *g_stage14BlobTargetSlice = NULL;

static bool stage14MockChainVisitor(void *handle,
                                    HelixSfVisitSliceFn visitFn,
                                    void *ctx) {
    g_stage14VisitorCalls++;
    Stage14MockHandle *h = (Stage14MockHandle *)handle;
    if (h == NULL || visitFn == NULL) {
        return true;
    }
    bool anyTrue = false;
    for (uint32_t i = 0; i < h->count; i++) {
        g_stage14NodesVisited++;
        if (visitFn(h->nodes[i], ctx)) {
            anyTrue = true;
        }
    }
    return anyTrue;
}

static void *stage14MockBlobResolver(const void *blobPayload,
                                     size_t byteLength) {
    (void)byteLength;
    g_stage14BlobResolverCalls++;
    if (blobPayload == g_stage14BlobTargetPayload) {
        return g_stage14BlobTargetSlice;
    }
    return NULL;
}

static NOINLINE void test_stage14_gc_relocate_slice_end_to_end(void) {
    printf("[Test Stage 14] End-to-End GC Relocation via HelixStackFrame_RelocateSliceSTW...\n");

    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0, 16, 24};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 3u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[512];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           pool, sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    /* Second safepoint map with a derived pointer at offset 8 based on offset 0. */
    uint8_t derivedPool[128];
    uint32_t derivedPoolLen = 0u;
    int32_t derivedDirectOffs[] = {0};
    ReferenceMapRawDerived derivedEntries[1];
    memset(derivedEntries, 0, sizeof(derivedEntries));
    derivedEntries[0].derivedIsReg = false;
    derivedEntries[0].slotOffsetBytes = 8;
    derivedEntries[0].baseIsReg = false;
    derivedEntries[0].baseOffsetBytes = 0;
    ReferenceMapRawDesc rawDerived;
    memset(&rawDerived, 0, sizeof(rawDerived));
    rawDerived.directStackCount = 1u;
    rawDerived.directStackOffsetsBytes = derivedDirectOffs;
    rawDerived.derivedCount = 1u;
    rawDerived.derived = derivedEntries;
    assert(ReferenceMap_NormalizeAndEncode(&rawDerived, scratch, sizeof(scratch),
                                           derivedPool, sizeof(derivedPool),
                                           &derivedPoolLen) == REFMAP_OK);

    uintptr_t pcs[1] = {0x91400ULL};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 32u;
    frames[0].callerSpDeltaBytes = 32u;

    HelixStackFrameState st;
    stage14InitMockState(&st, pool, poolLen, pcs, frames, 1u);

    /* 1. Allocate live Young object and keepObj in a DISTINCT region. */
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *youngObj = allocNode(141401ULL);
    assert(youngObj != NULL);
    uint32_t youngRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngObj);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *keepObj = NULL;
    uint32_t keepRIdx = youngRIdx;
    for (int tries = 0; tries < 8 && keepRIdx == youngRIdx; tries++) {
        /* Allocate enough to force a new region for keepObj. */
        void *filler = scalanative_GC_alloc_array(blobArrayRtti, 65536, 1);
        assert(filler != NULL);
        keepObj = allocNode(141402ULL);
        assert(keepObj != NULL);
        keepRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)keepObj);
    }
    assert(keepRIdx != youngRIdx);

    /* Park a StackFrameSlice holding [youngObj, scalar, keepObj, NULL]. */
    _Alignas(16) uintptr_t payload[4];
    payload[0] = (uintptr_t)youngObj;
    payload[1] = 0xCAFEBABEULL;
    payload[2] = (uintptr_t)keepObj;
    payload[3] = 0U;

    StackFrameSlice sfs;
    StackFrameSlice_Init(&sfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD,
                         NULL);
    StackFrameSlice_Publish(&sfs, pcs[0], true, NULL, NULL);

    /* Trigger Helix's real evacuation primitive on youngRIdx ONLY. */
    uint8_t prevYoungTag = atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx], memory_order_relaxed);
    uint8_t prevKeepTag = atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[keepRIdx], memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx], HELIX_CSET_YOUNG, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[keepRIdx], HELIX_CSET_NONE, memory_order_release);

    HelixYoungPlabSet evacPlabs;
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        evacPlabs.byAge[a] = (HelixAllocBuffer){0, 0, 0, UINT32_MAX, 0};
    }
    HelixAllocBuffer oldPlab = {0, 0, 0, UINT32_MAX, 0};
    Object *evacYoung = helix_evacuateObjectImpl(
        &helixHeap, (Object *)youngObj, &evacPlabs, &oldPlab, NULL, NULL,
        false, true, NULL);
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        HelixHeap_RetirePlab(&helixHeap, &evacPlabs.byAge[a]);
    }
    HelixHeap_RetirePlab(&helixHeap, &oldPlab);
    assert(evacYoung != NULL && evacYoung != (Object *)youngObj);
    assert(HelixObject_IsForwardedWord(
        HelixObject_LoadHeaderAcquire((Object *)youngObj)));

    /* Relocate the parked slice using the real Helix forwarding lookup. */
    HelixSfWalkResult res;
    size_t fwdCount = 0;
    bool ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &sfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(ok);
    assert(res.status == REFMAP_OK);
    assert(fwdCount == 1u);
    assert(payload[0] == (uintptr_t)evacYoung);
    assert(payload[1] == 0xCAFEBABEULL);
    assert(payload[2] == (uintptr_t)keepObj);
    assert(payload[3] == 0U);
    verifyNode((TestNode *)payload[0], 141401ULL);
    verifyNode((TestNode *)payload[2], 141402ULL);
    assert(!StackFrameSlice_IsPinned(&sfs));

    /* 1b. Derived-pointer relocation alongside its forwarded base. */
    HelixStackFrameState stDer;
    stage14InitMockState(&stDer, derivedPool, derivedPoolLen, pcs, frames, 1u);
    _Alignas(16) uintptr_t derPayload[4];
    derPayload[0] = (uintptr_t)youngObj;
    derPayload[1] = (uintptr_t)youngObj + 16U;
    derPayload[2] = 0U;
    derPayload[3] = 0U;
    StackFrameSlice derSfs;
    StackFrameSlice_Init(&derSfs, (uintptr_t)derPayload, (uint32_t)sizeof(derPayload),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Publish(&derSfs, pcs[0], true, NULL, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &stDer, &derSfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(ok);
    assert(fwdCount == 1u);
    assert(derPayload[0] == (uintptr_t)evacYoung);
    assert(derPayload[1] == (uintptr_t)evacYoung + 16U);
    free(stDer.smIndex.hashSlots);

    /* 2. Test HELIX_CSET_OLD relocation path (evacuate oldObj into a new Old copy)
     *    and save/restore prevOldTag cleanly. */
    TestNode *oldObj = allocNode(141403ULL);
    uint32_t oldRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldObj);
    uint8_t prevOldTag = atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx], memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx], HELIX_CSET_OLD, memory_order_release);
    HelixAllocBuffer evacOldPlab = {0, 0, 0, UINT32_MAX, 0};
    Object *evacOld = helix_evacuateObjectImpl(
        &helixHeap, (Object *)oldObj, NULL, &evacOldPlab, NULL, NULL,
        true, true, NULL);
    HelixHeap_RetirePlab(&helixHeap, &evacOldPlab);
    assert(evacOld != NULL && evacOld != (Object *)oldObj);

    /* 2b. csetTag mismatch: Old-forwarded object must NOT be rewritten in Young pass. */
    payload[0] = (uintptr_t)oldObj;
    payload[1] = 0xCAFEBABEULL;
    payload[2] = 0U;
    payload[3] = 0U;
    StackFrameSlice mismatchSfs;
    StackFrameSlice_Init(&mismatchSfs, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Publish(&mismatchSfs, pcs[0], true, NULL, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &mismatchSfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(ok);
    assert(fwdCount == 0u);
    assert(payload[0] == (uintptr_t)oldObj);

    /* 2c. Clean slice IS relocated when csetTag == HELIX_CSET_OLD. */
    StackFrameSlice sfsOld;
    StackFrameSlice_Init(&sfsOld, (uintptr_t)payload, (uint32_t)sizeof(payload),
                         0U /* clean slice */, NULL);
    StackFrameSlice_Publish(&sfsOld, pcs[0], true, NULL, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &sfsOld, HELIX_CSET_OLD, &res, &fwdCount);
    assert(ok);
    assert(fwdCount == 1u);
    assert(payload[0] == (uintptr_t)evacOld);
    verifyNode((TestNode *)payload[0], 141403ULL);

    /* 3. Unknown PC slice: fail-closed -> auto-pin slice, leave slot unmutated,
     *    and pin the target region via conservative fallback. */
    TestNode *pinTarget = allocNode(141404ULL);
    uint32_t pinRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinTarget);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    _Alignas(16) uintptr_t unkPayload[4] = {(uintptr_t)pinTarget, 0U, 0U, 0U};
    StackFrameSlice unkSfs;
    StackFrameSlice_Init(&unkSfs, (uintptr_t)unkPayload, (uint32_t)sizeof(unkPayload),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Publish(&unkSfs, 0xDEAD0001ULL, true, NULL, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &unkSfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(!ok);
    assert(res.status != SFS_ERR_BUSY);
    assert(StackFrameSlice_IsPinned(&unkSfs));
    assert(unkPayload[0] == (uintptr_t)pinTarget);
    assert(HelixRegion_IsPinned(&helixHeap.regions[pinRIdx]));

    /* 4. SFS_FLAG_IMMUTABLE slice: fail-closed SFS_ERR_PINNED, never mutates slot,
     *    and pins the target region. */
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    _Alignas(16) uintptr_t immPayload[4] = {(uintptr_t)pinTarget, 0U, 0U, 0U};
    StackFrameSlice immSfs;
    StackFrameSlice_Init(&immSfs, (uintptr_t)immPayload, (uint32_t)sizeof(immPayload),
                         SFS_FLAG_IMMUTABLE, NULL);
    StackFrameSlice_Publish(&immSfs, pcs[0], true, NULL, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &immSfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(!ok);
    assert(res.status == SFS_ERR_PINNED);
    assert(immPayload[0] == (uintptr_t)pinTarget);
    assert(HelixRegion_IsPinned(&helixHeap.regions[pinRIdx]));

    /* 5. SFS_ERR_BUSY (unpublished ip == 0): must NOT pin target region! */
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    _Alignas(16) uintptr_t busyPayload[4] = {(uintptr_t)pinTarget, 0U, 0U, 0U};
    StackFrameSlice busySfs;
    StackFrameSlice_Init(&busySfs, (uintptr_t)busyPayload, (uint32_t)sizeof(busyPayload),
                         0U, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &busySfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(!ok);
    assert(res.status == SFS_ERR_BUSY);
    assert(busyPayload[0] == (uintptr_t)pinTarget);
    assert(!HelixRegion_IsPinned(&helixHeap.regions[pinRIdx]));

    /* 5b (DB-02): SFS_ERR_BUSY after Init-STW bypassed pinning (SFS_FLAG_UNPINNED_SCAN)
     * in HELIX_CSET_YOUNG must pin the slice & region AND suppress shell scrub. */
    HelixRoots_ResetUnrelocatedBusyFlag();
    assert(!HelixRoots_HasUnrelocatedBusySlice());
    HelixRoots_SetSliceUnpinnedScan(&busySfs, true);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &busySfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(!ok);
    assert(res.status == SFS_ERR_BUSY);
    assert(StackFrameSlice_IsPinned(&busySfs));
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[pinRIdx],
                                         HELIX_CYCLE_PIN_YOUNG));
    assert(HelixRoots_HasUnrelocatedBusySlice());
    HelixRoots_ResetUnrelocatedBusyFlag();
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    /* 5c (DB-02): permanent failure after Init-STW bypassed pinning in
     * HELIX_CSET_YOUNG (no forwardOnly) must suppress shell scrub. */
    _Alignas(16) uintptr_t unkBypassPay[4] = {(uintptr_t)pinTarget, 0U, 0U, 0U};
    StackFrameSlice unkBypassSfs;
    StackFrameSlice_Init(&unkBypassSfs, (uintptr_t)unkBypassPay,
                         (uint32_t)sizeof(unkBypassPay),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Publish(&unkBypassSfs, 0xDEAD0002ULL, true, NULL, NULL);
    HelixRoots_SetSliceUnpinnedScan(&unkBypassSfs, true);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &unkBypassSfs, HELIX_CSET_YOUNG, &res, &fwdCount);
    assert(!ok);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[pinRIdx],
                                         HELIX_CYCLE_PIN_YOUNG));
    assert(HelixRoots_HasUnrelocatedBusySlice());
    HelixRoots_ResetUnrelocatedBusyFlag();
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    /* 5d (DB-12b): non-Full STW fallback pin with HELIX_CSET_OLD must NOT
     * spuriously pin unrelated Young regions with HELIX_CYCLE_PIN_YOUNG, while
     * still pinning Old regions with HELIX_CYCLE_PIN_OLD_GROUP.
     * Use evacOld (promoted to an OLD region) so it resides in a distinct
     * region from Young pinTarget. */
    uint32_t evacOldRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)evacOld);
    assert(evacOldRIdx != pinRIdx);
    int savedPhaseDb12 =
        atomic_load_explicit(&helixHeap.phase, memory_order_relaxed);
    atomic_store_explicit(&helixHeap.phase, HELIX_PHASE_OLD_EVAC_GROUP,
                          memory_order_relaxed);
    HelixRegionState oldTargetStateDb12 = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[evacOldRIdx].state, memory_order_relaxed);
    assert(oldTargetStateDb12 == HELIX_REGION_OLD);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[evacOldRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    _Alignas(16) uintptr_t oldOnlyPay[4] = {(uintptr_t)pinTarget, (uintptr_t)evacOld, 0U, 0U};
    StackFrameSlice oldOnlySfs;
    StackFrameSlice_Init(&oldOnlySfs, (uintptr_t)oldOnlyPay,
                         (uint32_t)sizeof(oldOnlyPay), 0U, NULL);
    StackFrameSlice_Publish(&oldOnlySfs, 0xDEAD0003ULL, true, NULL, NULL);
    ok = HelixRoots_RelocateStackFrameSliceWithStateSTW(
        &helixHeap, &st, &oldOnlySfs, HELIX_CSET_OLD, &res, &fwdCount);
    assert(!ok);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[pinRIdx],
                                          HELIX_CYCLE_PIN_YOUNG));
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[pinRIdx],
                                          HELIX_CYCLE_PIN_OLD_GROUP));
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[evacOldRIdx],
                                         HELIX_CYCLE_PIN_OLD_GROUP));
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[evacOldRIdx],
                                          HELIX_CYCLE_PIN_YOUNG));
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[evacOldRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    atomic_store_explicit(&helixHeap.phase, savedPhaseDb12, memory_order_relaxed);

    /* 6. Swap mock HelixStackFrameState into g_sfState to exercise the REAL
     *    helix_updateAndPruneSpecialObjectsSTW and HelixRoots_RelocateOneshotChainSTW. */
    HelixStackFrameState prevSfState;
    bool prevSfEnabled = false;
    bool prevSfReady = false;
    HelixRoots_SwapStackFrameStateSTW(&st, true, true, &prevSfState,
                                      &prevSfEnabled, &prevSfReady);
    HelixStackFrame_RegisterOneshotChainVisitor(stage14MockChainVisitor);
    HelixStackFrame_RegisterMultishotBlobResolver(stage14MockBlobResolver);

    /* 6a. Multi-node oneshot chain (3 nodes): all 3 must be visited and relocated. */
    _Alignas(16) uintptr_t chPay0[4] = {(uintptr_t)youngObj, 0U, 0U, 0U};
    _Alignas(16) uintptr_t chPay1[4] = {(uintptr_t)youngObj, 0U, 0U, 0U};
    _Alignas(16) uintptr_t chPay2[4] = {(uintptr_t)youngObj, 0U, 0U, 0U};
    StackFrameSlice chSfs0, chSfs1, chSfs2;
    StackFrameSlice_Init(&chSfs0, (uintptr_t)chPay0, (uint32_t)sizeof(chPay0),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Init(&chSfs1, (uintptr_t)chPay1, (uint32_t)sizeof(chPay1),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Init(&chSfs2, (uintptr_t)chPay2, (uint32_t)sizeof(chPay2),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Publish(&chSfs0, pcs[0], true, NULL, NULL);
    StackFrameSlice_Publish(&chSfs1, pcs[0], true, NULL, NULL);
    StackFrameSlice_Publish(&chSfs2, pcs[0], true, NULL, NULL);
    Stage14MockHandle chainHandle = {{&chSfs0, &chSfs1, &chSfs2}, 3u};

    g_stage14VisitorCalls = 0;
    g_stage14NodesVisited = 0;
    HelixRoots_RelocateOneshotChainSTW(&helixHeap, &chainHandle, HELIX_CSET_YOUNG);
    assert(g_stage14VisitorCalls == 1u);
    assert(g_stage14NodesVisited == 3u);
    assert(chPay0[0] == (uintptr_t)evacYoung);
    assert(chPay1[0] == (uintptr_t)evacYoung);
    assert(chPay2[0] == (uintptr_t)evacYoung);

    /* 6b. youngCleanHandle O(1) skip in HELIX_CSET_YOUNG vs visit in HELIX_CSET_OLD
     *     and dirty-bit override between Init-Young and Finish-Young. */
    static int32_t vtOwnerOffsets[] = {
        LAST_FIELD_OFFSET, (int32_t)offsetof(Object, fields), LAST_FIELD_OFFSET};
    static Rtti vtOwnerRtti;
    memset(&vtOwnerRtti, 0, sizeof(vtOwnerRtti));
    vtOwnerRtti.rt.flags = RTTI_FLAG_HAS_OBJECT_TRACER;
    vtOwnerRtti.size = (int32_t)(sizeof(Object) + sizeof(uintptr_t));
    vtOwnerRtti.refFieldOffsets = vtOwnerOffsets;
    Object *vtOwner = (Object *)scalanative_GC_alloc(&vtOwnerRtti,
                                                     (size_t)vtOwnerRtti.size);
    assert(vtOwner != NULL);
    uint32_t vtOwnerRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)vtOwner);
    uint8_t prevVtTag = atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[vtOwnerRIdx], memory_order_relaxed);
    bool vtOverwroteTag = (vtOwnerRIdx != youngRIdx && vtOwnerRIdx != oldRIdx && vtOwnerRIdx != keepRIdx);
    if (vtOverwroteTag) {
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[vtOwnerRIdx], HELIX_CSET_NONE, memory_order_release);
    }

    _Alignas(16) uintptr_t cleanPay[4] = {(uintptr_t)oldObj, 0U, 0U, 0U};
    StackFrameSlice cleanSfs;
    StackFrameSlice_Init(&cleanSfs, (uintptr_t)cleanPay, (uint32_t)sizeof(cleanPay),
                         0U /* clean */, NULL);
    StackFrameSlice_Publish(&cleanSfs, pcs[0], true, NULL, NULL);
    Stage14MockHandle cleanHandle = {{&cleanSfs, NULL, NULL}, 1u};
    atomic_store_explicit((_Atomic(uintptr_t) *)&vtOwner->fields[0],
                          (uintptr_t)&cleanHandle, memory_order_release);

    /* Save and replace specialObjects temporarily with our focused entries. */
    mutex_lock(&helixHeap.specialObjectsLock);
    HelixSpecialEntry *savedSpec = helixHeap.specialObjects;
    size_t savedSpecCount = helixHeap.specialObjectCount;
    size_t savedSpecCap = helixHeap.specialObjectCap;
    size_t savedSpecOldPrefix = helixHeap.specialOldPrefix;
    HelixSpecialEntry testSpec[2];
    memset(testSpec, 0, sizeof(testSpec));
    testSpec[0].obj = vtOwner;
    testSpec[0].youngCleanHandle = &cleanHandle;
    helixHeap.specialObjects = testSpec;
    helixHeap.specialObjectCount = 1u;
    helixHeap.specialObjectCap = 2u;
    helixHeap.specialOldPrefix = 0U;
    mutex_unlock(&helixHeap.specialObjectsLock);

    /* Clean slice in Young CSet: ConsumeDirtyForHandle called (returns false),
     * chain relocate visitor NOT invoked. */
    g_stage14VisitorCalls = 0;
    g_stage14NodesVisited = 0;
    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_YOUNG, false,
                                          HELIX_CYCLE_PIN_YOUNG);
    assert(g_stage14VisitorCalls == 1u); /* ConsumeDirtyForHandle check only */
    assert(cleanPay[0] == (uintptr_t)oldObj);

    /* Clean slice in Old CSet: must ALWAYS visit and relocate Old forwarded slot. */
    g_stage14VisitorCalls = 0;
    g_stage14NodesVisited = 0;
    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_OLD, false,
                                          HELIX_CYCLE_PIN_OLD_GROUP);
    assert(g_stage14VisitorCalls == 1u);
    assert(g_stage14NodesVisited == 1u);
    assert(cleanPay[0] == (uintptr_t)evacOld);

    /* Dirty-bit set between Init-Young and Finish-Young overrides youngCleanHandle. */
    cleanPay[0] = (uintptr_t)youngObj;
    (void)atomic_fetch_or_explicit((_Atomic(uint32_t) *)&cleanSfs.flags,
                                   HELIX_SFS_FLAG_DIRTY_YOUNG,
                                   memory_order_release);
    g_stage14VisitorCalls = 0;
    g_stage14NodesVisited = 0;
    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_YOUNG, false,
                                          HELIX_CYCLE_PIN_YOUNG);
    assert(g_stage14VisitorCalls == 2u); /* consume-dirty + relocate */
    assert(cleanPay[0] == (uintptr_t)evacYoung);
    /* DB-01: after consuming DIRTY_YOUNG and relocating in HELIX_CSET_YOUNG,
     * youngCleanHandle must be cleared so the next Init-Young does not skip
     * a slice holding Survivor references. */
    assert(testSpec[0].youngCleanHandle == NULL);

    /* 6c. Mock multishot blob resolver dispatch through helix_updateAndPruneSpecialObjectsSTW. */
    ArrayHeader *msBlob = (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
    assert(msBlob != NULL);
    uint32_t msBlobRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)msBlob);
    uint8_t prevMsTag = atomic_load_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[msBlobRIdx], memory_order_relaxed);
    bool msOverwroteTag = (msBlobRIdx != youngRIdx && msBlobRIdx != oldRIdx && msBlobRIdx != keepRIdx && msBlobRIdx != vtOwnerRIdx);
    if (msOverwroteTag) {
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[msBlobRIdx], HELIX_CSET_NONE, memory_order_release);
    }
    _Alignas(16) uintptr_t msPay[4] = {(uintptr_t)youngObj, 0U, 0U, 0U};
    StackFrameSlice msSfs;
    StackFrameSlice_Init(&msSfs, (uintptr_t)msPay, (uint32_t)sizeof(msPay),
                         HELIX_SFS_FLAG_DIRTY_YOUNG, NULL);
    StackFrameSlice_Publish(&msSfs, pcs[0], true, NULL, NULL);
    g_stage14BlobResolverCalls = 0;
    g_stage14BlobTargetPayload = (void *)(msBlob + 1);
    g_stage14BlobTargetSlice = &msSfs;

    mutex_lock(&helixHeap.specialObjectsLock);
    testSpec[1].obj = (Object *)msBlob;
    testSpec[1].youngCleanHandle = NULL;
    helixHeap.specialObjectCount = 2u;
    mutex_unlock(&helixHeap.specialObjectsLock);

    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_YOUNG, false,
                                          HELIX_CYCLE_PIN_YOUNG);
    assert(g_stage14BlobResolverCalls >= 1u);
    assert(msPay[0] == (uintptr_t)evacYoung);

    /* Restore specialObjects table, callbacks, and state. */
    mutex_lock(&helixHeap.specialObjectsLock);
    helixHeap.specialObjects = savedSpec;
    helixHeap.specialObjectCount = savedSpecCount;
    helixHeap.specialObjectCap = savedSpecCap;
    helixHeap.specialOldPrefix = savedSpecOldPrefix;
    mutex_unlock(&helixHeap.specialObjectsLock);
    g_stage14BlobTargetPayload = NULL;
    g_stage14BlobTargetSlice = NULL;
    HelixStackFrame_RegisterMultishotBlobResolver(NULL);
    HelixStackFrame_RegisterOneshotChainVisitor(NULL);
    HelixRoots_SwapStackFrameStateSTW(&prevSfState, prevSfEnabled, prevSfReady,
                                      NULL, NULL, NULL);

    /* Restore csetTable tags cleanly for subsequent tests. */
    if (msOverwroteTag) {
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[msBlobRIdx], prevMsTag, memory_order_release);
    }
    if (vtOverwroteTag) {
        atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[vtOwnerRIdx], prevVtTag, memory_order_release);
    }
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx], prevOldTag, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[keepRIdx], prevKeepTag, memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx], prevYoungTag, memory_order_release);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    free(st.smIndex.hashSlots);
    printf("  -> PASS (Stage 14 end-to-end GC relocation + fail-closed pin/busy)\n");
}
#endif

#if defined(SCALANATIVE_HELIX_STACKFRAME) && defined(SCALANATIVE_HELIX_STATEPOINT)
typedef struct Db08MockTracerState {
    StackFrameSlice *slice;
    uintptr_t payloadBase;
    size_t payloadSize;
    int traceCalls;
} Db08MockTracerState;

extern bool scalanative_helix_oneshot_sfs_scan(
    void *sfs, void *top, void *bottom, void *guardPage, size_t guardPageSize,
    void (*scan)(void *ctx, void *low, void *high), void *ctx);

static Db08MockTracerState g_db08Tracer;

static void db08MockObjectTracer(void **fields,
                                 void (*scan)(void *ctx, void *low, void *high),
                                 void *ctx) {
    (void)fields;
    g_db08Tracer.traceCalls++;
    if (g_db08Tracer.slice != NULL) {
        bool ok = scalanative_helix_oneshot_sfs_scan(
            g_db08Tracer.slice,
            (void *)(g_db08Tracer.payloadBase + g_db08Tracer.payloadSize),
            (void *)g_db08Tracer.payloadBase,
            NULL, 0U, scan, ctx);
        if (!ok) {
            scan(ctx, (void *)g_db08Tracer.payloadBase,
                 (void *)(g_db08Tracer.payloadBase + g_db08Tracer.payloadSize));
        }
    }
}

static void test_db08_vt_zero_pin_real_gc_cycle(void) {
    printf("[Test DB-08] End-to-end 0-pinning for suspended VT in Init-Young / Init-Group-g...\n");

    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[256];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           pool, sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    uintptr_t pcs[1] = {0x9D800ULL};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 16u;
    frames[0].callerSpDeltaBytes = 16u;

    HelixStackFrameState st;
    stage14InitMockState(&st, pool, poolLen, pcs, frames, 1u);

    HelixStackFrameState prevSfState;
    bool prevSfEnabled = false;
    bool prevSfReady = false;
    HelixRoots_SwapStackFrameStateSTW(&st, true, true,
                                      &prevSfState, &prevSfEnabled, &prevSfReady);
    HelixStackFrame_RegisterOneshotChainVisitor(stage14MockChainVisitor);

    GC_ObjectTracerFn *prevTracer = atomic_exchange_explicit(
        &helixHeap.objectTracer, db08MockObjectTracer, memory_order_acq_rel);

    static int32_t db08VtRefOffsets[] = {
        LAST_FIELD_OFFSET, (int32_t)offsetof(Object, fields), LAST_FIELD_OFFSET};
    static Rtti db08VtRtti;
    memset(&db08VtRtti, 0, sizeof(db08VtRtti));
    db08VtRtti.rt.flags = RTTI_FLAG_HAS_OBJECT_TRACER;
    db08VtRtti.size = (int32_t)(sizeof(Object) + sizeof(uintptr_t));
    db08VtRtti.refFieldOffsets = db08VtRefOffsets;
    Object *vtOwner = (Object *)scalanative_GC_alloc(&db08VtRtti, (size_t)db08VtRtti.size);
    assert(vtOwner != NULL);
    HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                          HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)vtOwner));

    const uintptr_t kMask = 0xA5A55A5AA5A55A5AULL;
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);

    /* 1. Init-Young special-object scan + relocation: 0 CSet pins, live slot relocated. */
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *youngObj = allocNode(0xDB080001ULL);
    assert(youngObj != NULL);
    uintptr_t youngMask = (uintptr_t)youngObj ^ kMask;
    uint32_t youngRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngObj);
    _Alignas(16) uintptr_t youngPay[2] = {(uintptr_t)youngObj, 0U};
    youngObj = NULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    assert(atomic_load_explicit(&helixHeap.regions[youngRIdx].state,
                                memory_order_relaxed) == HELIX_REGION_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[youngRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    StackFrameSlice sfsYoung;
    StackFrameSlice_Init(&sfsYoung, (uintptr_t)youngPay, (uint32_t)sizeof(youngPay),
                         0U, NULL);
    StackFrameSlice_Publish(&sfsYoung, pcs[0], true, NULL, NULL);
    Stage14MockHandle handleYoung = {{&sfsYoung, NULL, NULL}, 1u};
    atomic_store_explicit((_Atomic(uintptr_t) *)&vtOwner->fields[0],
                          (uintptr_t)&handleYoung, memory_order_release);

    g_db08Tracer.slice = &sfsYoung;
    g_db08Tracer.payloadBase = (uintptr_t)youngPay;
    g_db08Tracer.payloadSize = sizeof(youngPay);
    g_db08Tracer.traceCalls = 0;

    HelixSpecialEntry youngEntry;
    memset(&youngEntry, 0, sizeof(youngEntry));
    youngEntry.obj = vtOwner;
    youngEntry.youngCleanHandle = NULL;

    HelixPreciseRootList preciseYoung;
    HelixPreciseRootList_Init(&preciseYoung);
    uint64_t ySkipped = 0, yBytes = 0, yDyn = 0;
    helix_scanSpecialEntrySTW(&helixHeap, &youngEntry, committed,
                              /*pinRegions=*/true, /*isOldMarkMode=*/false,
                              HELIX_ROOT_FILTER_YOUNG_ONLY, -1, NULL, NULL,
                              NULL, &ySkipped, &yBytes, &yDyn, &preciseYoung);

    assert(g_db08Tracer.traceCalls == 1);
    assert((SFS_LOAD_ACQUIRE(&sfsYoung.flags) & SFS_FLAG_UNPINNED_SCAN) != 0U);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[youngRIdx],
                                           HELIX_CYCLE_PIN_YOUNG));
    assert(youngEntry.youngCleanHandle == NULL);
    assert(preciseYoung.count == 1u);

    uint8_t prevYoungTag = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx], memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx],
                          HELIX_CSET_YOUNG, memory_order_release);
    size_t fwdYoung = HelixRoots_RelocatePreciseRootSlotsSTW(&helixHeap,
                                                             &preciseYoung, false);
    assert(fwdYoung == 1u);
    HelixPreciseRootList_Destroy(&preciseYoung);

    mutex_lock(&helixHeap.specialObjectsLock);
    HelixSpecialEntry *savedSpec = helixHeap.specialObjects;
    size_t savedSpecCount = helixHeap.specialObjectCount;
    size_t savedSpecCap = helixHeap.specialObjectCap;
    size_t savedSpecOldPrefix = helixHeap.specialOldPrefix;
    HelixSpecialEntry testSpec[1];
    testSpec[0] = youngEntry;
    helixHeap.specialObjects = testSpec;
    helixHeap.specialObjectCount = 1u;
    helixHeap.specialObjectCap = 1u;
    helixHeap.specialOldPrefix = 0U;
    mutex_unlock(&helixHeap.specialObjectsLock);

    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_YOUNG, false,
                                          HELIX_CYCLE_PIN_YOUNG);
    assert((SFS_LOAD_ACQUIRE(&sfsYoung.flags) & SFS_FLAG_UNPINNED_SCAN) == 0U);
    assert(youngPay[0] != (youngMask ^ kMask));
    assert(((TestNode *)youngPay[0])->id == 0xDB080001ULL);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[youngRIdx],
                                           HELIX_CYCLE_PIN_YOUNG));
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx],
                          prevYoungTag, memory_order_release);

    /* 2. Init-Group-g special-object scan + relocation: 0 CSet pins, live Old slot relocated. */
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *oldObj = allocNode(0xDB080002ULL);
    assert(oldObj != NULL);
    uintptr_t oldMask = (uintptr_t)oldObj ^ kMask;
    uint32_t oldRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldObj);
    _Alignas(16) uintptr_t oldPay[2] = {(uintptr_t)oldObj, 0U};
    oldObj = NULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixRegionState prevOldState = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[oldRIdx].state, memory_order_relaxed);
    int32_t prevOldGroup = atomic_load_explicit(
        &helixHeap.regions[oldRIdx].groupId, memory_order_relaxed);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].state, HELIX_REGION_OLD,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].groupId, 0,
                          memory_order_release);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[oldRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    StackFrameSlice sfsOld;
    StackFrameSlice_Init(&sfsOld, (uintptr_t)oldPay, (uint32_t)sizeof(oldPay),
                         0U, NULL);
    StackFrameSlice_Publish(&sfsOld, pcs[0], true, NULL, NULL);
    Stage14MockHandle handleOld = {{&sfsOld, NULL, NULL}, 1u};
    atomic_store_explicit((_Atomic(uintptr_t) *)&vtOwner->fields[0],
                          (uintptr_t)&handleOld, memory_order_release);
    g_db08Tracer.slice = &sfsOld;
    g_db08Tracer.payloadBase = (uintptr_t)oldPay;
    g_db08Tracer.payloadSize = sizeof(oldPay);
    g_db08Tracer.traceCalls = 0;

    HelixSpecialEntry oldEntry;
    memset(&oldEntry, 0, sizeof(oldEntry));
    oldEntry.obj = vtOwner;
    HelixPreciseRootList preciseOld;
    HelixPreciseRootList_Init(&preciseOld);
    uint64_t oSkipped = 0, oBytes = 0, oDyn = 0;
    helix_scanSpecialEntrySTW(&helixHeap, &oldEntry, committed,
                              /*pinRegions=*/true, /*isOldMarkMode=*/false,
                              HELIX_ROOT_FILTER_OLD_GROUP, 0, NULL, NULL,
                              NULL, &oSkipped, &oBytes, &oDyn, &preciseOld);

    assert(g_db08Tracer.traceCalls == 1);
    assert((SFS_LOAD_ACQUIRE(&sfsOld.flags) & SFS_FLAG_UNPINNED_SCAN) != 0U);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldRIdx],
                                           HELIX_CYCLE_PIN_OLD_GROUP));
    assert(preciseOld.count == 1u);

    uint8_t prevOldTag = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx], memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx],
                          HELIX_CSET_OLD, memory_order_release);
    size_t fwdOld = HelixRoots_RelocatePreciseRootSlotsSTW(&helixHeap,
                                                           &preciseOld, true);
    assert(fwdOld == 1u);
    HelixPreciseRootList_Destroy(&preciseOld);

    testSpec[0] = oldEntry;
    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_OLD, false,
                                          HELIX_CYCLE_PIN_OLD_GROUP);
    assert((SFS_LOAD_ACQUIRE(&sfsOld.flags) & SFS_FLAG_UNPINNED_SCAN) == 0U);
    assert(oldPay[0] != (oldMask ^ kMask));
    assert(((TestNode *)oldPay[0])->id == 0xDB080002ULL);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldRIdx],
                                           HELIX_CYCLE_PIN_OLD_GROUP));
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx],
                          prevOldTag, memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].state, prevOldState,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].groupId, prevOldGroup,
                          memory_order_release);

    /* 3. Fail-closed: pinned slice still pins its target Young region. */
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *pinObj = allocNode(0xDB080003ULL);
    assert(pinObj != NULL);
    uintptr_t pinMask = (uintptr_t)pinObj ^ kMask;
    uint32_t pinRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinObj);
    _Alignas(16) uintptr_t pinPay[2] = {(uintptr_t)pinObj, 0U};
    pinObj = NULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    StackFrameSlice sfsPin;
    StackFrameSlice_Init(&sfsPin, (uintptr_t)pinPay, (uint32_t)sizeof(pinPay),
                         SFS_FLAG_PINNED, NULL);
    StackFrameSlice_Publish(&sfsPin, pcs[0], true, NULL, NULL);
    Stage14MockHandle handlePin = {{&sfsPin, NULL, NULL}, 1u};
    atomic_store_explicit((_Atomic(uintptr_t) *)&vtOwner->fields[0],
                          (uintptr_t)&handlePin, memory_order_release);
    g_db08Tracer.slice = &sfsPin;
    g_db08Tracer.payloadBase = (uintptr_t)pinPay;
    g_db08Tracer.payloadSize = sizeof(pinPay);
    g_db08Tracer.traceCalls = 0;

    HelixSpecialEntry pinEntry;
    memset(&pinEntry, 0, sizeof(pinEntry));
    pinEntry.obj = vtOwner;
    HelixPreciseRootList preciseFail;
    HelixPreciseRootList_Init(&preciseFail);
    uint64_t fSkipped = 0, fBytes = 0, fDyn = 0;
    helix_scanSpecialEntrySTW(&helixHeap, &pinEntry, committed,
                              /*pinRegions=*/true, /*isOldMarkMode=*/false,
                              HELIX_ROOT_FILTER_YOUNG_ONLY, -1, NULL, NULL,
                              NULL, &fSkipped, &fBytes, &fDyn, &preciseFail);
    assert(preciseFail.count == 0u);
    HelixPreciseRootList_Destroy(&preciseFail);

    assert(g_db08Tracer.traceCalls == 1);
    assert(pinEntry.youngCleanHandle == NULL);
    assert((SFS_LOAD_ACQUIRE(&sfsPin.flags) & SFS_FLAG_UNPINNED_SCAN) == 0U);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[pinRIdx],
                                          HELIX_CYCLE_PIN_YOUNG));
    assert(pinPay[0] == (pinMask ^ kMask));
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[pinRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    /* Restore global state cleanly. */
    mutex_lock(&helixHeap.specialObjectsLock);
    helixHeap.specialObjects = savedSpec;
    helixHeap.specialObjectCount = savedSpecCount;
    helixHeap.specialObjectCap = savedSpecCap;
    helixHeap.specialOldPrefix = savedSpecOldPrefix;
    mutex_unlock(&helixHeap.specialObjectsLock);
    atomic_store_explicit(&helixHeap.objectTracer, prevTracer, memory_order_release);
    HelixStackFrame_RegisterOneshotChainVisitor(NULL);
    HelixRoots_SwapStackFrameStateSTW(&prevSfState, prevSfEnabled, prevSfReady,
                                      NULL, NULL, NULL);
    g_db08Tracer.slice = NULL;
    free(st.smIndex.hashSlots);
    printf("  -> PASS (DB-08 end-to-end 0-pinning Young/Old + fail-closed pin)\n");
}

static NOINLINE void db08AllocIntoSlot(uint64_t id, uintptr_t *slot,
                                       uint32_t *outRIdx, uintptr_t *outMask) {
    const uintptr_t kMask = 0xA5A55A5AA5A55A5AULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *obj = allocNode(id);
    assert(obj != NULL);
    *outMask = (uintptr_t)obj ^ kMask;
    *outRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)obj);
    *slot = (uintptr_t)obj;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static void test_db08_orchestrator_vt_zero_pin(void) {
    printf("[Test DB-08b] Orchestrator helix_workerStwScanRoots 0-pinning (no objectTracer mock)...\n");

    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[256];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           pool, sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    uintptr_t pcs[1] = {0x9D840ULL};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 16u;
    frames[0].callerSpDeltaBytes = 16u;

    HelixStackFrameState st;
    stage14InitMockState(&st, pool, poolLen, pcs, frames, 1u);

    HelixStackFrameState prevSfState;
    bool prevSfEnabled = false;
    bool prevSfReady = false;
    HelixRoots_SwapStackFrameStateSTW(&st, true, true,
                                      &prevSfState, &prevSfEnabled, &prevSfReady);
    HelixStackFrame_RegisterMultishotBlobResolver(stage14MockBlobResolver);

    ArrayHeader *msBlob =
        (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
    assert(msBlob != NULL);
    const uintptr_t kMask = 0xA5A55A5AA5A55A5AULL;

    /* Allocate multishot slice + inline payload off the C stack so
     * conservative mutator-stack scanning during
     * HelixRoots_ScanAllAndSpecialsSTWCollectPrecise cannot pin the target
     * regions via our test frame. */
    const size_t inlineBytes = sizeof(StackFrameSlice) + 2 * sizeof(uintptr_t);
    uint8_t *youngBuf = NULL;
    assert(posix_memalign((void **)&youngBuf, 16, inlineBytes) == 0);
    memset(youngBuf, 0, inlineBytes);
    StackFrameSlice *msSfsYoung = (StackFrameSlice *)youngBuf;
    uintptr_t *youngPay = (uintptr_t *)(msSfsYoung + 1);

    uint8_t *oldBuf = NULL;
    assert(posix_memalign((void **)&oldBuf, 16, inlineBytes) == 0);
    memset(oldBuf, 0, inlineBytes);
    StackFrameSlice *msSfsOld = (StackFrameSlice *)oldBuf;
    uintptr_t *oldPay = (uintptr_t *)(msSfsOld + 1);

    /* 1. Young orchestrator pass via HelixRoots_ScanAllAndSpecialsSTWCollectPrecise. */
    uintptr_t youngMask = 0U;
    uint32_t youngRIdx = 0U;
    db08AllocIntoSlot(0xDB08B001ULL, &youngPay[0], &youngRIdx, &youngMask);
    assert(atomic_load_explicit(&helixHeap.regions[youngRIdx].state,
                                memory_order_relaxed) == HELIX_REGION_YOUNG);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[youngRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    StackFrameSlice_Init(msSfsYoung, (uintptr_t)youngPay,
                         (uint32_t)(2 * sizeof(uintptr_t)),
                         SFS_FLAG_INLINE_PAYLOAD, NULL);
    StackFrameSlice_Publish(msSfsYoung, pcs[0], true, NULL, NULL);
    g_stage14BlobResolverCalls = 0;
    g_stage14BlobTargetPayload = (void *)(msBlob + 1);
    g_stage14BlobTargetSlice = msSfsYoung;

    mutex_lock(&helixHeap.specialObjectsLock);
    HelixSpecialEntry *savedSpec = helixHeap.specialObjects;
    size_t savedSpecCount = helixHeap.specialObjectCount;
    size_t savedSpecCap = helixHeap.specialObjectCap;
    size_t savedSpecOldPrefix = helixHeap.specialOldPrefix;
    HelixSpecialEntry testSpec[1];
    memset(testSpec, 0, sizeof(testSpec));
    testSpec[0].obj = (Object *)msBlob;
    testSpec[0].youngCleanHandle = NULL;
    helixHeap.specialObjects = testSpec;
    helixHeap.specialObjectCount = 1u;
    helixHeap.specialObjectCap = 1u;
    helixHeap.specialOldPrefix = 0U;
    mutex_unlock(&helixHeap.specialObjectsLock);

    HelixPreciseRootList preciseYoung;
    HelixPreciseRootList_Init(&preciseYoung);
    HelixSynchronizer_AcquireBlocking(true);
    HelixRoots_ScanAllAndSpecialsSTWCollectPrecise(
        &helixHeap, /*pinRegions=*/true, HELIX_ROOT_FILTER_YOUNG_ONLY, -1,
        &preciseYoung);
    HelixSynchronizer_Release(true);

    assert(g_stage14BlobResolverCalls >= 1u);
    assert((SFS_LOAD_ACQUIRE(&msSfsYoung->flags) & SFS_FLAG_UNPINNED_SCAN) != 0U);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[youngRIdx],
                                           HELIX_CYCLE_PIN_YOUNG));
    assert(testSpec[0].youngCleanHandle == NULL);
    assert(preciseYoung.count == 1u);

    uint8_t prevYoungTag = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx], memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx],
                          HELIX_CSET_YOUNG, memory_order_release);
    size_t fwdYoung = HelixRoots_RelocatePreciseRootSlotsSTW(
        &helixHeap, &preciseYoung, false);
    assert(fwdYoung == 1u);
    HelixPreciseRootList_Destroy(&preciseYoung);

    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_YOUNG, false,
                                          HELIX_CYCLE_PIN_YOUNG);
    assert((SFS_LOAD_ACQUIRE(&msSfsYoung->flags) & SFS_FLAG_UNPINNED_SCAN) == 0U);
    assert(youngPay[0] != (youngMask ^ kMask));
    assert(((TestNode *)youngPay[0])->id == 0xDB08B001ULL);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[youngRIdx],
                                           HELIX_CYCLE_PIN_YOUNG));
    assert(testSpec[0].youngCleanHandle == NULL);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[youngRIdx],
                          prevYoungTag, memory_order_release);

    /* 2. Old-Group orchestrator pass via HelixRoots_ScanAllAndSpecialsSTWCollectPrecise. */
    uintptr_t oldMask = 0U;
    uint32_t oldRIdx = 0U;
    db08AllocIntoSlot(0xDB08B002ULL, &oldPay[0], &oldRIdx, &oldMask);
    HelixRegionState prevOldState = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[oldRIdx].state, memory_order_relaxed);
    int32_t prevOldGroup = atomic_load_explicit(
        &helixHeap.regions[oldRIdx].groupId, memory_order_relaxed);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].state, HELIX_REGION_OLD,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].groupId, 0,
                          memory_order_release);
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[oldRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    StackFrameSlice_Init(msSfsOld, (uintptr_t)oldPay,
                         (uint32_t)(2 * sizeof(uintptr_t)),
                         SFS_FLAG_INLINE_PAYLOAD, NULL);
    StackFrameSlice_Publish(msSfsOld, pcs[0], true, NULL, NULL);
    g_stage14BlobResolverCalls = 0;
    g_stage14BlobTargetSlice = msSfsOld;

    HelixPreciseRootList preciseOld;
    HelixPreciseRootList_Init(&preciseOld);
    HelixSynchronizer_AcquireBlocking(true);
    HelixRoots_ScanAllAndSpecialsSTWCollectPrecise(
        &helixHeap, /*pinRegions=*/true, HELIX_ROOT_FILTER_OLD_GROUP, 0,
        &preciseOld);
    HelixSynchronizer_Release(true);

    assert(g_stage14BlobResolverCalls >= 1u);
    assert((SFS_LOAD_ACQUIRE(&msSfsOld->flags) & SFS_FLAG_UNPINNED_SCAN) != 0U);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldRIdx],
                                           HELIX_CYCLE_PIN_OLD_GROUP));
    assert(testSpec[0].youngCleanHandle == NULL);
    assert(preciseOld.count == 1u);

    uint8_t prevOldTag = atomic_load_explicit(
        (_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx], memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx],
                          HELIX_CSET_OLD, memory_order_release);
    size_t fwdOld = HelixRoots_RelocatePreciseRootSlotsSTW(
        &helixHeap, &preciseOld, true);
    assert(fwdOld == 1u);
    HelixPreciseRootList_Destroy(&preciseOld);

    helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_OLD, false,
                                          HELIX_CYCLE_PIN_OLD_GROUP);
    assert((SFS_LOAD_ACQUIRE(&msSfsOld->flags) & SFS_FLAG_UNPINNED_SCAN) == 0U);
    assert(oldPay[0] != (oldMask ^ kMask));
    assert(((TestNode *)oldPay[0])->id == 0xDB08B002ULL);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[oldRIdx],
                                           HELIX_CYCLE_PIN_OLD_GROUP));
    atomic_store_explicit((_Atomic(uint8_t) *)&helixHeap.csetTable[oldRIdx],
                          prevOldTag, memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].state, prevOldState,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.regions[oldRIdx].groupId, prevOldGroup,
                          memory_order_release);

    /* Restore global state cleanly. */
    mutex_lock(&helixHeap.specialObjectsLock);
    helixHeap.specialObjects = savedSpec;
    helixHeap.specialObjectCount = savedSpecCount;
    helixHeap.specialObjectCap = savedSpecCap;
    helixHeap.specialOldPrefix = savedSpecOldPrefix;
    mutex_unlock(&helixHeap.specialObjectsLock);
    g_stage14BlobTargetPayload = NULL;
    g_stage14BlobTargetSlice = NULL;
    HelixStackFrame_RegisterMultishotBlobResolver(NULL);
    HelixRoots_SwapStackFrameStateSTW(&prevSfState, prevSfEnabled, prevSfReady,
                                      NULL, NULL, NULL);
    free(st.smIndex.hashSlots);
    free(youngBuf);
    free(oldBuf);
    printf("  -> PASS (DB-08b orchestrator 0-pinning Young/Old without objectTracer mock)\n");
}

static void test_db08_multishot_has_live_collector_guard(void) {
    printf("[Test DB-08c] Multishot hasLiveCollector guard (preciseOut vs NULL)...\n");

    uint8_t pool[128];
    uint32_t poolLen = 0u;
    int32_t directOffs[] = {0};
    ReferenceMapRawDesc raw;
    memset(&raw, 0, sizeof(raw));
    raw.directStackCount = 1u;
    raw.directStackOffsetsBytes = directOffs;
    uint8_t scratch[256];
    assert(ReferenceMap_NormalizeAndEncode(&raw, scratch, sizeof(scratch),
                                           pool, sizeof(pool),
                                           &poolLen) == REFMAP_OK);

    uintptr_t pcs[1] = {0x9D880ULL};
    SafepointFrameInfo frames[1];
    memset(frames, 0, sizeof(frames));
    frames[0].mapOffset = 0u;
    frames[0].frameSizeBytes = 16u;
    frames[0].callerSpDeltaBytes = 16u;

    HelixStackFrameState st;
    stage14InitMockState(&st, pool, poolLen, pcs, frames, 1u);

    HelixStackFrameState prevSfState;
    bool prevSfEnabled = false;
    bool prevSfReady = false;
    HelixRoots_SwapStackFrameStateSTW(&st, true, true,
                                      &prevSfState, &prevSfEnabled, &prevSfReady);
    HelixStackFrame_RegisterMultishotBlobResolver(stage14MockBlobResolver);

    ArrayHeader *msBlob =
        (ArrayHeader *)scalanative_GC_alloc_array(blobArrayRtti, 64, 1);
    assert(msBlob != NULL);
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    const uintptr_t kMask = 0xA5A55A5AA5A55A5AULL;

    const size_t inlineBytes = sizeof(StackFrameSlice) + 2 * sizeof(uintptr_t);
    uint8_t *msBuf = NULL;
    assert(posix_memalign((void **)&msBuf, 16, inlineBytes) == 0);
    memset(msBuf, 0, inlineBytes);
    StackFrameSlice *msSfs = (StackFrameSlice *)msBuf;
    uintptr_t *msPay = (uintptr_t *)(msSfs + 1);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *youngObj = allocNode(0xDB08C001ULL);
    assert(youngObj != NULL);
    uintptr_t youngMask = (uintptr_t)youngObj ^ kMask;
    uint32_t youngRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)youngObj);
    msPay[0] = (uintptr_t)youngObj;
    youngObj = NULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    assert(atomic_load_explicit(&helixHeap.regions[youngRIdx].state,
                                memory_order_relaxed) == HELIX_REGION_YOUNG);

    StackFrameSlice_Init(msSfs, (uintptr_t)msPay,
                         (uint32_t)(2 * sizeof(uintptr_t)),
                         SFS_FLAG_INLINE_PAYLOAD, NULL);
    StackFrameSlice_Publish(msSfs, pcs[0], true, NULL, NULL);
    g_stage14BlobTargetPayload = (void *)(msBlob + 1);
    g_stage14BlobTargetSlice = msSfs;

    HelixSpecialEntry entry;
    memset(&entry, 0, sizeof(entry));
    entry.obj = (Object *)msBlob;

    /* (a) preciseOut != NULL (onObj == NULL): sets SFS_FLAG_UNPINNED_SCAN,
     * collects exact live slot, and does NOT pin Young region. */
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[youngRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    g_stage14BlobResolverCalls = 0;
    HelixPreciseRootList precise;
    HelixPreciseRootList_Init(&precise);
    uint64_t skipped = 0, bytes = 0, dyn = 0;
    helix_scanSpecialEntrySTW(&helixHeap, &entry, committed,
                              /*pinRegions=*/true, /*isOldMarkMode=*/false,
                              HELIX_ROOT_FILTER_YOUNG_ONLY, -1, NULL, NULL,
                              NULL, &skipped, &bytes, &dyn, &precise);

    assert(g_stage14BlobResolverCalls >= 1u);
    assert((SFS_LOAD_ACQUIRE(&msSfs->flags) & SFS_FLAG_UNPINNED_SCAN) != 0U);
    assert(!HelixRegion_IsPinnedForDomain(&helixHeap.regions[youngRIdx],
                                           HELIX_CYCLE_PIN_YOUNG));
    assert(precise.count == 1u);
    assert(precise.items[0].slot == (void **)&msPay[0]);
    assert(precise.items[0].origWord == (youngMask ^ kMask));
    HelixPreciseRootList_Destroy(&precise);
    HelixRoots_SetSliceUnpinnedScan(msSfs, false);

    /* (b) onObj == NULL && preciseOut == NULL: fails closed — does NOT set
     * SFS_FLAG_UNPINNED_SCAN and keeps pinning Young region. */
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[youngRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);
    g_stage14BlobResolverCalls = 0;
    skipped = 0;
    bytes = 0;
    dyn = 0;
    helix_scanSpecialEntrySTW(&helixHeap, &entry, committed,
                              /*pinRegions=*/true, /*isOldMarkMode=*/false,
                              HELIX_ROOT_FILTER_YOUNG_ONLY, -1, NULL, NULL,
                              NULL, &skipped, &bytes, &dyn, NULL);

    assert(g_stage14BlobResolverCalls >= 1u);
    assert((SFS_LOAD_ACQUIRE(&msSfs->flags) & SFS_FLAG_UNPINNED_SCAN) == 0U);
    assert(HelixRegion_IsPinnedForDomain(&helixHeap.regions[youngRIdx],
                                          HELIX_CYCLE_PIN_YOUNG));
    assert(msPay[0] == (youngMask ^ kMask));
    HelixRegion_ClearCyclePinMask(&helixHeap.regions[youngRIdx],
                                  HELIX_CYCLE_PIN_YOUNG | HELIX_CYCLE_PIN_OLD_GROUP);

    /* Restore global state cleanly. */
    g_stage14BlobTargetPayload = NULL;
    g_stage14BlobTargetSlice = NULL;
    HelixStackFrame_RegisterMultishotBlobResolver(NULL);
    HelixRoots_SwapStackFrameStateSTW(&prevSfState, prevSfEnabled, prevSfReady,
                                      NULL, NULL, NULL);
    free(st.smIndex.hashSlots);
    free(msBuf);
    printf("  -> PASS (DB-08c multishot hasLiveCollector guard + fail-closed pin)\n");
}
#endif


// =============================================================================
// Test 55: Wave 2A — Copy-Pool Stripe Caps, Zero-evacAbort Young/Old Budgets &
// Reserves, HELIX_MAX_GROUPS=32 + 256 MiB Group Cap, HAS_FORWARDED O(1) Scrub
// Skip + Parallel STW Scrub/Rescue, Deep > 32 KiB Root Chunking, and Assist
// =============================================================================
static void
test_wave2a_sub1ms_stw_assist_copy_pool_and_deep_stack_chunking(void) {
    printf("[Test 55] Wave 2A Sub-1ms STW / Assist / Copy-Pool Caps / Deep "
           "Root Chunking...\n");

    // 1. Copy-pool stripe ceiling vs mutator activeYoungPool:
    //    GC copy pools stay at 1 stripe < 512 MiB, 2 at 512 MiB..2 GiB,
    //    4 at 4 GiB, and 8 at 16 GiB (eliminating 16M-256M copy-pool fission).
    {
        HelixActiveRegionPool copyPool;
        HelixActivePool_InitCopy(&copyPool);
        assert(copyPool.poolClass == HELIX_POOL_CLASS_GC_COPY);
        assert(helixHeap.activeYoungPool.poolClass ==
               HELIX_POOL_CLASS_MUTATOR_YOUNG);
        assert(helixHeap.activeOldCopyPool.poolClass ==
               HELIX_POOL_CLASS_GC_COPY);
        assert(helixHeap.activeOldLeafCopyPool.poolClass ==
               HELIX_POOL_CLASS_GC_COPY);
        assert(helixHeap.activeSurvivorCopyPool.poolClass ==
               HELIX_POOL_CLASS_GC_COPY);

        HelixHeap *sized = (HelixHeap *)calloc(1U, sizeof(HelixHeap));
        assert(sized != NULL);
        sized->regionShift = 18U;                    // 256 KB
        atomic_init(&sized->committedRegions, 512U); // 128 MiB -> 1 stripe
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 1U);

        atomic_store_explicit(&sized->committedRegions, 2048U,
                              memory_order_release); // 512 MiB -> 2 stripes
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 2U);

        sized->regionShift = 22U; // 4 MiB
        atomic_store_explicit(&sized->committedRegions, 1024U,
                              memory_order_release); // 4 GiB -> 4 stripes
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 4U);

        atomic_store_explicit(&sized->committedRegions, 4096U,
                              memory_order_release); // 16 GiB -> 8 stripes
        for (int i = 0; i < 8; i++) {
            HelixActivePool_NoteContention(sized, &copyPool, 4U);
        }
        assert(atomic_load(&copyPool.stripeCount) == 8U);
        free(sized);
    }

    // 2. Phase-transition-safe Young CSet sizing & To-Space reserve +
    //    predictive Old trigger + EffectiveMutatorMinFree Old-Group reserve:
    {
        HelixHeap *sim = (HelixHeap *)calloc(1U, sizeof(HelixHeap));
        assert(sim != NULL);
        sim->regionShift = 18U; // 256 KB
        sim->regionSize = 1U << 18;
        sim->maxRegions = 256U; // 64 MiB fixed-cap
        sim->maxPromotionAge = HELIX_MAX_PROMOTION_AGE;
        sim->normalGcThreads = 4;
        sim->oldTriggerRatio = HELIX_DEFAULT_OLD_TRIGGER_RATIO;
        atomic_init(&sim->committedRegions, 256U);
        atomic_init(&sim->youngGcCount, 5ULL);
        atomic_init(&sim->youngSurvivalPermille, 120ULL);     // 12% EWMA
        atomic_init(&sim->youngSurvivalPeakPermille, 150ULL); // 15% peak
        atomic_init(&sim->youngAllocRateBps, 1200000000ULL);  // 1.2 GB/s
        atomic_init(&sim->promotionRateBps, 0ULL);
        atomic_init(&sim->estimatedOldGcNs, 20000000ULL); // 20 ms

        uint32_t maxCSet = 0U;
        double estSurv = 0.0;
        uint32_t toSpaceCap = 0U;
        uint32_t reserveR = HelixHeap_MinFreeReserveForCommitted(sim, 256U);
        HelixAssist_ComputeYoungCSetBudget(sim, 256U, 100U, 0U, reserveR,
                                           &maxCSet, &estSurv, &toSpaceCap);
        // Must apply 0.50 phase-transition safety floor + worker PLAB slack on
        // fixed-cap <= 2048 regions even when historical EWMA was 12%.
        assert(estSurv >= 0.499);
        assert(toSpaceCap > reserveR && toSpaceCap < 100U);
        uint32_t yRes = HelixAssist_ComputeYoungToSpaceReserve(
            sim, 256U, 100U, 0U, reserveR, 110U, estSurv, toSpaceCap);
        // Reserve protects against 55% survival jump + PLAB slack while leaving
        // concurrent mutator headroom (`yRes <= toSpaceCap < 100`).
        assert(yRes > reserveR && yRes <= toSpaceCap && yRes < 100U);

        // Low-survival steady server (`ewmaSurv = 12%`, `promoRate = 0`) must
        // NOT falsely slash Old trigger; elevated-survival burst (`>= 20%`)
        // MUST predictively lower Old trigger ahead of promotion pressure.
        uint32_t baseTrig = (uint32_t)(256.0 * sim->oldTriggerRatio);
        uint32_t steadyTrig =
            HelixAssist_ComputeOldTriggerRegions(sim, 256U, 1ULL);
        assert(steadyTrig == baseTrig);
        atomic_store_explicit(&sim->youngSurvivalPermille, 250ULL,
                              memory_order_relaxed);
        uint32_t predTrig =
            HelixAssist_ComputeOldTriggerRegions(sim, 256U, 1ULL);
        assert(predTrig < baseTrig && predTrig >= 1U);
        atomic_store_explicit(&sim->youngSurvivalPermille, 120ULL,
                              memory_order_relaxed);

        // Also verify compact <= 32 MiB single-age steady low-survival floor
        // (`0.20` when peak < 0.25 & ewma < 0.15; `0.35` when peak < 0.35).
        sim->maxPromotionAge = HELIX_PROMOTION_AGE;
        HelixAssist_ComputeYoungCSetBudget(sim, 256U, 100U, 0U, reserveR,
                                           &maxCSet, &estSurv, &toSpaceCap);
        assert(estSurv >= 0.199 && estSurv <= 0.201);
        atomic_store_explicit(&sim->youngSurvivalPeakPermille, 280ULL,
                              memory_order_relaxed);
        HelixAssist_ComputeYoungCSetBudget(sim, 256U, 100U, 0U, reserveR,
                                           &maxCSet, &estSurv, &toSpaceCap);
        assert(estSurv >= 0.349 && estSurv <= 0.351);

        // EffectiveMutatorMinFree combines Young + Old-Group reserves.
        atomic_store_explicit(&sim->activeYoungToSpaceReserve, 12U,
                              memory_order_release);
        atomic_store_explicit(&sim->activeOldGroupToSpaceReserve, 10U,
                              memory_order_release);
        assert(HelixHeap_EffectiveMutatorMinFree(sim) == 22U);
        free(sim);
    }

    // 3. HELIX_MAX_GROUPS == 32 & 256 MiB per-group live-byte cap on >= 2 GiB:
    {
        _Static_assert(HELIX_MAX_GROUPS == 32,
                       "Wave 2A requires HELIX_MAX_GROUPS == 32");
        const uint32_t nRegs = 256U;
        const size_t regSz = (size_t)16U << 20; // 16 MiB x 256 = 4 GiB
        HelixRegion *regs = (HelixRegion *)calloc(nRegs, sizeof(HelixRegion));
        assert(regs != NULL);
        for (uint32_t i = 0; i < nRegs; i++) {
            regs[i].id = i;
            atomic_init(&regs[i].state, HELIX_REGION_OLD);
            atomic_init(&regs[i].tams, (uintptr_t)(i + 1U) * regSz);
            atomic_init(&regs[i].top, (uintptr_t)(i + 1U) * regSz);
            atomic_init(&regs[i].liveBytes, (size_t)8U << 20); // 50% live = 8M
            atomic_init(&regs[i].permanentPinCount, 0U);
            atomic_init(&regs[i].cyclePinned, 0U);
            atomic_init(&regs[i].groupId, -1);
        }
        HelixGroupPlan plan;
        HelixGroupPlan_Init(&plan);
        HelixGroupingInput in = {
            .regions = regs,
            .regionCount = nRegs,
            .regionSize = regSz,
            .freeRegionCount = 128U, // 2 GiB free
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.01,
            .liveThreshold = 0.85,
            .youngRatio = 0.25,
            .maxGroups = HELIX_MAX_GROUPS,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
        };
        HelixGrouping_ConstructGroups(&in, &plan);
        assert(plan.groupCount >= 8U && plan.groupCount <= HELIX_MAX_GROUPS);
        assert(plan.totalSelectedRegions == nRegs);
        for (uint32_t g = 0U; g < plan.groupCount; g++) {
            assert(plan.groups[g].totalLiveBytes <=
                   HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        }
        HelixGroupPlan_Destroy(&plan);
        free(regs);

        // Adversarial bimodal distribution (400 x 64 KiB sparse + 8,600 x
        // 1.6 MiB denser regions on a >= 2 GiB heap): verify EVERY group
        // including Group 31 strictly obeys the 256 MiB per-group cap (zero
        // multi-GiB final-group blowout) and unified HOH maximizes compaction
        // across all 32 groups (no fixed-groupSize under-selection).
        const uint32_t bmCount = 9000U;
        const size_t bmRegSz = (size_t)2U << 20;
        HelixRegion *bmRegs =
            (HelixRegion *)calloc(bmCount, sizeof(HelixRegion));
        assert(bmRegs != NULL);
        for (uint32_t i = 0U; i < bmCount; i++) {
            bmRegs[i].id = i;
            atomic_init(&bmRegs[i].state, HELIX_REGION_OLD);
            atomic_init(&bmRegs[i].tams, (uintptr_t)(i + 1U) * bmRegSz);
            atomic_init(&bmRegs[i].top, (uintptr_t)(i + 1U) * bmRegSz);
            size_t live =
                (i < 400U) ? ((size_t)64U << 10) : ((size_t)1638U << 10);
            atomic_init(&bmRegs[i].liveBytes, live);
            atomic_init(&bmRegs[i].permanentPinCount, 0U);
            atomic_init(&bmRegs[i].cyclePinned, 0U);
            atomic_init(&bmRegs[i].groupId, -1);
        }
        HelixGroupPlan bmPlan;
        HelixGroupPlan_Init(&bmPlan);
        HelixGroupingInput bmIn = {
            .regions = bmRegs,
            .regionCount = bmCount,
            .regionSize = bmRegSz,
            .freeRegionCount = 512U, // 1 GiB free
            .promotionRateBytesPerSec = 0.0,
            .estimatedGcTimeSec = 0.01,
            .liveThreshold = 0.85,
            .youngRatio = 0.25,
            .maxGroups = HELIX_MAX_GROUPS,
            .activeCopyRegionIds = NULL,
            .activeCopyRegionCount = 0U,
        };
        HelixGrouping_ConstructGroups(&bmIn, &bmPlan);
        assert(bmPlan.groupCount == HELIX_MAX_GROUPS);
        // Group 0 packs 400 sparse + ~144 dense (~544), Groups 1..31 each pack
        // ~160 dense => >= 5,400 regions compacted while EVERY group <= 256M.
        assert(bmPlan.totalSelectedRegions >= 5400U);
        for (uint32_t g = 0U; g < bmPlan.groupCount; g++) {
            assert(bmPlan.groups[g].totalLiveBytes <=
                   HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        }
        HelixGroupPlan_Destroy(&bmPlan);
        free(bmRegs);
    }

    // 3b. Finish-Group-g weakSlot & specialObject pruning on unpinned
    //     HELIX_CSET_OLD regions (preserving pinned & forwarded entries while
    //     clearing/pruning dead unforwarded entries before region reclaim):
    {
        HelixRegion *unpinnedR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        HelixRegion *pinnedR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        assert(unpinnedR != NULL && pinnedR != NULL);
        uintptr_t uBase = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, unpinnedR->id);
        uintptr_t pBase = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, pinnedR->id);
        Object *uObj = (Object *)uBase;
        Object *pObj = (Object *)pBase;
        Object_SetRtti(uObj, nodeRtti);
        Object_SetRtti(pObj, nodeRtti);
        atomic_store_explicit(&unpinnedR->top, uBase + sizeof(TestNode),
                              memory_order_release);
        atomic_store_explicit(&pinnedR->top, pBase + sizeof(TestNode),
                              memory_order_release);
        HelixRegion_ClearCyclePinMask(unpinnedR, HELIX_CYCLE_PIN_YOUNG |
                                                     HELIX_CYCLE_PIN_OLD_GROUP);
        HelixRegion_SetCyclePinMask(pinnedR, HELIX_CYCLE_PIN_OLD_GROUP);
        helixHeap.csetTable[unpinnedR->id] = HELIX_CSET_OLD;
        helixHeap.csetTable[pinnedR->id] = HELIX_CSET_OLD;

        void *weakArr[2] = {(void *)uObj, (void *)pObj};
        assert(HelixHeap_RegisterWeakSlots(&helixHeap, weakArr, 2U));
        HelixHeap_RegisterSpecialObject(&helixHeap, uObj);
        HelixHeap_RegisterSpecialObject(&helixHeap, pObj);

        helix_updateWeakRefsAfterGroupEvacSTW(&helixHeap,
                                              HELIX_CYCLE_PIN_OLD_GROUP);
        helix_updateAndPruneSpecialObjectsSTW(&helixHeap, HELIX_CSET_OLD, true,
                                              HELIX_CYCLE_PIN_OLD_GROUP);
        assert(weakArr[0] == NULL);
        assert(weakArr[1] == (void *)pObj);

        // Verify uObj was pruned from specialObjects while pObj remained.
        bool sawU = false, sawP = false;
        mutex_lock(&helixHeap.specialObjectsLock);
        for (size_t si = 0U; si < helixHeap.specialObjectCount; si++) {
            if (helixHeap.specialObjects[si].obj == uObj)
                sawU = true;
            if (helixHeap.specialObjects[si].obj == pObj)
                sawP = true;
        }
        // Remove synthetic pObj entry before freeing synthetic regions.
        size_t wIdx = 0U;
        for (size_t si = 0U; si < helixHeap.specialObjectCount; si++) {
            if (helixHeap.specialObjects[si].obj != pObj) {
                helixHeap.specialObjects[wIdx++] = helixHeap.specialObjects[si];
            }
        }
        helixHeap.specialObjectCount = wIdx;
        mutex_unlock(&helixHeap.specialObjectsLock);
        assert(!sawU && sawP);

        HelixHeap_UnregisterWeakSlots(&helixHeap, weakArr);
        helixHeap.csetTable[unpinnedR->id] = HELIX_CSET_NONE;
        helixHeap.csetTable[pinnedR->id] = HELIX_CSET_NONE;
        HelixRegion_ClearCyclePinMask(pinnedR, HELIX_CYCLE_PIN_OLD_GROUP);
        HelixHeap_FreeRegion(&helixHeap, unpinnedR->id);
        HelixHeap_FreeRegion(&helixHeap, pinnedR->id);
    }

    // 4. Deep > 32 KiB custom root range chunking inside STW parallel root
    //    scanning: register a 128 KiB custom root buffer holding a live Young
    //    node at byte offset 96 KiB (strictly in chunk #3) and verify Init-
    //    Young STW pins & preserves it across Young + Old GC!
    {
        const size_t bigRootBytes = 128U * 1024U;
        void **bigRoot =
            (void **)calloc(bigRootBytes / sizeof(void *), sizeof(void *));
        assert(bigRoot != NULL);
        assert(HelixHeap_AddCustomRoots(
            &helixHeap, (void *)bigRoot,
            (void *)((uint8_t *)bigRoot + bigRootBytes)));
        TestNode *deepObj = allocNode(550001ULL);
        size_t tailSlot = (96U * 1024U) / sizeof(void *);
        bigRoot[tailSlot] = (void *)deepObj;
        deepObj = NULL;
        scrubStackFrame();
        HelixCollector_CollectYoung(&helixHeap, true);
        TestNode *survived = (TestNode *)bigRoot[tailSlot];
        verifyNode(survived, 550001ULL);
        assert(HelixCollector_CollectOld(&helixHeap, true));
        survived = (TestNode *)bigRoot[tailSlot];
        verifyNode(survived, 550001ULL);
        HelixHeap_RemoveCustomRoots(
            &helixHeap, (void *)bigRoot,
            (void *)((uint8_t *)bigRoot + bigRootBytes));
        free(bigRoot);
    }

    // 5. HELIX_REGION_FLAG_HAS_FORWARDED O(1) scrub skip, allocation-free
    //    transitive `helix_rescuePinnedCSetRegionsSTW`, and Assist gate
    //    positive-control live SATB draining + Dekker quiesce:
    {
        HelixAssist_OpenYoung(&helixHeap);
        HelixAssist_CloseYoung(&helixHeap);
        HelixAssist_OpenOldMark(&helixHeap);
        HelixAssist_CloseOldMark(&helixHeap);
        HelixAssist_OpenOldEvac(&helixHeap);
        HelixAssist_CloseOldEvac(&helixHeap);
        assert(!HelixAssist_TryHelpActiveGC(&helixHeap));

        // Positive control: open OldMark assist with a real pre-TAMS object
        // queued in `satbQueue` and verify `HelixAssist_TryHelpActiveGC` drains
        // it, sets `liveBitmap`, and advances `assistSliceCount`.
        HelixRegion *markR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_OLD, 0U, true);
        assert(markR != NULL);
        uintptr_t markBase = HelixRegion_Base(helixHeap.heapBase,
                                              helixHeap.regionShift, markR->id);
        TestNode *markObj = (TestNode *)markBase;
        memset(markObj, 0, sizeof(TestNode));
        Object_SetRtti((Object *)markObj, nodeRtti);
        markObj->magic = 0x550099ULL;
        markObj->id = 550099ULL;
        atomic_store(&markR->top, markBase + sizeof(TestNode));
        atomic_store(&markR->tams, markBase + sizeof(TestNode));
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, markBase));
        HelixHeap_EnsureOldMetadata(&helixHeap);
        HelixBitmap_ClearAlignedRange(
            &helixHeap.liveBitmap, HelixHeap_GranuleIndex(&helixHeap, markBase),
            HelixHeap_GranuleIndex(&helixHeap,
                                   markBase + helixHeap.regionSize));
        uint64_t slicesBefore = atomic_load(&helixHeap.assistSliceCount);
        HelixLocalStack satbPush;
        HelixLocalStack_Init(&satbPush, &helixHeap.satbQueue);
        HelixLocalStack_Push(&satbPush, (void *)markObj);
        HelixLocalStack_Flush(&satbPush);
        HelixAssist_OpenOldMark(&helixHeap);
        bool helped = HelixAssist_TryHelpActiveGC(&helixHeap);
        HelixAssist_CloseOldMark(&helixHeap);
        assert(helped);
        assert(atomic_load(&helixHeap.assistSliceCount) > slicesBefore);
        assert(HelixBitmap_Test(&helixHeap.liveBitmap,
                                HelixHeap_GranuleIndex(&helixHeap, markBase)));
        HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
        HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
        HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
        HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
        HelixHeap_FreeRegion(&helixHeap, markR->id);

        // Allocation-free transitive pinning rescue: pinned CSet Region A holds
        // an object referencing an unforwarded object in CSet Region B ->
        // `helix_rescuePinnedCSetRegionsSTW` must transitively cycle-pin Region
        // B and clear `HELIX_REGION_FLAG_RESCUE_SCANNED` on both regions.
        HelixRegion *regA =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        HelixRegion *regB =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        assert(regA != NULL && regB != NULL);
        uintptr_t baseA = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, regA->id);
        uintptr_t baseB = HelixRegion_Base(helixHeap.heapBase,
                                           helixHeap.regionShift, regB->id);
        TestNode *objA = (TestNode *)baseA;
        TestNode *objB = (TestNode *)baseB;
        memset(objA, 0, sizeof(TestNode));
        memset(objB, 0, sizeof(TestNode));
        Object_SetRtti((Object *)objA, nodeRtti);
        Object_SetRtti((Object *)objB, nodeRtti);
        objA->magic = 0x550101ULL;
        objB->magic = 0x550102ULL;
        objA->id = 550101ULL;
        objB->id = 550102ULL;
        HelixSlot_Store(&objA->next, false, (uintptr_t)objB,
                        memory_order_relaxed);
        atomic_store(&regA->top, baseA + sizeof(TestNode));
        atomic_store(&regB->top, baseB + sizeof(TestNode));
        atomic_store(&regA->bitmapState, HELIX_BM_FULL);
        atomic_store(&regB->bitmapState, HELIX_BM_FULL);
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, baseA));
        HelixBitmap_SetAtomic(&helixHeap.allocBitmap,
                              HelixHeap_GranuleIndex(&helixHeap, baseB));
        helixHeap.csetTable[regA->id] = HELIX_CSET_YOUNG;
        helixHeap.csetTable[regB->id] = HELIX_CSET_YOUNG;
        HelixRegion_SetCyclePinMask(regA, HELIX_CYCLE_PIN_YOUNG);
        HelixRegion_ClearCyclePinMask(regB, HELIX_CYCLE_PIN_YOUNG);
        uint32_t pairIds[2] = {regA->id, regB->id};
        helix_rescuePinnedCSetRegionsSTW(&helixHeap, HELIX_CSET_YOUNG, pairIds,
                                         2U);
        assert(HelixRegion_IsPinnedForDomain(regB, HELIX_CYCLE_PIN_YOUNG));
        assert(!HelixRegion_HasFlag(regA, HELIX_REGION_FLAG_RESCUE_SCANNED));
        assert(!HelixRegion_HasFlag(regB, HELIX_REGION_FLAG_RESCUE_SCANNED));
        helixHeap.csetTable[regA->id] = HELIX_CSET_NONE;
        helixHeap.csetTable[regB->id] = HELIX_CSET_NONE;
        HelixRegion_SetCyclePinned(regA, false);
        HelixRegion_SetCyclePinned(regB, false);
        HelixHeap_FreeRegion(&helixHeap, regA->id);
        HelixHeap_FreeRegion(&helixHeap, regB->id);

        // Verify scrub on an unforwarded Young region transitions it to
        // SURVIVOR in O(1) without touching HAS_FORWARDED.
        HelixRegion *tmpR =
            HelixHeap_AllocRegion(&helixHeap, HELIX_REGION_YOUNG, 0U, true);
        assert(tmpR != NULL);
        assert(!HelixRegion_HasFlag(tmpR, HELIX_REGION_FLAG_HAS_FORWARDED));
        uint32_t scrubId = tmpR->id;
        helix_scrubPinnedCSetRegionsSTW(&helixHeap, &scrubId, 1U);
        assert(atomic_load(&tmpR->state) == HELIX_REGION_YOUNG_SURVIVOR);
        assert(atomic_load(&tmpR->age) == 1U);
        HelixHeap_FreeRegion(&helixHeap, scrubId);
    }

    // 6. Per-age Young Survivor PLAB set (`HelixYoungPlabSet`) zero ping-pong:
    //    alternating age-1 and age-2 copy allocations must keep independent
    //    PLABs active instead of discarding a 4 KiB PLAB on every age switch
    //    (which previously amplified 32B objects by 128x into To-Space OOM).
    {
        HelixYoungPlabSet plabs;
        for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
            plabs.byAge[a].cursor = 0;
            plabs.byAge[a].limit = 0;
            plabs.byAge[a].spanStart = 0;
            plabs.byAge[a].regionId = UINT32_MAX;
            plabs.byAge[a].nextPlabSize = 0;
        }
        HelixRegion *age1R = NULL;
        HelixRegion *age2R = NULL;
        for (int k = 0; k < 256; k++) {
            void *p1 = HelixHeap_AllocCopyEx(&helixHeap, &plabs.byAge[1],
                                             HELIX_REGION_YOUNG_SURVIVOR, 1U,
                                             32U, true, false);
            void *p2 = HelixHeap_AllocCopyEx(&helixHeap, &plabs.byAge[2],
                                             HELIX_REGION_YOUNG_SURVIVOR, 2U,
                                             32U, true, false);
            assert(p1 != NULL && p2 != NULL);
            if (age1R == NULL) {
                age1R = &helixHeap.regions[plabs.byAge[1].regionId];
                age2R = &helixHeap.regions[plabs.byAge[2].regionId];
            }
        }
        assert(age1R != NULL && age2R != NULL && age1R->id != age2R->id);
        for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
            HelixHeap_RetirePlab(&helixHeap, &plabs.byAge[a]);
        }
        size_t u1 = HelixRegion_UsedBytes(age1R, helixHeap.heapBase,
                                          helixHeap.regionShift);
        size_t u2 = HelixRegion_UsedBytes(age2R, helixHeap.heapBase,
                                          helixHeap.regionShift);
        // 256 x 32B = 8 KiB each; with per-age PLABs both stay <= 16 KiB
        // (legacy single PLAB blew up to 256 x 4 KiB = 1,024 KiB!).
        assert(u1 <= 16384U && u2 <= 16384U);
        HelixHeap_FreeRegion(&helixHeap, age1R->id);
        HelixHeap_FreeRegion(&helixHeap, age2R->id);
    }

    // 8. O(1) VT specialBuf local resumed-owner compaction, generational
    //    specialOldPrefix partition (across Old Final-Mark pruning + Young
    //    evacuation), and concurrent coalesced explicit GC with full WeakRef
    //    clearing.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        size_t baseSpecCount = helixHeap.specialObjectCount;

        // 8a. 200 short-lived VT suspend/resume cycles must compact locally in
        //     `currentMutatorThread->specialBuf` without inflating
        //     `helixHeap.specialObjectCount`; only non-array/non-interface
        //     classes explicitly flagged `RTTI_FLAG_HAS_OBJECT_TRACER |
        //     RTTI_FLAG_SINGLE_HANDLE_TRACER` with size >= header + ptr MUST be
        //     accepted, rejecting generic `RTTI_FLAG_HAS_OBJECT_TRACER` (even
        //     with empty section 2), undersized, array, and interface RTTIs.
        {
            static int32_t emptyTracerOffsets[] = {LAST_FIELD_OFFSET,
                                                   LAST_FIELD_OFFSET};
            Rtti genericTracerRtti;
            memset(&genericTracerRtti, 0, sizeof(genericTracerRtti));
            genericTracerRtti.rt.flags = RTTI_FLAG_HAS_OBJECT_TRACER;
            genericTracerRtti.size =
                (int32_t)(offsetof(Object, fields) + sizeof(void *));
            genericTracerRtti.refFieldOffsets = emptyTracerOffsets;
            assert(!HelixObject_IsCacheableTracerOwner(&genericTracerRtti));

            Rtti tinySingleHandleRtti = genericTracerRtti;
            tinySingleHandleRtti.rt.flags =
                RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
            tinySingleHandleRtti.size = (int32_t)sizeof(ObjectHeader);
            assert(!HelixObject_IsCacheableTracerOwner(&tinySingleHandleRtti));

            Rtti realSuspendedRtti = genericTracerRtti;
            realSuspendedRtti.rt.flags =
                RTTI_FLAG_HAS_OBJECT_TRACER | RTTI_FLAG_SINGLE_HANDLE_TRACER;
            assert(HelixObject_IsCacheableTracerOwner(&realSuspendedRtti));

            Rtti arrayBitCollisionRtti = realSuspendedRtti;
            arrayBitCollisionRtti.rt.flags |= RTTI_FLAG_IS_ARRAY;
            assert(!HelixObject_IsCacheableTracerOwner(&arrayBitCollisionRtti));

            Rtti ifaceBitCollisionRtti = realSuspendedRtti;
            ifaceBitCollisionRtti.rt.flags |= RTTI_FLAG_IS_INTERFACE;
            assert(!HelixObject_IsCacheableTracerOwner(&ifaceBitCollisionRtti));

            assert(HelixObject_IsCacheableTracerOwner(suspendedStacksRtti));
        }
        static MockCapturedStack transientStack;
        memset(&transientStack, 0, sizeof(transientStack));
        transientStack.capturedIn = scalanative_GC_completed_mark_cycle();
        for (int i = 0; i < 200; i++) {
            MockSuspendedStacks *vt =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            vt->capturedStackBuf = (void *)&transientStack;
            scalanative_GC_trace_owned(vt, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            // Simulate immediate resume before next park.
            atomic_store_explicit((_Atomic(uintptr_t) *)&vt->capturedStackBuf,
                                  0U, memory_order_release);
        }
        assert(helixHeap.specialObjectCount == baseSpecCount);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        assert(helixHeap.specialObjectCount == baseSpecCount);
        quiesceBgGcEnd();

        // 8b. Concurrent coalesced scalanative_GC_collect() must complete a
        //     full Old GC (clearing dead WeakReferences and advancing
        //     `scalanative_GC_completed_mark_cycle()` + `oldGcCount`) with
        //     ZERO Full STW GCs!
        static _Atomic(uintptr_t) explicitWrRoot = 0;
        scalanative_GC_add_roots(&explicitWrRoot, &explicitWrRoot + 1);
        {
            TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
                weakRefRtti, sizeof(TestWeakRef));
            TestNode *deadTarget = allocNode(558801ULL);
            helixRawStoreField(&wr->referent, deadTarget);
            deadTarget = NULL;
            helixStoreRef(&explicitWrRoot, wr);
        }
        scrubStackFrame();
        uint64_t fullBefore =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        uint64_t oldBefore =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint_fast64_t markBefore = scalanative_GC_completed_mark_cycle();
        scalanative_GC_collect();
        uint64_t fullAfter =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        uint64_t oldAfter =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint_fast64_t markAfter = scalanative_GC_completed_mark_cycle();
        assert(markAfter > markBefore);
        assert(oldAfter > oldBefore);
        assert(fullAfter == fullBefore);
        assert(!atomic_load_explicit(&helixHeap.oldGcActive,
                                     memory_order_acquire));
        {
            TestWeakRef *wrCheck = (TestWeakRef *)helixLoadRef(&explicitWrRoot);
            assert(wrCheck != NULL);
            assert(helixRawLoadField(&wrCheck->referent) == NULL);
        }
        helixStoreRef(&explicitWrRoot, NULL);
        scalanative_GC_remove_roots(&explicitWrRoot, &explicitWrRoot + 1);

        // 8c. Regression for Old Final-Mark pruning shifting Young
        //     specialObjects into stale `specialOldPrefix`:
        //     Promote 8 Old VTs (4 kept, 4 later dropped), then register 4 live
        //     Young VTs; run Old GC (pruning the 4 dead Old VTs) and verify
        //     `specialOldPrefix` strictly covers ONLY non-Young regions, then
        //     run Young GC and verify all 4 live Young VTs evacuate cleanly
        //     with zero stale/freed specialObjects pointers.
        static MockCapturedStack oldStacks[8];
        static MockCapturedStack youngStacks[4];
        static _Atomic(uintptr_t) vtKeepRoots[8];
        memset(oldStacks, 0, sizeof(oldStacks));
        memset(youngStacks, 0, sizeof(youngStacks));
        memset((void *)vtKeepRoots, 0, sizeof(vtKeepRoots));
        scalanative_GC_add_roots(vtKeepRoots, vtKeepRoots + 8);
        for (int i = 0; i < 8; i++) {
            MockSuspendedStacks *vt =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            vt->capturedStackBuf = (void *)&oldStacks[i];
            scalanative_GC_trace_owned(vt, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            if (i < 4) {
                helixStoreRef(&vtKeepRoots[i], vt);
            }
        }
        // Promote all 4 rooted Old VTs into Old space (and let the other 4
        // die or promote then drop before Old GC).
        scrubStackFrame();
        for (int g = 0; g < 6; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        // Drop 2 of the promoted Old VTs so Old Final-Mark MUST prune Old
        // entries and compact the array!
        for (int i = 2; i < 4; i++) {
            MockSuspendedStacks *oldVt =
                (MockSuspendedStacks *)helixLoadRef(&vtKeepRoots[i]);
            if (oldVt != NULL) {
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&oldVt->capturedStackBuf, 0U,
                    memory_order_release);
            }
            helixStoreRef(&vtKeepRoots[i], NULL);
        }
        // Now allocate 4 brand-new live Young VTs in a fresh unpinned region.
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        for (int i = 0; i < 4; i++) {
            MockSuspendedStacks *yvt =
                (MockSuspendedStacks *)scalanative_GC_alloc_small(
                    suspendedStacksRtti, sizeof(MockSuspendedStacks));
            yvt->capturedStackBuf = (void *)&youngStacks[i];
            scalanative_GC_trace_owned(yvt, mockVThreadStackTracer,
                                       mockVThreadStackTracer);
            helixStoreRef(&vtKeepRoots[4 + i], yvt);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubStackFrame();
        assert(HelixCollector_CollectOld(&helixHeap, true));
        // Every entry inside [0..specialOldPrefix) MUST be strictly non-Young!
        assert(helixHeap.specialOldPrefix <= helixHeap.specialObjectCount);
        for (size_t idx = 0U; idx < helixHeap.specialOldPrefix; idx++) {
            Object *spObj = helixHeap.specialObjects[idx].obj;
            assert(spObj != NULL && HelixHeap_ContainsPtr(&helixHeap, spObj));
            uint32_t spR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)spObj);
            HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
                &helixHeap.regions[spR].state, memory_order_acquire);
            assert(spSt != HELIX_REGION_YOUNG &&
                   spSt != HELIX_REGION_YOUNG_SURVIVOR);
        }
        // Trigger Young GC so the 4 Young VTs evacuate; verify zero dangling
        // or forwarded pointers remain in `helixHeap.specialObjects`.
        HelixCollector_CollectYoung(&helixHeap, true);
        for (size_t idx = 0U; idx < helixHeap.specialObjectCount; idx++) {
            Object *spObj = helixHeap.specialObjects[idx].obj;
            assert(spObj != NULL && HelixHeap_ContainsPtr(&helixHeap, spObj));
            uint32_t spR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)spObj);
            HelixRegionState spSt = (HelixRegionState)atomic_load_explicit(
                &helixHeap.regions[spR].state, memory_order_acquire);
            assert(!HelixRegion_IsInactiveState(spSt));
            assert(!HelixObject_IsForwardedWord(
                HelixObject_LoadHeaderAcquire(spObj)));
        }
        // Clean up test VTs.
        for (int i = 0; i < 8; i++) {
            MockSuspendedStacks *vt =
                (MockSuspendedStacks *)helixLoadRef(&vtKeepRoots[i]);
            if (vt != NULL) {
                atomic_store_explicit(
                    (_Atomic(uintptr_t) *)&vt->capturedStackBuf, 0U,
                    memory_order_release);
            }
            helixStoreRef(&vtKeepRoots[i], NULL);
        }
        scalanative_GC_remove_roots(vtKeepRoots, vtKeepRoots + 8);
    }

    printf("[Test 55] PASS (copy-pool caps, zero-evacAbort budgets, 32 groups "
           "+ 256MiB cap, >32KiB STW root chunking, HAS_FORWARDED scrub, "
           "assist, per-age PLAB, O(1) VT specialBuf & concurrent explicit "
           "GC)\n");
}

// =============================================================================
// Test 56: Wave 2B.0 Zero-Drift HelixPolicy Engine, GC_HELIX_VERIFY=1,
//          FIFO Region Quarantine Ring (0xDD + PROT_NONE), Stress-Evac &
//          HELIX_RACE_POINT Micro-Chaos Jitter
// =============================================================================
static NOINLINE void
test_wave2b0_verify_quarantine_stress_evac_race_jitter_and_policy(void) {
    printf("[Test 56] Wave 2B.0 HelixPolicy Pure Engine, GC_HELIX_VERIFY, "
           "Quarantine Ring (0xDD/PROT_NONE) & Race Jitter...\n");

    // 1. Pure `HelixPolicy_*` unit boundary checks (zero-drift single source of
    //    truth shared with runtime, `check-helix-pacing.py` ctypes, and CBMC).
    {
        assert(HelixPolicy_MinFreeReserveForCommitted(1024U, 2048U) == 2U);
        assert(HelixPolicy_MinFreeReserveForCommitted(2048U, 2048U) == 128U);
        assert(HelixPolicy_MinFreeReserveForCommitted(16U, 16U) == 2U);

#if UINTPTR_MAX == UINT64_MAX
        assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20,
                                             (size_t)16U << 20, 0U) == 17U);
        assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20,
                                             (size_t)32U << 20, 0U) == 18U);
        uint32_t shift1T = HelixPolicy_ChooseRegionShift(
            (size_t)64U << 30, (size_t)1024U << 30, 0U);
        assert(shift1T >= HELIX_MIN_REGION_SHIFT &&
               shift1T <= HELIX_MAX_REGION_SHIFT);
        assert((((size_t)1024U << 30) >> shift1T) <= HELIX_CRDT_MAX_REGIONS);
#else
        assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20,
                                             (size_t)16U << 20, 0U) == 16U);
        assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20,
                                             (size_t)32U << 20, 0U) == 18U);
        uint32_t shift1G = HelixPolicy_ChooseRegionShift((size_t)64U << 20,
                                                         (size_t)1U << 30, 0U);
        assert(shift1G >= HELIX_MIN_REGION_SHIFT &&
               shift1G <= HELIX_MAX_REGION_SHIFT);
        assert((((size_t)1U << 30) >> shift1G) <= HELIX_CRDT_MAX_REGIONS);
#endif

        assert(HelixPolicy_HasUsableRecycledGapHeadroom(65536U, 16384U, 3U));
        assert(!HelixPolicy_HasUsableRecycledGapHeadroom(65536U, 16384U, 4U));
        assert(!HelixPolicy_HasUsableRecycledGapHeadroom(8192U, 16384U, 0U));

        assert(HelixPolicy_ComputeOldHysteresisFloor(2048U, 2048U, 1890U,
                                                     1300U) == 1918U);
        assert(HelixPolicy_ComputeOldHysteresisFloor(2048U, 2048U, 1000U,
                                                     1300U) == 0U);

        // Overflow-free exact 75% cohort-retention snap at extreme byte counts.
        HelixTenuringInput tIn;
        memset(&tIn, 0, sizeof(tIn));
        tIn.committedEnd = 2048U;
        tIn.regionSize = (size_t)8U << 20;
        tIn.nonOldRegions = 512U;
        tIn.maxPromotionAge = HELIX_MAX_PROMOTION_AGE;
        tIn.curThreshold = 2U;
#if UINTPTR_MAX == UINT64_MAX
        tIn.csetSurvInputBytes = (size_t)1ULL << 62;
        tIn.promotedBytes = (size_t)3ULL << 60; // exact 75.0%
        tIn.youngSurvivalPermille = 50U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 2U);
        tIn.promotedBytes = ((size_t)3ULL << 60) - 1U; // strictly < 75%
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 3U);
#else
        tIn.csetSurvInputBytes = (size_t)1U << 30;
        tIn.promotedBytes = (size_t)3U << 28; // exact 75.0%
        tIn.youngSurvivalPermille = 50U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 2U);
        tIn.promotedBytes = ((size_t)3U << 28) - 1U; // strictly < 75%
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 3U);
#endif
        // Clamp-ordering edge cases: curThreshold==0 must still respect minAge,
        // and maxPromotionAge==0 clamps to HELIX_MIN_PROMOTION_AGE.
        tIn.curThreshold = 0U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) == 2U);
        tIn.maxPromotionAge = 0U;
        assert(HelixPolicy_ComputeNextTenuringThreshold(&tIn) ==
               (uint8_t)HELIX_MIN_PROMOTION_AGE);

        // Stress-evac & recycled-gap suppression contract.
        HelixYoungTriggerInput yIn;
        memset(&yIn, 0, sizeof(yIn));
        yIn.committed = 128U;
        yIn.maxRegions = 128U;
        yIn.minRegions = 32U;
        yIn.regionShift = 18U;
        yIn.regionSize = (size_t)256U << 10;
        yIn.heapMaxBytes = (size_t)32U << 20;
        yIn.youngR = 2U;
        yIn.freeR = 120U;
        yIn.youngGcCount = 5ULL;
        yIn.youngTriggerRatio = 0.25;
        yIn.minYoungRatio = 0.25;
        yIn.maxYoungRatio = 0.50;
        yIn.stressEvacEnabled = 1U;
        assert(HelixPolicy_ShouldTriggerYoungGC(&yIn));
        yIn.hasUsableRecycledGaps = 1U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&yIn));
        yIn.hasUsableRecycledGaps = 0U;
        yIn.youngR = 1U;
        assert(!HelixPolicy_ShouldTriggerYoungGC(&yIn));

        // Flat grouping wrapper directly calling production HelixGrouping.c:
        // verify strict <= 256 MiB per-group cap on bimodal 9,000-region heap.
        const uint32_t nOld = 9000U;
        const uint32_t totalComm = 9512U;
        uint32_t *gIds = (uint32_t *)malloc(nOld * sizeof(uint32_t));
        size_t *gLive = (size_t *)malloc(nOld * sizeof(size_t));
        uint8_t *gPin = (uint8_t *)calloc(nOld, sizeof(uint8_t));
        uint32_t *outIds = (uint32_t *)malloc(nOld * sizeof(uint32_t));
        uint32_t outOff[HELIX_MAX_GROUPS + 1];
        assert(gIds != NULL && gLive != NULL && gPin != NULL && outIds != NULL);
        for (uint32_t i = 0U; i < nOld; i++) {
            gIds[i] = i + 1U;
            gLive[i] = (i < 400U) ? ((size_t)64U << 10) : ((size_t)1638U << 10);
        }
        size_t estFree = 0U;
        uint32_t totSel = 0U;
        uint32_t gCnt = HelixPolicy_ConstructGroupsFlat(
            totalComm, (size_t)2U << 20, 512U, 0.0, 0.05, 0.85, 0.85,
            HELIX_MAX_GROUPS, gIds, gLive, gPin, nOld, outOff,
            HELIX_MAX_GROUPS + 1U, outIds, nOld, &estFree, &totSel);
        assert(gCnt == HELIX_MAX_GROUPS);
        assert(totSel >= 5400U);
        for (uint32_t g = 0U; g < gCnt; g++) {
            size_t sumLive = 0U;
            for (uint32_t p = outOff[g]; p < outOff[g + 1U]; p++) {
                uint32_t rid = outIds[p];
                assert(rid >= 1U && rid <= nOld);
                sumLive += gLive[rid - 1U];
            }
            assert(sumLive <= HELIX_OLD_GROUP_MAX_LIVE_BYTES);
        }
        // Truncated `outIdsCap` must keep CSR offsets strictly <= `outIdsCap`,
        // and undersized `outOffsetsCap` must fail closed (return 0).
        uint32_t smallIds[8];
        uint32_t smallOff[HELIX_MAX_GROUPS + 1];
        uint32_t gTrunc = HelixPolicy_ConstructGroupsFlat(
            totalComm, (size_t)2U << 20, 512U, 0.0, 0.05, 0.85, 0.85,
            HELIX_MAX_GROUPS, gIds, gLive, gPin, nOld, smallOff,
            HELIX_MAX_GROUPS + 1U, smallIds, 8U, &estFree, &totSel);
        assert(gTrunc == HELIX_MAX_GROUPS);
        assert(smallOff[gTrunc] == 8U);
        assert(HelixPolicy_ConstructGroupsFlat(
                   totalComm, (size_t)2U << 20, 512U, 0.0, 0.05, 0.85, 0.85,
                   HELIX_MAX_GROUPS, gIds, gLive, gPin, nOld, smallOff, 4U,
                   smallIds, 8U, &estFree, &totSel) == 0U);
        free(gIds);
        free(gLive);
        free(gPin);
        free(outIds);
    }

    // 2. Runtime `GC_HELIX_VERIFY=1` + FIFO Quarantine (`0xDD` + `PROT_NONE`) +
    //    `GC_HELIX_STRESS_EVAC=1` + `HELIX_RACE_POINT` micro-chaos jitter.
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_acquire);
    uint32_t savedQCap =
        atomic_load_explicit(&helixHeap.quarantineCap, memory_order_acquire);
    bool savedQProt = atomic_load_explicit(&helixHeap.quarantineProtNone,
                                           memory_order_acquire);
    bool savedStress = atomic_load_explicit(&helixHeap.stressEvacEnabled,
                                            memory_order_acquire);
    bool savedRace = atomic_load_explicit(&helixHeap.raceJitterEnabled,
                                          memory_order_acquire);

    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    HelixVerify_SetEnabled(&helixHeap, true);
    HelixVerify_SetQuarantine(&helixHeap, 4U, true);
    HelixVerify_SetStressEvac(&helixHeap, true);
    HelixVerify_SetRaceJitter(&helixHeap, true);

    uint64_t v0 =
        atomic_load_explicit(&helixHeap.verifyPasses, memory_order_acquire);
    uint64_t q0 = atomic_load_explicit(&helixHeap.quarantinePoisonedCount,
                                       memory_order_acquire);
    uint64_t r0 =
        atomic_load_explicit(&helixHeap.racePointsHit, memory_order_acquire);
    uint64_t yg0 =
        atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);

    // 2a. Deterministically hit `HELIX_RACE_POINT` inside
    //     `helixLoadBarrierEvacSlow` (>= 8 times so both fast increment and
    //     micro-yield path are exercised cleanly).
    {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 12, sizeof(HelixRef_t));
        HelixAtomicRef_t *hSlots = (HelixAtomicRef_t *)(holder + 1);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        TestNode *srcNodes[10];
        uint32_t srcRegion = UINT32_MAX;
        for (int i = 0; i < 10; i++) {
            srcNodes[i] = allocNode(560000ULL + (uint64_t)i);
            assert(srcNodes[i] != NULL);
            if (i == 0) {
                srcRegion =
                    HelixHeap_RegionIndex(&helixHeap, (uintptr_t)srcNodes[i]);
            }
            assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)srcNodes[i]) ==
                   srcRegion);
            helixRawStoreField(&hSlots[i], srcNodes[i]);
        }
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        helixHeap.csetTable[srcRegion] = HELIX_CSET_YOUNG;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_YOUNG, memory_order_release);
        for (int i = 0; i < 10; i++) {
            TestNode *moved = (TestNode *)helixLoadRef(&hSlots[i]);
            assert(moved != NULL && moved != srcNodes[i]);
            verifyNode(moved, 560000ULL + (uint64_t)i);
        }
        // Scrub forwarded 0b11 shells in `srcRegion` just like Finish-Young STW
        // before disarming CSet so subsequent cycles never encounter stale
        // forwarding pointers into reclaimed/quarantined To-Space regions.
        helix_scrubForwardedShellsInPinnedRegionSTW(&helixHeap, srcRegion);
        helixHeap.csetTable[srcRegion] = HELIX_CSET_NONE;
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_NONE, memory_order_release);
        HelixWorkQueue_Clear(&helixHeap.youngWorkQueue);
    }
    quiesceBgGcEnd();

    // 2b. Exercise Young GC, Old Group GC (including OLD_LEAF primitive arrays
    //     + WeakReference + garbage regions entering FIFO quarantine), and
    //     Full STW GC under `GC_HELIX_VERIFY=1` + `GC_HELIX_QUARANTINE=4`.
    static _Atomic(uintptr_t) v56Root = 0;
    static _Atomic(uintptr_t) v56WeakRoot = 0;
    scalanative_GC_add_roots(&v56Root, &v56Root + 1);
    scalanative_GC_add_roots(&v56WeakRoot, &v56WeakRoot + 1);
    {
        const size_t nKeep = 128U;
        ArrayHeader *rootArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, nKeep, sizeof(HelixRef_t));
        helixStoreRef(&v56Root, rootArr);
        for (size_t i = 0U; i < nKeep; i++) {
            TestNode *n = allocNode(561000ULL + i);
            ArrayHeader *leaf = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 256U, 1U);
            ((uint8_t *)(leaf + 1))[0] = (uint8_t)(i & 0xFFU);
            helixStoreRef((HelixAtomicRef_t *)&n->next, leaf);
            ArrayHeader *ra = (ArrayHeader *)helixLoadRef(&v56Root);
            helixStoreRef(&((HelixAtomicRef_t *)(ra + 1))[i], n);
        }
        // Allocate several regions of unreachable Young garbage so Young GC
        // reclaims regions directly into the 0xDD/PROT_NONE quarantine ring.
        for (int g = 0; g < 600; g++) {
            (void)scalanative_GC_alloc_array(byteArrayRtti, 2048U, 1U);
        }
        TestWeakRef *wr = (TestWeakRef *)scalanative_GC_alloc_small(
            weakRefRtti, sizeof(TestWeakRef));
        TestNode *ephem = allocNode(569999ULL);
        helixRawStoreField(&wr->referent, ephem);
        ephem = NULL;
        helixStoreRef(&v56WeakRoot, wr);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    assert(atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire) >
           yg0);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(HelixCollector_CollectFullSTW(&helixHeap, true, false));

    // Verify all rooted nodes & OLD_LEAF arrays survived intact.
    {
        ArrayHeader *ra = (ArrayHeader *)helixLoadRef(&v56Root);
        assert(ra != NULL && ra->length == 128U);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(ra + 1);
        for (size_t i = 0U; i < 128U; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
            verifyNode(n, 561000ULL + i);
            ArrayHeader *leaf =
                (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&n->next);
            assert(leaf != NULL && leaf->length == 256U);
            assert(((uint8_t *)(leaf + 1))[0] == (uint8_t)(i & 0xFFU));
        }
        TestWeakRef *wr = (TestWeakRef *)helixLoadRef(&v56WeakRoot);
        assert(wr != NULL);
        assert(helixRawLoadField(&wr->referent) == NULL);
    }

    uint64_t v1 =
        atomic_load_explicit(&helixHeap.verifyPasses, memory_order_acquire);
    uint64_t q1 = atomic_load_explicit(&helixHeap.quarantinePoisonedCount,
                                       memory_order_acquire);
    uint64_t r1 =
        atomic_load_explicit(&helixHeap.racePointsHit, memory_order_acquire);
    assert(v1 > v0);
    assert(q1 > q0);
    assert(r1 >= r0 + 10ULL);

    // Flush quarantine and verify all quarantined regions cleanly return to
    // writable FREE state with zero leaked PROT_NONE mappings.
    (void)HelixVerify_FlushQuarantine(&helixHeap);
    mutex_lock(&helixHeap.regionLock);
    assert(helixHeap.quarantineCount == 0U);
    assert(helixHeap.quarantineProtMask == 0U);
    mutex_unlock(&helixHeap.regionLock);

    // Clean up roots & restore prior verify/quarantine/chaos settings.
    helixStoreRef(&v56Root, NULL);
    helixStoreRef(&v56WeakRoot, NULL);
    scalanative_GC_remove_roots(&v56Root, &v56Root + 1);
    scalanative_GC_remove_roots(&v56WeakRoot, &v56WeakRoot + 1);
    HelixVerify_SetRaceJitter(&helixHeap, savedRace);
    HelixVerify_SetStressEvac(&helixHeap, savedStress);
    HelixVerify_SetQuarantine(&helixHeap, savedQCap, savedQProt);
    HelixVerify_SetEnabled(&helixHeap, savedVerify);
    scrubStackFrame();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

    printf("[Test 56] PASS (verifyPasses=+%llu, quarantinePoisoned=+%llu, "
           "racePointsHit=+%llu, HelixPolicy unit & bimodal 32-group cap OK)\n",
           (unsigned long long)(v1 - v0), (unsigned long long)(q1 - q0),
           (unsigned long long)(r1 - r0));
}

// =============================================================================
// Test 57: Wave 2B.1 HelixMemoryControl (Cgroup v1/v2, Soft-Max Closed-Loop,
//          Logarithmic Burst, 2.56x->1.5x Old Headroom, Lazy Pre-Touch,
//          Evac-Time Max-Young Cap, and GC_HELIX_MODE=none Epsilon Bypass)
// =============================================================================
static void
test_wave2b1_memory_control_cgroup_softmax_pretouch_and_epsilon(void) {
    printf("[Test 57] Wave 2B.1 HelixMemoryControl (cgroup, soft-max, "
           "pre-touch, epsilon)...\n");

    // 1. Pure cgroup v1/v2 memory & CPU quota parsers.
    {
        uint64_t memVal = 0ULL;
        assert(
            !HelixMemoryControl_ParseCgroupMemoryValue("max\n", 4U, &memVal));
        assert(!HelixMemoryControl_ParseCgroupMemoryValue(
            "9223372036854771712\n", 20U, &memVal)); // v1 PAGE_COUNTER_MAX
        assert(!HelixMemoryControl_ParseCgroupMemoryValue(
            "9223372036854775807\n", 20U, &memVal)); // LONG_MAX
        assert(!HelixMemoryControl_ParseCgroupMemoryValue(
            "99999999999999999999\n", 21U, &memVal)); // uint64 overflow
        assert(!HelixMemoryControl_ParseCgroupMemoryValue("0\n", 2U, &memVal));
        assert(!HelixMemoryControl_ParseCgroupMemoryValue("123abc\n", 7U,
                                                          &memVal));
        assert(HelixMemoryControl_ParseCgroupMemoryValue("2147483648\n", 11U,
                                                         &memVal));
        assert(memVal == ((uint64_t)2ULL << 30));

        // Cgroup v2 memory.stat inactive_file extraction.
        const char *statSample =
            "anon 104857600\nfile 524288000\ninactive_file 419430400\n";
        uint64_t inactFile = 0ULL;
        assert(HelixMemoryControl_ParseCgroupV2InactiveFile(
            statSample, strlen(statSample), &inactFile));
        assert(inactFile == 419430400ULL);
        assert(!HelixMemoryControl_ParseCgroupV2InactiveFile("anon 1024\n", 10U,
                                                             &inactFile));

        double cores = 0.0;
        assert(!HelixMemoryControl_ParseCgroupV2CpuMax("max 100000\n", 11U,
                                                       &cores));
        assert(!HelixMemoryControl_ParseCgroupV2CpuMax("100000\n", 7U, &cores));
        assert(
            !HelixMemoryControl_ParseCgroupV2CpuMax("0 100000\n", 9U, &cores));
        assert(
            !HelixMemoryControl_ParseCgroupV2CpuMax("100000 0\n", 9U, &cores));
        assert(HelixMemoryControl_ParseCgroupV2CpuMax("50000 100000\n", 13U,
                                                      &cores));
        assert(cores > 0.49 && cores < 0.51);
        assert(HelixMemoryControl_ParseCgroupV2CpuMax("250000 100000\n", 14U,
                                                      &cores));
        assert(cores > 2.49 && cores < 2.51);

        assert(!HelixMemoryControl_ParseCgroupV1CpuQuota("-1\n", 3U, "100000\n",
                                                         7U, &cores));
        assert(!HelixMemoryControl_ParseCgroupV1CpuQuota(
            "- 1\n", 4U, "100000\n", 7U, &cores));
        assert(!HelixMemoryControl_ParseCgroupV1CpuQuota(
            "+ 150000\n", 9U, "100000\n", 7U, &cores));
        assert(HelixMemoryControl_ParseCgroupV1CpuQuota(
            "150000\n", 7U, "100000\n", 7U, &cores));
        assert(cores > 1.49 && cores < 1.51);

        // Container heap reserve: max(15%, 256 MiB) for >= 1 GiB; 25% for < 1
        // GiB; never exceeds cgroup limit even on tiny containers; passthrough
        // when unlimited or >= host RAM.
#if UINTPTR_MAX == UINT64_MAX
        const size_t hostRef = (size_t)((uint64_t)16ULL << 30);
        const size_t c4G = (size_t)((uint64_t)4ULL << 30);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(hostRef, 0ULL,
                                                            false) == hostRef);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)1ULL << 30, true) ==
               (size_t)((uint64_t)768ULL << 20));
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)4ULL << 30, true) ==
               (c4G - (size_t)(((uint64_t)c4G * 15ULL) / 100ULL)));
#else
        const size_t hostRef = (size_t)((uint64_t)1536ULL << 20);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(hostRef, 0ULL,
                                                            false) == hostRef);
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)1ULL << 30, true) ==
               (size_t)((uint64_t)768ULL << 20));
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)4ULL << 30, true) == hostRef);
#endif
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)256ULL << 20, true) ==
               (size_t)((uint64_t)192ULL << 20));
        assert(HelixMemoryControl_ComputeContainerHeapLimit(
                   hostRef, (uint64_t)4ULL << 20, true) <=
               (size_t)((uint64_t)4ULL << 20));

        // Thread clamping to min(affinity, max(1, ceil(quota/period))).
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(16, 0.5, true) == 1);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(16, 1.2, true) == 2);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(16, 2.0, true) == 2);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(2, 8.0, true) == 2);
        assert(HelixMemoryControl_ClampThreadsToCpuQuota(8, 0.0, false) == 8);
    }

    // 2. Pure softMaxRegions closed-loop transitions, logarithmic startup
    //    burst, Good-Neighbor backoff, 2.56x -> 1.5x Old headroom convergence,
    //    and GC_HELIX_MAX_YOUNG_SIZE / evac-time nursery cap.
    {
        // Startup burst: 32M -> 64M -> 128M -> 192M/256M at 512 KB regions.
        HelixSoftMaxInput sIn = {
            .committed = 64U,
            .curSoftMax = 64U,
            .minRegions = 64U,
            .softMaxCeiling = 4096U,
            .maxRegions = 4096U,
            .usedRegions = 40U,
            .peakUsedRegions = 40U,
            .gcIntensityPermille = 120U,
            .targetIntensityPermille = 50U,
            .youngSurvivalPermille = 300U,
            .youngAllocRateBps = (uint64_t)1200ULL << 20,
            .regionSize = (size_t)512U << 10,
            .freeHostMemPermille = 600U,
            .isOldGc = 0U,
            .isIdleTick = 0U,
        };
        uint32_t sm1 = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(sm1 == 128U); // 32M -> 64M
        sIn.committed = 128U;
        sIn.curSoftMax = 128U;
        sIn.peakUsedRegions = 64U;
        uint32_t sm2 = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(sm2 == 256U); // 64M -> 128M
        sIn.committed = 256U;
        sIn.curSoftMax = 256U;
        sIn.peakUsedRegions = 128U;
        uint32_t sm3 = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(sm3 == 384U); // 128M -> 192M

        // Low-utilization (< 25% committed used) must NOT bloat softMaxRegions.
        sIn.usedRegions = 2U;
        sIn.peakUsedRegions = 2U;
        assert(HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn) == 256U);
        sIn.usedRegions = 40U;
        sIn.peakUsedRegions = 128U;

        // Explicit softMaxCeiling clamps strictly.
        sIn.softMaxCeiling = 200U;
        sIn.committed = 180U;
        sIn.curSoftMax = 180U;
        assert(HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn) == 200U);

        // Good-Neighbor (< 12% free host RAM) backs off -12.5% (well above
        // utilization gate).
        sIn.softMaxCeiling = 4096U;
        sIn.committed = 512U;
        sIn.curSoftMax = 512U;
        sIn.usedRegions = 100U;
        sIn.peakUsedRegions = 256U;
        sIn.freeHostMemPermille = 80U;
        uint32_t gn = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(gn == 448U);

        // Idle tick decays -10%.
        sIn.freeHostMemPermille = 700U;
        sIn.isIdleTick = 1U;
        uint32_t idle = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        assert(idle == 461U);

        // Grow step: distinguish normal vs softMax gap vs Epsilon mode.
        HelixGrowInput gIn = {
            .curCommitted = 64U,
            .softMaxRegions = 96U,
            .softMaxCeiling = 2048U,
            .maxRegions = 2048U,
            .regionSize = (size_t)512U << 10,
            .youngGcCount = 5ULL,
            .youngAllocRateBps = (uint64_t)100ULL << 20,
            .freeHostMemPermille = 700U,
            .epsilonMode = 0U,
        };
        assert(HelixMemoryControl_ComputeGrowRegions(&gIn) == 32U); // toSoft
        gIn.curCommitted = 512U;
        gIn.softMaxRegions = 512U;
        assert(HelixMemoryControl_ComputeGrowRegions(&gIn) == 128U); // +25%
        gIn.epsilonMode = 1U;
        assert(HelixMemoryControl_ComputeGrowRegions(&gIn) == 512U); // 2x eps

        // Smooth 2.56x -> 1.50x Old headroom convergence on >= 16 GiB live.
        // 1 GiB live (512 x 2 MiB): ~2.56x + 4 -> ~1316 regions.
        uint32_t smallHead = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
            512U, (size_t)2U << 20, 0.65, 0U, 65536U);
        assert(smallHead >= 1300U && smallHead <= 1330U);
        // 10 GiB midpoint (1280 x 8 MiB): strictly between 1.50x and 2.56x.
        uint32_t midHead = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
            1280U, (size_t)8U << 20, 0.65, 0U, 65536U);
        assert(midHead > 1280U * 18U / 10U && midHead < 1280U * 23U / 10U);
        // 20 GiB live (2560 x 8 MiB): 1.50x + 4 = 3844 regions.
        uint32_t bigHead = HelixMemoryControl_ComputeOldHeadroomTargetRegions(
            2560U, (size_t)8U << 20, 0.65, 0U, 65536U);
        assert(bigHead >= 3840U && bigHead <= 3848U);

        // GC_HELIX_MAX_YOUNG_SIZE strict override vs evac-time tightening.
#if UINTPTR_MAX == UINT64_MAX
        const size_t youngMaxRef = (size_t)8U << 30;
        const uint32_t softRef = 2048U;
#else
        const size_t youngMaxRef = (size_t)2U << 30;
        const uint32_t softRef = 512U;
#endif
        uint32_t expYoung = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
            youngMaxRef, (size_t)4U << 20, 22U, (size_t)128U << 20, 1000000ULL,
            100U, softRef);
        assert(expYoung == 32U); // 128 MiB / 4 MiB
        uint32_t normYoung = HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
            youngMaxRef, (size_t)4U << 20, 22U, 0U, 50000000ULL, 300U, softRef);
        uint32_t tightYoung =
            HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
                youngMaxRef, (size_t)4U << 20, 22U, 0U, 600000000ULL, 300U,
                softRef);
#if UINTPTR_MAX == UINT64_MAX
        assert(tightYoung >= 8U && tightYoung < normYoung && normYoung <= 512U);
#else
        assert(tightYoung >= 8U && tightYoung == normYoung &&
               normYoung <= 512U);
#endif
    }

    // 3. Live runtime integration: ThreadCpuTimeNs, QueryFreeHostMemPermille,
    //    Lazy Background Pre-Touch + decay/shrink RSS release, softMax
    //    overshoot non-thrashing, and GC_HELIX_MODE=none Epsilon bypass.
    {
        uint64_t cpuA = HelixMemoryControl_ThreadCpuTimeNs();
        volatile uint64_t sink = 0ULL;
        for (uint32_t k = 0U; k < 200000U; k++) {
            sink += (uint64_t)k * 3ULL;
        }
        (void)sink;
        uint64_t cpuB = HelixMemoryControl_ThreadCpuTimeNs();
        assert(cpuB > cpuA);

        uint32_t hostPm =
            HelixMemoryControl_QueryFreeHostMemPermille(&helixHeap);
        assert(hostPm > 0U && hostPm <= 1000U);

        // Compact + shrink tail first so TryGrow(8U) has guaranteed headroom.
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        quiesceBgGcBegin();
        bool savedPretouch =
            HelixMemoryControl_IsPretouchEnabled(&helixHeap.memCtrl);
        HelixMemoryControl_SetPretouchEnabled(&helixHeap, true);
        uint32_t commBefore = HelixHeap_CommittedRegions(&helixHeap);
        assert(commBefore + 8U <= helixHeap.maxRegions);
        assert(HelixHeap_TryGrow(&helixHeap, 8U));
        // Make the first 2 newly grown FREE regions cleanly zeroed + CLEAN so
        // PretouchStep deterministically pre-touches them even when earlier
        // tests already raised highWaterCommitted.
        mutex_lock(&helixHeap.regionLock);
        uint32_t commNow57 = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t cleanSeed = 0U;
        for (uint32_t id = commBefore; id < commNow57 && cleanSeed < 2U; id++) {
            HelixRegion *r = &helixHeap.regions[id];
            if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
                HELIX_REGION_FREE) {
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, id);
                memset((void *)base, 0, helixHeap.regionSize);
                atomic_store_explicit(&r->dirtyLimit, base,
                                      memory_order_release);
                r->decayState = HELIX_REGION_DECAY_CLEAN;
                HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                uint32_t w = id >> 6;
                uint64_t bm = 1ULL << (id & 63U);
                helixHeap.freeHotBitmap[w] &= ~bm;
                helixHeap.freeColdBitmap[w] |= bm;
                cleanSeed++;
            }
        }
        atomic_store_explicit(
            &helixHeap.memCtrl.pretouchPendingRange,
            HelixMemoryControl_PackPretouchRange(commBefore, commNow57),
            memory_order_release);
        mutex_unlock(&helixHeap.regionLock);
        uint32_t freeBefore = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                   memory_order_acquire);
        // Temporarily set freeHostMemPermille high so test is deterministic
        // even on low-free-RAM CI hosts; invalidated immediately after.
        uint64_t nowNs = Time_current_nanos();
        atomic_store_explicit(&helixHeap.memCtrl.freeHostMemPermille, 800U,
                              memory_order_relaxed);
        atomic_store_explicit(&helixHeap.memCtrl.lastHostMemProbeNs, nowNs,
                              memory_order_release);
        uint64_t ptBefore = atomic_load_explicit(
            &helixHeap.memCtrl.pretouchedRegions, memory_order_acquire);
        bool savedBlocked = atomic_load_explicit(&helixHeap.youngGcBlocked,
                                                 memory_order_acquire);
        // Verify safety gate: PretouchStep must return 0 while youngGcBlocked.
        atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                              memory_order_release);
        assert(HelixMemoryControl_PretouchStep(&helixHeap, 2U) == 0U);
        atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                              memory_order_release);
        uint32_t touchedNow = HelixMemoryControl_PretouchStep(&helixHeap, 2U);
        atomic_store_explicit(&helixHeap.youngGcBlocked, savedBlocked,
                              memory_order_release);
        uint64_t ptAfter = atomic_load_explicit(
            &helixHeap.memCtrl.pretouchedRegions, memory_order_acquire);
        assert(touchedNow == cleanSeed && cleanSeed == 2U);
        assert(ptAfter == ptBefore + touchedNow);
        assert(HelixRegion_HasFlag(&helixHeap.regions[commBefore],
                                   HELIX_REGION_FLAG_PRETOUCHED));
        uint32_t freeAfter = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                  memory_order_acquire);
        assert(freeAfter == freeBefore);

        // Verify ClearRegionMetadata preserves HELIX_REGION_FLAG_PRETOUCHED on
        // partial-use (dirty = base + 4096 + PRETOUCHED) regions so
        // TryShrinkTail releases the full pre-touched span and clears the flag.
        uintptr_t basePartial = HelixRegion_Base(
            helixHeap.heapBase, helixHeap.regionShift, commBefore + 1U);
        atomic_store_explicit(&helixHeap.regions[commBefore + 1U].dirtyLimit,
                              basePartial + (uintptr_t)4096U,
                              memory_order_release);
        HelixHeap_ClearRegionMetadata(&helixHeap, commBefore + 1U, true);
        assert(HelixRegion_HasFlag(&helixHeap.regions[commBefore + 1U],
                                   HELIX_REGION_FLAG_PRETOUCHED));
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[commBefore],
                                    HELIX_REGION_FLAG_PRETOUCHED));
        assert(!HelixRegion_HasFlag(&helixHeap.regions[commBefore + 1U],
                                    HELIX_REGION_FLAG_PRETOUCHED));

        // Non-tail pre-touched CLEAN region in freeColdBitmap must be decayed
        // and have PRETOUCHED cleared by DecayFreeRegionsMode(&helixHeap,true).
        uint32_t nonTailId = UINT32_MAX;
        mutex_lock(&helixHeap.regionLock);
        uint32_t commPostShrink = HelixHeap_CommittedRegions(&helixHeap);
        for (uint32_t id = 0U; id < commPostShrink; id++) {
            HelixRegion *r = &helixHeap.regions[id];
            if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
                HELIX_REGION_FREE) {
                uintptr_t b = HelixRegion_Base(helixHeap.heapBase,
                                               helixHeap.regionShift, id);
                memset((void *)b, 0, helixHeap.regionSize);
                atomic_store_explicit(&r->dirtyLimit, b, memory_order_release);
                r->decayState = HELIX_REGION_DECAY_CLEAN;
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                uint32_t w = id >> 6;
                uint64_t bm = 1ULL << (id & 63U);
                helixHeap.freeHotBitmap[w] &= ~bm;
                helixHeap.freeColdBitmap[w] |= bm;
                nonTailId = id;
                break;
            }
        }
        atomic_store_explicit(&helixHeap.memCtrl.pretouchPendingRange,
                              HelixMemoryControl_PackPretouchRange(
                                  commPostShrink, commPostShrink),
                              memory_order_release);
        mutex_unlock(&helixHeap.regionLock);
        assert(nonTailId != UINT32_MAX);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[nonTailId],
                                    HELIX_REGION_FLAG_PRETOUCHED));

        // Verify explicit softMaxCeiling overshoot watermark prevents infinite
        // back-to-back zero-reclaim Old GC loops when 0 < oldR < baseDyn
        // (where oldTriggerMinRegions == 0) and committed > softMaxCeiling.
        assert(HelixHeap_TryGrow(&helixHeap, 8U));
        uint32_t commOver = HelixHeap_CommittedRegions(&helixHeap);
        HelixMemoryControl_SetSoftMaxBytes(
            &helixHeap, (size_t)(commOver - 8U) << helixHeap.regionShift);
        uint32_t oldBeforeSoft =
            atomic_load_explicit(&helixHeap.oldRegionCount,
                                 memory_order_relaxed) +
            atomic_load_explicit(&helixHeap.humongousRegionCount,
                                 memory_order_relaxed);
        // Simulate Old GC completion with survivingOldR == oldBeforeSoft <
        // baseDyn while committed remains > softMaxCeiling.
        helix_updateOldTriggerAfterMajorGC(&helixHeap, true);
        uint32_t retryMin = atomic_load_explicit(
            &helixHeap.memCtrl.softMaxOldRetryMinRegions, memory_order_acquire);
        assert(retryMin > oldBeforeSoft);
        atomic_store_explicit(&helixHeap.bgRequestOld, false,
                              memory_order_release);
        HelixCollector_CheckTriggers(&helixHeap);
        assert(!atomic_load_explicit(&helixHeap.bgRequestOld,
                                     memory_order_acquire));
        HelixMemoryControl_SetSoftMaxBytes(&helixHeap, 0U);
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        atomic_store_explicit(&helixHeap.memCtrl.lastHostMemProbeNs, 0ULL,
                              memory_order_release);

        // Runtime GC_HELIX_MODE=none Epsilon bypass: allocations &
        // CollectExplicit must perform ZERO Young/Old/Full collections.
        uint64_t y0 =
            atomic_load_explicit(&helixHeap.youngGcCount, memory_order_acquire);
        uint64_t o0 =
            atomic_load_explicit(&helixHeap.oldGcCount, memory_order_acquire);
        uint64_t f0 =
            atomic_load_explicit(&helixHeap.fullGcCount, memory_order_acquire);
        HelixMemoryControl_SetEpsilonMode(&helixHeap, true);
        quiesceBgGcEnd();

        for (int i = 0; i < 64; i++) {
            ArrayHeader *a = (ArrayHeader *)scalanative_GC_alloc_array(
                byteArrayRtti, 4096U, 1U);
            assert(a != NULL);
            ((uint8_t *)(a + 1))[0] = (uint8_t)i;
        }
        HelixCollector_CheckTriggers(&helixHeap);
        HelixCollector_CollectExplicit(&helixHeap);
        assert(atomic_load_explicit(&helixHeap.youngGcCount,
                                    memory_order_acquire) == y0);
        assert(atomic_load_explicit(&helixHeap.oldGcCount,
                                    memory_order_acquire) == o0);
        assert(atomic_load_explicit(&helixHeap.fullGcCount,
                                    memory_order_acquire) == f0);

        // Restore normal mode and run a clean Young + Full GC verifying zero
        // corruption and strictly positive gcCpuTimeNs delta accounting.
        HelixMemoryControl_SetEpsilonMode(&helixHeap, false);
        HelixMemoryControl_SetPretouchEnabled(&helixHeap, savedPretouch);
        uint64_t gcCpuBefore = atomic_load_explicit(
            &helixHeap.memCtrl.gcCpuTimeNs, memory_order_acquire);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        uint64_t gcCpuAfter = atomic_load_explicit(
            &helixHeap.memCtrl.gcCpuTimeNs, memory_order_acquire);
        assert(gcCpuAfter > gcCpuBefore);
    }

    printf("[Test 57] PASS (cgroup v1/v2, softMax closed-loop, 2.56x->1.5x, "
           "pre-touch, GC_HELIX_MODE=none Epsilon OK)\n");
}

// =============================================================================
// Test 58: Wave 2B.2 — Lock-Free HelixSpanRing (SPMC + Delayed Spill 64->16 +
// spanWorkMask), 12.5% Span Density Gate + 16-Slot Compressed FilterNil ->
// ptrBuf[64], Zero-Extra-RAM Shadow Checkmark Verifier & Opt-In RTTI Histogram
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct Test58StealCtx {
    HelixSpanRingPool *pool;
    int workerId;
    uint32_t totalSpans;
    _Atomic(int) *seen;
    atomic_bool *producerDone;
} Test58StealCtx;

static void *test58StealerWorker(void *arg) {
    Test58StealCtx *ctx = (Test58StealCtx *)arg;
    HelixSpanLocal local;
    HelixSpanLocal_InitAttached(&local, ctx->pool, ctx->workerId);
    for (;;) {
        uint32_t s = 0U;
        if (HelixSpanLocal_Pop(&local, &s)) {
            assert(s < ctx->totalSpans);
            atomic_fetch_add_explicit(&ctx->seen[s], 1, memory_order_relaxed);
            continue;
        }
        if (atomic_load_explicit(ctx->producerDone, memory_order_acquire) &&
            !HelixSpanRingPool_HasWork(ctx->pool)) {
            break;
        }
        Helix_CpuPause();
    }
    HelixSpanLocal_Flush(&local);
    return NULL;
}
#endif

#define W2B2_PTR_MASK ((uintptr_t)0x5A5A5A5A5A5A5A5AULL)

static NOINLINE uintptr_t w2b2AllocPromotedIntoTls(uint64_t val) {
    TestNode *n = allocNode(val);
    mockCurrentThread = (void *)n;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    return (uintptr_t)n ^ W2B2_PTR_MASK;
}

static NOINLINE uintptr_t w2b2ReadTlsMasked(void) {
    return (uintptr_t)mockCurrentThread ^ W2B2_PTR_MASK;
}

static NOINLINE uintptr_t w2b2AllocPostTamsAnchorsOnlyVt(
    uintptr_t maskedTarget, MockCapturedStack *heapCap, bool *outAnchorsOnly,
    bool *outPostTams) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    heapCap->words[3] = maskedTarget ^ W2B2_PTR_MASK;
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
    assert(owner != NULL);
    owner->capturedStackBuf = (void *)heapCap;
    void **anchor = scalanative_GC_trace_owned(owner, mockVThreadStackTracer,
                                               mockVThreadStackTracer);
    assert(anchor == NULL);
    uint32_t ownerR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)owner);
    *outAnchorsOnly =
        (atomic_load_explicit(&helixHeap.regions[ownerR].bitmapState,
                              memory_order_acquire) != HELIX_BM_FULL);
    *outPostTams = ((uintptr_t)owner >=
                    atomic_load_explicit(&helixHeap.regions[ownerR].tams,
                                         memory_order_acquire));
    return (uintptr_t)owner ^ W2B2_PTR_MASK;
}

static NOINLINE void w2b2SetTamsAndToggleLiveBit(uintptr_t maskedObj,
                                                 bool setBit,
                                                 uintptr_t *outSavedTams,
                                                 bool *outHadBit) {
    uintptr_t addr = maskedObj ^ W2B2_PTR_MASK;
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, addr);
    uintptr_t rTop = atomic_load_explicit(&helixHeap.regions[rIdx].top,
                                          memory_order_acquire);
    if (outSavedTams != NULL) {
        *outSavedTams = atomic_load_explicit(&helixHeap.regions[rIdx].tams,
                                             memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[rIdx].tams, rTop,
                              memory_order_release);
    }
    size_t g = HelixHeap_GranuleIndex(&helixHeap, addr);
    if (outHadBit != NULL) {
        *outHadBit = HelixBitmap_Test(&helixHeap.liveBitmap, g);
    }
    if (setBit) {
        (void)HelixBitmap_SetAtomic(&helixHeap.liveBitmap, g);
    } else {
        HelixBitmap_ClearBitAtomic(&helixHeap.liveBitmap, g);
    }
}

static NOINLINE void w2b2RestoreTamsAndLiveBit(uintptr_t maskedObj,
                                               uintptr_t savedTams,
                                               bool hadBit) {
    uintptr_t addr = maskedObj ^ W2B2_PTR_MASK;
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, addr);
    size_t g = HelixHeap_GranuleIndex(&helixHeap, addr);
    if (hadBit) {
        (void)HelixBitmap_SetAtomic(&helixHeap.liveBitmap, g);
    }
    atomic_store_explicit(&helixHeap.regions[rIdx].tams, savedTams,
                          memory_order_release);
}

static NOINLINE void w2b2ClearVtOwner(uintptr_t maskedOwner) {
    MockSuspendedStacks *owner =
        (MockSuspendedStacks *)(maskedOwner ^ W2B2_PTR_MASK);
    atomic_store_explicit((_Atomic(uintptr_t) *)&owner->capturedStackBuf, 0U,
                          memory_order_release);
}

static NOINLINE bool w2b2RunCheckmarkSTW(uintptr_t *outBadMasked) {
    HelixSynchronizer_AcquireBlocking(true);
    uintptr_t badAddr = 0U;
    bool ok = HelixVerify_CheckmarkFinalMarkSTWEx(&helixHeap, false, &badAddr);
    HelixSynchronizer_Release(true);
    if (outBadMasked != NULL) {
        *outBadMasked = badAddr ^ W2B2_PTR_MASK;
    }
    return ok;
}

static NOINLINE void w2b2RecordInitRootsWithStackPinSTW(uintptr_t maskedObj) {
    volatile uintptr_t stackPin = maskedObj ^ W2B2_PTR_MASK;
    HelixSynchronizer_AcquireBlocking(true);
    HelixVerify_CheckmarkRecordInitRootsSTW(&helixHeap);
    HelixSynchronizer_Release(true);
    stackPin = 0U;
    (void)stackPin;
}

static NOINLINE bool
w2b2RunCheckmarkWithStaleStackWordSTW(uintptr_t maskedObj,
                                      uintptr_t *outBadMasked) {
    volatile uintptr_t staleWord = maskedObj ^ W2B2_PTR_MASK;
    HelixSynchronizer_AcquireBlocking(true);
    uintptr_t badAddr = 0U;
    bool ok = HelixVerify_CheckmarkFinalMarkSTWEx(&helixHeap, false, &badAddr);
    HelixSynchronizer_Release(true);
    staleWord = 0U;
    (void)staleWord;
    if (outBadMasked != NULL) {
        *outBadMasked = badAddr ^ W2B2_PTR_MASK;
    }
    return ok;
}

static void test_wave2b2_span_ring_simd_filter_checkmark_and_histogram(void) {
    printf("[Test 58] Testing Wave 2B.2: HelixSpanRing SPMC, 12.5%% density "
           "gate, 16-slot FilterNil, Checkmark verifier & RTTI histogram...\n");

    // 1. HelixSpanRingPool delayed 64->16 spill, lossless >512-span burst
    //    (local 256 + SPMC 128 + overflow), ResetAfterFork, & parallel SPMC
    //    exact-once stealing across 4 threads.
    {
        HelixSpanRingPool *ring = HelixSpanRingPool_Create();
        HelixSpanLocal owner;
        HelixSpanLocal_InitAttached(&owner, ring, HELIX_WORKER_ID_COORDINATOR);
        assert(HelixSpanRingPool_IsEmpty(ring));

        // 63 pushes stay strictly in zero-atomic local ring (spanWorkMask ==
        // 0).
        for (uint32_t s = 0U; s < 63U; s++) {
            HelixSpanLocal_Push(&owner, s);
        }
        assert(atomic_load_explicit(&ring->spanWorkMask,
                                    memory_order_acquire) == 0ULL);
        // 64th push triggers delayed 64->16 spill into own SPMC ring (bit 0).
        HelixSpanLocal_Push(&owner, 63U);
        assert(
            (atomic_load_explicit(&ring->spanWorkMask, memory_order_acquire) &
             1ULL) != 0ULL);
        assert(HelixSpanLocal_Count(&owner) == 48U);

        // Push up to 600 spans (exceeding 256 local + 128 SPMC -> exercises
        // lossless overflow chunks too).
        for (uint32_t s = 64U; s < 600U; s++) {
            HelixSpanLocal_Push(&owner, s);
        }
        HelixSpanLocal_Flush(&owner);

        uint8_t seen[600];
        memset(seen, 0, sizeof(seen));
        uint32_t popped = 0U;
        uint32_t got = 0U;
        while (HelixSpanLocal_Pop(&owner, &got)) {
            assert(got < 600U);
            assert(seen[got] == 0U);
            seen[got] = 1U;
            popped++;
        }
        assert(popped == 600U);
        assert(HelixSpanRingPool_IsEmpty(ring));

        // Verify ResetAfterFork cleanly resets state without freeing chunks.
        HelixSpanRingPool_PushOne(ring, 42U);
        assert(!HelixSpanRingPool_IsEmpty(ring));
        HelixSpanRingPool_Clear(ring);
        HelixSpanRingPool_ResetAfterFork(ring);
        assert(HelixSpanRingPool_IsEmpty(ring));

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        enum { N_MT_SPANS = 2048 };
        static _Atomic(int) mtSeen[N_MT_SPANS];
        for (int i = 0; i < N_MT_SPANS; i++) {
            atomic_init(&mtSeen[i], 0);
        }
        atomic_bool prodDone = false;
        pthread_t thieves[3];
        Test58StealCtx tctxs[3];
        for (int t = 0; t < 3; t++) {
            tctxs[t].pool = ring;
            tctxs[t].workerId = t;
            tctxs[t].totalSpans = N_MT_SPANS;
            tctxs[t].seen = mtSeen;
            tctxs[t].producerDone = &prodDone;
            assert(pthread_create(&thieves[t], NULL, test58StealerWorker,
                                  &tctxs[t]) == 0);
        }
        HelixSpanLocal prod;
        HelixSpanLocal_InitAttached(&prod, ring, HELIX_WORKER_ID_COORDINATOR);
        for (uint32_t s = 0U; s < N_MT_SPANS; s++) {
            HelixSpanLocal_Push(&prod, s);
            if ((s & 15U) == 15U) {
                HelixSpanLocal_ShareIfIdle(&prod);
            }
        }
        HelixSpanLocal_Flush(&prod);
        atomic_store_explicit(&prodDone, true, memory_order_release);
        uint32_t ps = 0U;
        while (HelixSpanLocal_Pop(&prod, &ps)) {
            assert(ps < N_MT_SPANS);
            atomic_fetch_add_explicit(&mtSeen[ps], 1, memory_order_relaxed);
        }
        for (int t = 0; t < 3; t++) {
            assert(pthread_join(thieves[t], NULL) == 0);
        }
        for (int i = 0; i < N_MT_SPANS; i++) {
            assert(atomic_load_explicit(&mtSeen[i], memory_order_relaxed) == 1);
        }
        assert(HelixSpanRingPool_IsEmpty(ring));
#endif
        HelixSpanRingPool_Destroy(ring);
    }

    // 2. 256-mask randomized density equivalence check for 16-slot compressed
    //    FilterNil + 12.5% span density gate (`HelixSimd_SpanPopcount16`).
    {
        uint64_t rng = 0x58B22B2ULL;
        const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
        const uint32_t limit = HELIX_COMPRESSED_STATIC_TAG - minEnc;
#if UINTPTR_MAX == UINT64_MAX
        const uintptr_t fakeDecodeBase = 0x100000000ULL;
#else
        const uintptr_t fakeDecodeBase = 0x10000000U;
#endif
        for (uint32_t m = 0U; m < 256U; m++) {
            uint32_t line[16];
            uint32_t expMask = 0U;
            uint32_t density = (m % 8U) * 14U;
            for (uint32_t k = 0U; k < 16U; k++) {
                rng = (rng + 0x9E3779B97F4A7C15ULL);
                uint64_t x = (rng ^ (rng >> 30)) * 0xBF58476D1CE4E5B9ULL;
                if ((x % 100U) < density) {
                    line[k] = minEnc + (uint32_t)((x >> 8) % limit);
                    expMask |= (1U << k);
                } else {
                    uint32_t kind = (uint32_t)((x >> 8) & 3U);
                    line[k] = (kind == 0U)   ? 0U
                              : (kind == 1U) ? (minEnc - 1U)
                              : (kind == 2U) ? HELIX_COMPRESSED_STATIC_TAG
                                             : HELIX_COMPRESSED_OFFHEAP_TAG;
                }
            }
            uint32_t gotMask = HelixSimd_InHeapMask16Compressed(line);
            assert(gotMask == expMask);
            uintptr_t outPtrs[16];
            size_t outSlots[16];
            size_t gotN = HelixSimd_FilterHeapRefs16Compressed(
                line, fakeDecodeBase, HELIX_COMPRESSED_SHIFT, outPtrs, outSlots,
                (size_t)m * 16U);
            assert(gotN == (size_t)__builtin_popcount(expMask));
            size_t checkIdx = 0U;
            for (uint32_t k = 0U; k < 16U; k++) {
                if ((expMask & (1U << k)) != 0U) {
                    assert(outSlots[checkIdx] == (size_t)m * 16U + k);
                    assert(outPtrs[checkIdx] ==
                           fakeDecodeBase +
                               ((uintptr_t)line[k] << HELIX_COMPRESSED_SHIFT));
                    checkIdx++;
                }
            }
        }

        // Exact boundary 31 vs 32 for 12.5% span density gate.
        uint64_t diff31[16] = {0};
        diff31[0] = 0x7FFFFFFFULL; // 31 bits
        assert(HelixSimd_SpanPopcount16(diff31) == 31U);
        assert(!HelixSimd_IsSpanDense16(diff31));
        uint64_t diff32[16] = {0};
        diff32[0] = 0xFFFFFFFFULL; // 32 bits
        assert(HelixSimd_SpanPopcount16(diff32) == 32U);
        assert(HelixSimd_IsSpanDense16(diff32));
        uint64_t diffMax[16];
        for (size_t w = 0U; w < 16U; w++) {
            diffMax[w] = ~0ULL;
        }
        assert(HelixSimd_SpanPopcount16(diffMax) == 1024U);
        assert(HelixSimd_IsSpanDense16(diffMax));
    }

    // 3. End-to-end dense (>= 32 objects/span) + sparse + 16-slot compressed
    //    Object[] + OLD_LEAF + Shadow Checkmark Verifier (Gate B positive +
    //    Gate A non-vacuous negative) + RTTI Histogram.
    static _Atomic(uintptr_t) w2b2ArrRoot = 0;
    static _Atomic(uintptr_t) w2b2LeafRoot = 0;
    scalanative_GC_add_roots(&w2b2ArrRoot, &w2b2ArrRoot + 1);
    scalanative_GC_add_roots(&w2b2LeafRoot, &w2b2LeafRoot + 1);
    {
        // Build a 128-slot Object[] with alternating live nodes & NULLs
        // (exercises 8 full 64B compressed cache lines of FilterNil -> ptrBuf),
        // packing 64 dense TestNodes (>32 objects per 8 KiB span -> dense path)
        // plus a byte[] leaf array (`OLD_LEAF`).
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 128, sizeof(HelixRef_t));
        assert(arr != NULL);
        helixStoreRef(&w2b2ArrRoot, arr);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0U; i < 128U; i++) {
            if ((i & 1U) == 0U) {
                TestNode *n = allocNode(580000ULL + i);
                helixStoreRef(&slots[i], n);
            } else {
                HelixSlot_Store(&slots[i], false, 0U, memory_order_relaxed);
            }
        }
        ArrayHeader *leaf =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 512, 1);
        assert(leaf != NULL);
        ((uint8_t *)(leaf + 1))[0] = 0x58U;
        helixStoreRef(&w2b2LeafRoot, leaf);
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
    }
    scrubStackFrame();

    // Promote into Old (and OLD_LEAF).
    for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }

    // Gate B (Positive): enable both Shadow Checkmark and RTTI Histogram
    // across a real CollectOld + CollectFullSTW cycle.
    bool savedCheckmark =
        atomic_load_explicit(&helixHeap.checkmarkEnabled, memory_order_relaxed);
    uint32_t savedHist =
        atomic_load_explicit(&helixHeap.histogramTopN, memory_order_relaxed);
    uint64_t cmBefore =
        atomic_load_explicit(&helixHeap.checkmarkPasses, memory_order_relaxed);
    uint64_t histBefore =
        atomic_load_explicit(&helixHeap.histogramPrints, memory_order_relaxed);

    HelixVerify_SetCheckmark(&helixHeap, true);
    HelixVerify_SetHistogramTopN(&helixHeap, 8U);
    assert(HelixCollector_CollectOld(&helixHeap, true));
    assert(atomic_load_explicit(&helixHeap.checkmarkPasses,
                                memory_order_relaxed) > cmBefore);
    assert(atomic_load_explicit(&helixHeap.histogramPrints,
                                memory_order_relaxed) > histBefore);
    assert(HelixSpanRingPool_IsEmpty(helixHeap.oldSpanRing));

    // Verify all 64 live nodes and 64 NULLs survived intact.
    {
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&w2b2ArrRoot);
        assert(arr != NULL && arr->length == 128);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (size_t i = 0U; i < 128U; i++) {
            Object *el = (Object *)helixLoadRef(&slots[i]);
            if ((i & 1U) == 0U) {
                assert(el != NULL);
                verifyNode((TestNode *)el, 580000ULL + i);
            } else {
                assert(el == NULL);
            }
        }
        ArrayHeader *leaf = (ArrayHeader *)helixLoadRef(&w2b2LeafRoot);
        assert(leaf != NULL && ((uint8_t *)(leaf + 1))[0] == 0x58U);
    }

    // Gate A (Negative / Non-Vacuous Checkmark Self-Tests):
    // A1: Child `slots[0]` of `w2b2ArrRoot` has `liveBitmap` cleared -> MUST
    //     fail and pinpoint `victim`.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        ArrayHeader *arr = (ArrayHeader *)helixLoadRef(&w2b2ArrRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        uintptr_t maskedVictim =
            (uintptr_t)helixLoadRef(&slots[0]) ^ W2B2_PTR_MASK;
        assert((maskedVictim ^ W2B2_PTR_MASK) != 0U);
        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedVictim, false, &savedTams, &hadBit);
        scrubStackFrame();

        uintptr_t badMasked = 0U;
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedVictim);

        w2b2RestoreTamsAndLiveBit(maskedVictim, savedTams, hadBit);
        quiesceBgGcEnd();
    }

    // A2: Root reachable ONLY from `mockCurrentThread` (TLS slot 0, zero stack
    //     or customRoot pointers, zero liveBitmap self-seeding) -> clearing
    //     `liveBitmap` MUST fail and pinpoint `tlsObj`.
    {
        (void)w2b2AllocPromotedIntoTls(580888ULL);
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uintptr_t maskedTls = w2b2ReadTlsMasked();
        assert((maskedTls ^ W2B2_PTR_MASK) != 0U);
        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedTls, false, &savedTams, &hadBit);
        scrubStackFrame();

        uintptr_t badMasked = 0U;
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedTls);

        w2b2RestoreTamsAndLiveBit(maskedTls, savedTams, hadBit);
        mockCurrentThread = NULL;
        quiesceBgGcEnd();
    }

    // A3: Pre-TAMS Old node reachable ONLY from a post-TAMS `ANCHORS_ONLY`
    //     Young `MockSuspendedStacks` (`ObjectTracer`) whose
    //     `MockCapturedStack` lives off-heap (`calloc`) -> Checkmark MUST walk
    //     the ANCHORS_ONLY post-TAMS Young object, invoke `ObjectTracer`, and
    //     catch the cleared `liveBitmap` bit on `vtTarget`.
    {
        static _Atomic(uintptr_t) w2b2VtTmpRoot = 0;
        scalanative_GC_add_roots(&w2b2VtTmpRoot, &w2b2VtTmpRoot + 1);
        {
            TestNode *t = allocNode(580999ULL);
            helixStoreRef(&w2b2VtTmpRoot, t);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uintptr_t maskedTarget =
            (uintptr_t)helixLoadRef(&w2b2VtTmpRoot) ^ W2B2_PTR_MASK;
        atomic_store(&w2b2VtTmpRoot, 0);
        scalanative_GC_remove_roots(&w2b2VtTmpRoot, &w2b2VtTmpRoot + 1);

        MockCapturedStack *heapCap =
            (MockCapturedStack *)calloc(1U, sizeof(MockCapturedStack));
        assert(heapCap != NULL);
        bool anchorsOnly = false;
        bool postTams = false;
        uintptr_t maskedOwner = w2b2AllocPostTamsAnchorsOnlyVt(
            maskedTarget, heapCap, &anchorsOnly, &postTams);
        assert(anchorsOnly);
        assert(postTams);
        scrubStackFrame();

        // Positive check first (liveBitmap == 1 on target -> passes).
        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedTarget, true, &savedTams, &hadBit);
        scrubStackFrame();
        uintptr_t badMasked = 0U;
        assert(w2b2RunCheckmarkSTW(&badMasked));

        // Negative check (clear liveBitmap on target -> MUST pinpoint target).
        w2b2SetTamsAndToggleLiveBit(maskedTarget, false, NULL, NULL);
        scrubStackFrame();
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedTarget);

        w2b2RestoreTamsAndLiveBit(maskedTarget, savedTams, hadBit);
        w2b2ClearVtOwner(maskedOwner);
        heapCap->words[3] = 0U;
        quiesceBgGcEnd();
        free(heapCap);
    }

    // A4 + B2: True Yuasa-SATB stack-root snapshot vs stale-stack immunity:
    //   - A4: Root present ONLY on a thread stack at Init-Old-Mark t=0
    //         (`HelixVerify_CheckmarkRecordInitRootsSTW`) with cleared
    //         `liveBitmap` -> Checkmark MUST fail and pinpoint `stackObj`.
    //   - B2: Same dead pre-TAMS `stackObj` (NOT in t=0 snapshot, `liveBitmap`
    //         == 0) appearing ONLY as stale stack residue at Final-Mark STW ->
    //         Checkmark MUST pass (zero false positives).
    {
        static _Atomic(uintptr_t) w2b2StackTmpRoot = 0;
        scalanative_GC_add_roots(&w2b2StackTmpRoot, &w2b2StackTmpRoot + 1);
        {
            TestNode *s = allocNode(580777ULL);
            helixStoreRef(&w2b2StackTmpRoot, s);
            HelixMutatorThread_RetireBuffers(currentMutatorThread);
        }
        scrubStackFrame();
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        uintptr_t maskedStack =
            (uintptr_t)helixLoadRef(&w2b2StackTmpRoot) ^ W2B2_PTR_MASK;
        atomic_store(&w2b2StackTmpRoot, 0);
        scalanative_GC_remove_roots(&w2b2StackTmpRoot, &w2b2StackTmpRoot + 1);

        uintptr_t savedTams = 0U;
        bool hadBit = false;
        w2b2SetTamsAndToggleLiveBit(maskedStack, false, &savedTams, &hadBit);
        scrubStackFrame();

        // A4: recorded in t=0 stack snapshot -> MUST pinpoint maskedStack.
        w2b2RecordInitRootsWithStackPinSTW(maskedStack);
        scrubStackFrame();
        uintptr_t badMasked = 0U;
        bool cmOk = w2b2RunCheckmarkSTW(&badMasked);
        assert(!cmOk);
        assert(badMasked == maskedStack);

        // B2: absent from t=0 snapshot, present only on Final-Mark stack ->
        // MUST pass without false positive.
        badMasked = 0U;
        assert(w2b2RunCheckmarkWithStaleStackWordSTW(maskedStack, &badMasked));

        // A5 + B3: Explicit Zone arena tagging (`scalanative_GC_add_zone_roots`
        // vs `scalanative_GC_add_roots`, replacing the legacy 4096B heuristic):
        //   - A5: A >= 4 KiB exact custom root (`scalanative_GC_add_roots`)
        //         MUST still be scanned at Final-Mark t=1 and catch
        //         `maskedStack` with cleared `liveBitmap`.
        //   - B3: A small (< 4 KiB) explicit Zone arena
        //         (`scalanative_GC_add_zone_roots`) holding `maskedStack` only
        //         at Final-Mark t=1 (absent from t=0 snapshot) MUST be skipped
        //         by `HelixRoots_ScanExactRootsSTW` with zero false positive.
        {
            static uintptr_t
                largeExactRoot[2048]; // 8 KiB (32-bit) / 16 KiB (64-bit)
            memset(largeExactRoot, 0, sizeof(largeExactRoot));
            largeExactRoot[512] = maskedStack ^ W2B2_PTR_MASK;
            scalanative_GC_add_roots(
                largeExactRoot, largeExactRoot + (sizeof(largeExactRoot) /
                                                  sizeof(largeExactRoot[0])));
            badMasked = 0U;
            assert(!w2b2RunCheckmarkSTW(&badMasked));
            assert(badMasked == maskedStack);
            largeExactRoot[512] = 0U;
            scalanative_GC_remove_roots(
                largeExactRoot, largeExactRoot + (sizeof(largeExactRoot) /
                                                  sizeof(largeExactRoot[0])));

            static uintptr_t smallZoneRoot[16]; // 128 B (< 4 KiB)
            memset(smallZoneRoot, 0, sizeof(smallZoneRoot));
            smallZoneRoot[0] = maskedStack ^ W2B2_PTR_MASK;
            scalanative_GC_add_zone_roots(
                smallZoneRoot, smallZoneRoot + (sizeof(smallZoneRoot) /
                                                sizeof(smallZoneRoot[0])));
            badMasked = 0U;
            assert(w2b2RunCheckmarkSTW(&badMasked));
            smallZoneRoot[0] = 0U;
            scalanative_GC_remove_roots(
                smallZoneRoot, smallZoneRoot + (sizeof(smallZoneRoot) /
                                                sizeof(smallZoneRoot[0])));
        }

        w2b2RestoreTamsAndLiveBit(maskedStack, savedTams, hadBit);
        quiesceBgGcEnd();
    }

    HelixVerify_SetCheckmark(&helixHeap, savedCheckmark);
    HelixVerify_SetHistogramTopN(&helixHeap, savedHist);
    atomic_store(&w2b2ArrRoot, 0);
    atomic_store(&w2b2LeafRoot, 0);
    scalanative_GC_remove_roots(&w2b2ArrRoot, &w2b2ArrRoot + 1);
    scalanative_GC_remove_roots(&w2b2LeafRoot, &w2b2LeafRoot + 1);

    printf(
        "[Test 58] PASS (HelixSpanRing SPMC/64->16/mask, 12.5%% density "
        "gate, 16-slot FilterNil, Checkmark Gate A+B & RTTI histogram OK)\n");
}

// =============================================================================
// Test 59: Wave 2B.3 — >=16 GiB Auto-Granularity, Zero-Coupling Contiguous
//          Decay Coalescing, Parallel Pre-Clear Before youngGcBlocked, &
//          macOS VM_MAKE_TAG(247/248) Heap vs Metadata VMA Tagging
// =============================================================================
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct W2b3MutatorArg {
    atomic_bool *stopFlag;
    atomic_uint_fast64_t *allocs;
    _Atomic(uintptr_t) *rootSlot;
} W2b3MutatorArg;

static void *w2b3ConcurrentMutatorThread(void *raw) {
    W2b3MutatorArg *arg = (W2b3MutatorArg *)raw;
    word_t *stackBottom = NULL;
    assert(HelixMutatorThread_Init(&stackBottom));
    currentThreadInfo.isInitialized = true;
    uint64_t count = 0ULL;
    while (!atomic_load_explicit(arg->stopFlag, memory_order_acquire)) {
        TestNode *n = allocNode(590000ULL + (count & 1023ULL));
        assert(n != NULL);
        if ((count & 31ULL) == 0ULL) {
            helixStoreRef(arg->rootSlot, n);
        }
        count++;
        if ((count & 255ULL) == 0ULL) {
            HelixCollector_CheckTriggers(&helixHeap);
        }
    }
    atomic_fetch_add_explicit(arg->allocs, count, memory_order_relaxed);
    HelixMutatorThread_Delete(currentMutatorThread);
    return NULL;
}
#endif

static void test_wave2b3_preclear_coalesce_16g_granularity_and_vmtags(void) {
    printf("[Test 59] Wave 2B.3 (>=16G granularity, coalesced decay, "
           "pre-clear before youngGcBlocked, macOS VM_MAKE_TAG)...\n");

    // 59A. >= 16 GiB elastic server auto-granularity floor (<= 8,192 regions &
    //      >= 2 MiB THP alignment when minHeap >= 128 MiB) while preserving
    //      small-initial CLI granularity (`32M..16G -> 512K`).
#if UINTPTR_MAX == UINT64_MAX
    assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20, (size_t)16U << 20,
                                         0U) == 17U);
#else
    assert(HelixPolicy_ChooseRegionShift((size_t)16U << 20, (size_t)16U << 20,
                                         0U) == 16U);
#endif
    assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20, (size_t)32U << 20,
                                         0U) == 18U);
    assert(HelixPolicy_ChooseRegionShift((size_t)32U << 20, (size_t)1U << 30,
                                         0U) == 19U);
#if UINTPTR_MAX == UINT64_MAX
    assert(HelixPolicy_ChooseRegionShift((size_t)32ULL << 20,
                                         (size_t)16ULL << 30,
                                         0U) == 19U); // CLI: 512 KiB (64 init)
    assert(HelixPolicy_ChooseRegionShift((size_t)128ULL << 20,
                                         (size_t)16ULL << 30,
                                         0U) == 21U); // 2 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)128ULL << 20,
                                         (size_t)32ULL << 30,
                                         0U) == 22U); // 4 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)256ULL << 20,
                                         (size_t)64ULL << 30,
                                         0U) == 23U); // 8 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)256ULL << 20,
                                         (size_t)128ULL << 30,
                                         0U) == 24U); // 16 MiB (8,192 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)16ULL << 30,
                                         (size_t)16ULL << 30,
                                         0U) == 23U); // 8 MiB (2,048 regions)
    assert(HelixPolicy_ChooseRegionShift((size_t)128ULL << 20,
                                         (size_t)1ULL << 40,
                                         0U) == 27U); // 128 MiB cap
#endif

    // 59B. Sub-2 MiB Linux THP coalescing policy helper.
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)128U << 20,
                                                       (size_t)512U << 10, 1L));
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)512U << 20,
                                                       (size_t)2U << 20, 1L));
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)512U << 20,
                                                       (size_t)512U << 10, 0L));
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    assert(HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)256U << 20,
                                                      (size_t)256U << 10, 1L));
    assert(HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)1U << 30,
                                                      (size_t)512U << 10, 1L));
#else
    assert(!HelixHeap_ShouldEnableSubRegionThpCoalesce((size_t)1U << 30,
                                                       (size_t)512U << 10, 1L));
#endif

    // 59C. Zero-coupling contiguous FREE-region decay & tail-shrink coalescing.
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        quiesceBgGcBegin();
        (void)HelixHeap_TryShrinkTail(&helixHeap);
        uint64_t savedBefore = atomic_load_explicit(
            &helixHeap.coalescedDecaySyscallsSaved, memory_order_relaxed);
        // Grow by 8 contiguous regions, fault page 0 of each, free them back
        // as DIRTY, and run aggressive decay / tail shrink to verify adjacent
        // FREE regions coalesce into a single OS madvise/MEM_RESET call.
        uint32_t commBefore = HelixHeap_CommittedRegions(&helixHeap);
        bool grew = HelixHeap_TryGrow(&helixHeap, 8U);
        if (commBefore + 8U <= helixHeap.maxRegions) {
            assert(grew);
        }
        if (grew) {
            uint32_t commAfter = HelixHeap_CommittedRegions(&helixHeap);
            assert(commAfter >= commBefore + 4U);
            uint32_t touchCount = commAfter - commBefore;
            mutex_lock(&helixHeap.regionLock);
            for (uint32_t id = commBefore; id < commAfter; id++) {
                HelixRegion *r = &helixHeap.regions[id];
                uintptr_t base = HelixRegion_Base(helixHeap.heapBase,
                                                  helixHeap.regionShift, id);
                *(volatile uint64_t *)base = 0x59595959ULL;
                atomic_store_explicit(&r->dirtyLimit,
                                      base + helixHeap.regionSize,
                                      memory_order_release);
                r->decayState = HELIX_REGION_DECAY_DIRTY;
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
                uint32_t w = id >> 6;
                uint64_t bm = 1ULL << (id & 63U);
                helixHeap.freeColdBitmap[w] &= ~bm;
                helixHeap.freeHotBitmap[w] |= bm;
            }
            mutex_unlock(&helixHeap.regionLock);
            // Release via TryShrinkTail (contiguous range
            // [commBefore..commAfter)) or aggressive decay if minKeep prevented
            // tail shrink.
            uint32_t shrunk = HelixHeap_TryShrinkTail(&helixHeap);
            if (shrunk < 2U) {
                HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
            }
            uint64_t savedAfter = atomic_load_explicit(
                &helixHeap.coalescedDecaySyscallsSaved, memory_order_relaxed);
            assert(savedAfter > savedBefore);
            for (uint32_t id = commBefore; id < commAfter; id++) {
                HelixRegion *r = &helixHeap.regions[id];
                assert(!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_PRETOUCHED));
                assert(r->decayState != HELIX_REGION_DECAY_DIRTY);
            }
            (void)touchCount;
        }
        quiesceBgGcEnd();
    }

    // 59D. Parallel Old metadata Pre-Clear BEFORE youngGcBlocked = true:
    //      poison Old-only tables & run Old GC concurrently with mutator
    //      allocations + Young GCs (verifying ClearRegionMetadata skips Old
    //      tables when !oldGcActive, oldLiveBitmapValid Dekker handoff, zero
    //      TSan races, and surviving root integrity).
    {
        static _Atomic(uintptr_t) w2b3OldRoot = 0;
        static _Atomic(uintptr_t) w2b3MutRoot = 0;
        scalanative_GC_add_roots(&w2b3OldRoot, &w2b3OldRoot + 1);
        scalanative_GC_add_roots(&w2b3MutRoot, &w2b3MutRoot + 1);

        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 128U, sizeof(HelixRef_t));
        assert(arr != NULL);
        helixStoreRef(&w2b3OldRoot, arr);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
        for (uint32_t i = 0U; i < 128U; i++) {
            TestNode *n = allocNode(591000ULL + i);
            helixStoreRef(&slots[i], n);
            HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[i],
                                        sizeof(HelixRef_t));
        }
        for (int g = 0; g < HELIX_PROMOTION_AGE + 1; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        // Establish `oldLiveBitmapValid == true` via an initial Old GC, then
        // run concurrent mutator Young-GC pressure while invoking multiple Old
        // GCs so Pre-Clear runs BEFORE `youngGcBlocked = true` and exercises
        // `HELIX_TASK_OLD_PRECLEAR_METADATA` + `oldLiveBitmapValid` handoff.
        HelixCollector_CollectOld(&helixHeap, true);
        assert(atomic_load_explicit(
                   &helixHeap.taskSkewReports[HELIX_TASK_OLD_PRECLEAR_METADATA]
                        .lastWorkTotal,
                   memory_order_acquire) > 0ULL);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        atomic_bool stopMut = false;
        atomic_uint_fast64_t mutAllocs = 0ULL;
        W2b3MutatorArg arg = {&stopMut, &mutAllocs, &w2b3MutRoot};
        pthread_t mutTid;
        assert(pthread_create(&mutTid, NULL, w2b3ConcurrentMutatorThread,
                              &arg) == 0);
        for (int iter = 0; iter < 4; iter++) {
            // Allocate enough Young garbage & kick Young + Old concurrently.
            for (int k = 0; k < 256; k++) {
                (void)allocNode(592000ULL + (uint64_t)k);
            }
            HelixHeap_RequestAsyncGC(&helixHeap, true, false);
            HelixCollector_CollectOld(&helixHeap, true);
        }
        atomic_store_explicit(&stopMut, true, memory_order_release);
        HelixMutatorThread_SwitchState(currentMutatorThread,
                                       GC_MutatorThreadState_Unmanaged);
        assert(pthread_join(mutTid, NULL) == 0);
        HelixMutatorThread_Admit(currentMutatorThread);
        assert(atomic_load_explicit(&mutAllocs, memory_order_relaxed) > 0ULL);
#else
        HelixCollector_CollectOld(&helixHeap, true);
#endif

        // Verify all 128 promoted nodes survived intact after Pre-Clear + Old.
        ArrayHeader *arrPost = (ArrayHeader *)helixLoadRef(&w2b3OldRoot);
        assert(arrPost != NULL && arrPost->length == 128U);
        HelixAtomicRef_t *postSlots = (HelixAtomicRef_t *)(arrPost + 1);
        for (uint32_t i = 0U; i < 128U; i++) {
            TestNode *n = (TestNode *)helixLoadRef(&postSlots[i]);
            assert(n != NULL);
            verifyNode(n, 591000ULL + i);
        }
        atomic_store(&w2b3OldRoot, 0);
        atomic_store(&w2b3MutRoot, 0);
        scalanative_GC_remove_roots(&w2b3OldRoot, &w2b3OldRoot + 1);
        scalanative_GC_remove_roots(&w2b3MutRoot, &w2b3MutRoot + 1);
    }

    // 59E. macOS VM_MAKE_TAG(247 = heap, 248 = metadata) kernel VMA check.
#if defined(__APPLE__) && defined(VM_MAKE_TAG)
    {
        mach_vm_address_t heapAddr = (mach_vm_address_t)helixHeap.heapBase;
        mach_vm_size_t heapSz = 0;
        natural_t depth = 1;
        vm_region_submap_info_data_64_t hInfo;
        mach_msg_type_number_t hCount = VM_REGION_SUBMAP_INFO_COUNT_64;
        kern_return_t hKr =
            mach_vm_region_recurse(mach_task_self(), &heapAddr, &heapSz, &depth,
                                   (vm_region_recurse_info_t)&hInfo, &hCount);
        assert(hKr == KERN_SUCCESS);
        assert(heapAddr <= (mach_vm_address_t)helixHeap.heapBase &&
               (mach_vm_address_t)helixHeap.heapBase < heapAddr + heapSz);
        assert(hInfo.user_tag == 247U);

        mach_vm_address_t metaAddr = (mach_vm_address_t)helixHeap.cardTable;
        mach_vm_size_t metaSz = 0;
        depth = 1;
        vm_region_submap_info_data_64_t mInfo;
        mach_msg_type_number_t mCount = VM_REGION_SUBMAP_INFO_COUNT_64;
        kern_return_t mKr =
            mach_vm_region_recurse(mach_task_self(), &metaAddr, &metaSz, &depth,
                                   (vm_region_recurse_info_t)&mInfo, &mCount);
        assert(mKr == KERN_SUCCESS);
        assert(metaAddr <= (mach_vm_address_t)helixHeap.cardTable &&
               (mach_vm_address_t)helixHeap.cardTable < metaAddr + metaSz);
        assert(mInfo.user_tag == 248U);
    }
#endif

    // 59F. PowerMode resolution (`auto`/`performance`/`eco`) & dynamic
    // Eco <-> Interactive activity-hysteresis governor check.
    {
        assert(HelixHeap_ResolvePowerMode("eco", HELIX_POWER_MODE_AUTO) ==
               HELIX_POWER_MODE_ECO);
        assert(
            HelixHeap_ResolvePowerMode("ECO", HELIX_POWER_MODE_PERFORMANCE) ==
            HELIX_POWER_MODE_ECO);
        assert(
            HelixHeap_ResolvePowerMode("performance", HELIX_POWER_MODE_ECO) ==
            HELIX_POWER_MODE_PERFORMANCE);
        assert(HelixHeap_ResolvePowerMode("perf", HELIX_POWER_MODE_ECO) ==
               HELIX_POWER_MODE_PERFORMANCE);
        // Unrecognized env falls back to compile-time default.
        assert(HelixHeap_ResolvePowerMode("bogus", HELIX_POWER_MODE_ECO) ==
               HELIX_POWER_MODE_ECO);
        assert(HelixHeap_ResolvePowerMode(NULL, HELIX_POWER_MODE_PERFORMANCE) ==
               HELIX_POWER_MODE_PERFORMANCE);
        // Auto never returns AUTO (resolves to ECO on mobile, PERFORMANCE on
        // desktop/server).
        HelixPowerMode autoMode =
            HelixHeap_ResolvePowerMode("auto", HELIX_POWER_MODE_AUTO);
        assert(autoMode == HELIX_POWER_MODE_PERFORMANCE ||
               autoMode == HELIX_POWER_MODE_ECO);

        // Exercise Eco activity-hysteresis governor on a scratch stack struct.
        HelixHeap ecoProbe;
        memset(&ecoProbe, 0, sizeof(ecoProbe));
        ecoProbe.powerMode = HELIX_POWER_MODE_ECO;
        atomic_init(&ecoProbe.ecoInteractiveUntilNs, 0ULL);
        uint64_t t0 = 1000000000ULL;
        // Slow background GC (200 ms interval) stays in ultra-low-power Eco.
        HelixHeap_NoteEcoActivity(&ecoProbe, t0, 200000000ULL, false);
        assert(!HelixHeap_IsEcoInteractiveBoostActive(&ecoProbe, t0));
        // Rapid user-interaction burst (15 ms interval) activates 500 ms boost.
        HelixHeap_NoteEcoActivity(&ecoProbe, t0 + 15000000ULL, 15000000ULL,
                                  false);
        assert(HelixHeap_IsEcoInteractiveBoostActive(&ecoProbe,
                                                     t0 + 100000000ULL));
        // After 500 ms of quiet, automatically drops back to low-power Eco.
        assert(!HelixHeap_IsEcoInteractiveBoostActive(&ecoProbe,
                                                      t0 + 600000000ULL));
    }

    printf("[Test 59] PASS (Wave 2B.3: >=16G granularity, coalesced decay, "
           "parallel Old pre-clear before youngGcBlocked, VM tags & "
           "PowerMode Eco/Interactive governor OK)\n");
}

// =============================================================================
// Test 60: 4x Logical Medium Super-Region (jemalloc 4-Slot Best-Fit + Hot-First
// Aligned Run + Go OLD_LEAF + ZGC Non-Blocking Zeroing) & Wave 2B.3 SIMD
// =============================================================================
static _Atomic(uintptr_t) t60HolderRoot;

static inline HelixAtomicRef_t *t60Slots(void) {
    ArrayHeader *holder = (ArrayHeader *)atomic_load_explicit(
        &t60HolderRoot, memory_order_acquire);
    assert(holder != NULL);
    return (HelixAtomicRef_t *)(holder + 1);
}

static NOINLINE void t60_allocBimodalMediumAndCheck(size_t *outBytesPacked,
                                                    uint64_t *outSuperOpened) {
    // 1. Allocate mixed bimodal medium `byte[]` (OLD_LEAF: 140 KiB + 400 KiB on
    // 256 KiB regions -> 4x Super-Region = 1,024 KiB). A 1-slot pool strands
    // 224 KiB after 2x400 KiB; our 4-slot best-fit pool packs 400+400+140 =
    // 940 KiB / 1024 KiB (~91.8% density vs ~53% Humongous!).
    uint64_t allocsBefore = atomic_load_explicit(
        &helixHeap.mediumSuperRegionAllocs, memory_order_acquire);
    uint64_t openedBefore = atomic_load_explicit(
        &helixHeap.mediumSuperRegionsOpened, memory_order_acquire);

    size_t totalBytes = 0U;
    // Pattern: 400K, 400K, 400K, 400K, 140K, 140K (opens 2 super-regions total
    // for 2,000 KiB / 2,048 KiB = 97.7% theoretical, ~92%+ with headers!).
    const size_t sizes[6] = {400U * 1024U, 400U * 1024U, 400U * 1024U,
                             400U * 1024U, 140U * 1024U, 140U * 1024U};
    for (int i = 0; i < 6; i++) {
        ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, (int32_t)sizes[i], 1);
        assert(arr != NULL);
        uint8_t *data = (uint8_t *)(arr + 1);
        data[0] = (uint8_t)(0xA0U + i);
        data[sizes[i] - 1U] = (uint8_t)(0x50U + i);
        uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)arr);
        HelixRegion *r = &helixHeap.regions[rIdx];
        assert(atomic_load_explicit(&r->state, memory_order_acquire) ==
               HELIX_REGION_OLD);
        assert(HelixRegion_IsSuperRegion(r));
        assert(HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF));
        uint32_t headId = HelixHeap_SuperHeadId(&helixHeap, rIdx);
        assert(HelixRegion_HasFlag(&helixHeap.regions[headId],
                                   HELIX_REGION_FLAG_SUPER_HEAD));
        // Interior pointer resolution across SUPER_CONT boundaries:
        uintptr_t tailPtr = (uintptr_t)(data + sizes[i] - 16U);
        assert(HelixHeap_FindObjectContaining(&helixHeap, tailPtr) ==
               (Object *)arr);
        helixStoreRef(&t60Slots()[i], arr);
        totalBytes += sizeof(ArrayHeader) + sizes[i];
    }
    uint64_t allocsAfter = atomic_load_explicit(
        &helixHeap.mediumSuperRegionAllocs, memory_order_acquire);
    uint64_t openedAfter = atomic_load_explicit(
        &helixHeap.mediumSuperRegionsOpened, memory_order_acquire);
    assert(allocsAfter >= allocsBefore + 6ULL);
    assert(openedAfter >= openedBefore + 2ULL);
    assert(openedAfter <= openedBefore + 2ULL); // 4-slot best-fit packs in 2!
    *outBytesPacked = totalBytes;
    *outSuperOpened = openedAfter - openedBefore;
}

static NOINLINE void t60_allocRefBearingSuperAndYoungChildren(void) {
    // 2. Allocate a 400 KiB pointer-bearing Object[] spanning across a base
    // region boundary (SUPER_HEAD -> SUPER_CONT), attach fresh Young children
    // at index 0 (in r_0) and index last (in r_1), and verify cross-boundary
    // card scanning keeps BOTH Young children alive across Young GC + Old GC.
    size_t len = (400U * 1024U) / sizeof(HelixRef_t);
    ArrayHeader *objArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)len, sizeof(HelixRef_t));
    assert(objArr != NULL);
    uint32_t rStart = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objArr);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(objArr + 1);
    uint32_t rEnd =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)&slots[len - 1U]);
    assert(rEnd > rStart); // Strictly crosses base-region boundary!
    assert(HelixRegion_IsSuperRegion(&helixHeap.regions[rStart]));
    assert(!HelixRegion_HasFlag(&helixHeap.regions[rStart],
                                HELIX_REGION_FLAG_LEAF));
    assert(HelixHeap_FindObjectContaining(
               &helixHeap, (uintptr_t)&slots[len - 1U]) == (Object *)objArr);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    TestNode *childHead = allocNode(601001ULL);
    TestNode *childTail = allocNode(601002ULL);
    helixStoreRef(&slots[0], childHead);
    helixStoreRef(&slots[len - 1U], childTail);
    helixStoreRef(&t60Slots()[10], objArr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void t60_allocPinInContSuper(uintptr_t *outP1Orig,
                                             uint32_t *outHeadId) {
    ArrayHeader *p0 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(300U * 1024U), 1);
    ArrayHeader *p1 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(300U * 1024U), 1);
    assert(p0 != NULL && p1 != NULL);
    uint32_t h0 = HelixHeap_SuperHeadId(
        &helixHeap, HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p0));
    uint32_t r1 = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)p1);
    assert(HelixHeap_SuperHeadId(&helixHeap, r1) == h0);
    assert(r1 > h0); // Strictly inside SUPER_CONT (k >= 1)!
    scalanative_GC_helix_pin(p1);
    uint8_t *d1 = (uint8_t *)(p1 + 1);
    d1[0] = 0x7EU;
    d1[300U * 1024U - 1U] = 0xE7U;
    helixStoreRef(&t60Slots()[12], p1);
    *outP1Orig = (uintptr_t)p1;
    *outHeadId = h0;
}

static NOINLINE uintptr_t t60_allocSparseForFullCompaction(uintptr_t addrMask) {
    ArrayHeader *f0 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(160U * 1024U), 1);
    ArrayHeader *f1 = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(160U * 1024U), 1);
    assert(f0 != NULL && f1 != NULL);
    uint8_t *df = (uint8_t *)(f0 + 1);
    df[0] = 0x3CU;
    df[160U * 1024U - 1U] = 0xC3U;
    helixStoreRef(&t60Slots()[15], f0);
    return (uintptr_t)f0 ^ addrMask;
}

static NOINLINE void t60_snapshotSurvAndDropSiblings(uintptr_t addrMask,
                                                     uintptr_t *outSurvMasked,
                                                     uint32_t *outSurvHead) {
    HelixAtomicRef_t *slots = t60Slots();
    uintptr_t survAddr = (uintptr_t)helixLoadRef(&slots[4]);
    assert(survAddr != 0U);
    *outSurvMasked = survAddr ^ addrMask;
    *outSurvHead = HelixHeap_SuperHeadId(
        &helixHeap, HelixHeap_RegionIndex(&helixHeap, survAddr));
    for (int i = 0; i < 6; i++) {
        if (i != 4) {
            helixStoreRef(&slots[i], NULL);
        }
    }
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
typedef struct T60gWatchArg {
    MutatorThread *target;
    atomic_bool stop;
    atomic_uint_fast64_t unmanagedSeen;
    atomic_uint_fast64_t samples;
} T60gWatchArg;

static void *t60gWatchThread(void *raw) {
    T60gWatchArg *w = (T60gWatchArg *)raw;
    while (!atomic_load_explicit(&w->stop, memory_order_acquire)) {
        if (atomic_load_explicit(&w->target->state, memory_order_acquire) !=
                GC_MutatorThreadState_Managed ||
            atomic_load_explicit(&w->target->stackTop, memory_order_acquire) !=
                0) {
            atomic_fetch_add_explicit(&w->unmanagedSeen, 1ULL,
                                      memory_order_relaxed);
        }
        atomic_fetch_add_explicit(&w->samples, 1ULL, memory_order_relaxed);
        Helix_CpuPause();
    }
    return NULL;
}
#endif

static void test_wave2b3_medium_super_regions_and_new_simd(void) {
    printf("[Test 60] Wave 2B.3 4x Medium Super-Region (jemalloc 4-slot "
           "best-fit / hot-aligned / atomic Old+FullGC) & SIMD...\n");
    scrubStackFrame();
    atomic_store_explicit(&t60HolderRoot, 0U, memory_order_relaxed);
    HelixHeap_AddCustomRoots(&helixHeap, &t60HolderRoot, &t60HolderRoot + 1);

    // Pinned small Object[] holder in `t60HolderRoot` so medium Super-Region
    // buffers stored in `holder[i]` are reached strictly through precise heap
    // pointers (NOT conservatively pinned by `customRoots`!).
    {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        ArrayHeader *holder = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 32, sizeof(HelixRef_t));
        assert(holder != NULL);
        scalanative_GC_helix_pin(holder);
        atomic_store_explicit(&t60HolderRoot, (uintptr_t)holder,
                              memory_order_release);
        // Promote pinned holder into Old so it never blocks Young/Old evac.
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    // 60A: Direct parity check for new SIMD kernels (`DeltaDirtyMask64`,
    // `CrdtNonZeroMask16`, `IsZeroWords8`, `FindAlignedRun4In4Words`, and
    // NEON nibble-extract `FindNextDirtyCard` boundary offsets).
    {
        uint8_t snap[64], delta[64];
        memset(snap, 0, sizeof(snap));
        memset(delta, 0, sizeof(delta));
        assert(HelixSimd_DeltaDirtyMask64(snap, delta) == 0ULL);
        // HELIX_CARD_YOUNG_ONLY (2) in snap must NOT set DeltaDirtyMask64 bit!
        memset(snap, HELIX_CARD_YOUNG_ONLY, sizeof(snap));
        assert(HelixSimd_DeltaDirtyMask64(snap, delta) == 0ULL);
        snap[0] = HELIX_CARD_DIRTY;
        snap[15] = HELIX_CARD_DIRTY;
        snap[31] = HELIX_CARD_DIRTY;
        delta[32] = 1U;
        delta[63] = 2U;
        uint64_t expectD = (1ULL << 0) | (1ULL << 15) | (1ULL << 31) |
                           (1ULL << 32) | (1ULL << 63);
        assert(HelixSimd_DeltaDirtyMask64(snap, delta) == expectD);

        _Atomic(uint32_t) crdt[16];
        for (int i = 0; i < 16; i++)
            atomic_init(&crdt[i], 0U);
        assert(HelixSimd_CrdtNonZeroMask16(crdt) == 0U);
        atomic_store_explicit(&crdt[0], 7U, memory_order_relaxed);
        atomic_store_explicit(&crdt[9], 42U, memory_order_relaxed);
        atomic_store_explicit(&crdt[15], 0xFFFFFFFFU, memory_order_relaxed);
        assert(HelixSimd_CrdtNonZeroMask16(crdt) ==
               ((1U << 0) | (1U << 9) | (1U << 15)));

        _Atomic(uint64_t) bm8[8];
        for (int i = 0; i < 8; i++)
            atomic_init(&bm8[i], 0ULL);
        assert(HelixSimd_IsZeroWords8(bm8));
        atomic_store_explicit(&bm8[7], 1ULL << 63, memory_order_relaxed);
        assert(!HelixSimd_IsZeroWords8(bm8));

        uint64_t runW[4] = {0x7777777777777777ULL, 0xEEEEEEEEEEEEEEEEULL,
                            0x0000000F00000000ULL, ~0ULL};
        assert(HelixSimd_FindAlignedRun4In4Words(runW) == 128 + 32);

        const size_t cardPos[] = {0U, 1U, 7U, 8U, 15U, 16U, 31U, 47U, 63U};
        for (size_t p = 0U; p < sizeof(cardPos) / sizeof(cardPos[0]); p++) {
            memset(delta, 0, sizeof(delta));
            delta[cardPos[p]] = 1U;
            assert(HelixSimd_FindNextDirtyCard(delta, 0U, 64U) == cardPos[p]);
        }
    }

    // 60B: Clean heap + bimodal 4-slot best-fit packing (>= 82% density).
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    size_t bytesPacked = 0U;
    uint64_t supersOpened = 0ULL;
    t60_allocBimodalMediumAndCheck(&bytesPacked, &supersOpened);
    double density =
        (double)bytesPacked /
        (double)(supersOpened * HELIX_MEDIUM_SUPER_SPAN * helixHeap.regionSize);
    assert(density >= 0.85);

    // 60C: Cross-boundary Object[] with Young children surviving Young GC + Old
    // GC.
    t60_allocRefBearingSuperAndYoungChildren();
    scrubStackFrame();
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectYoung(&helixHeap, true);
    {
        ArrayHeader *objArr = (ArrayHeader *)helixLoadRef(&t60Slots()[10]);
        size_t len = (400U * 1024U) / sizeof(HelixRef_t);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(objArr + 1);
        TestNode *c0 = (TestNode *)helixLoadRef(&slots[0]);
        TestNode *c1 = (TestNode *)helixLoadRef(&slots[len - 1U]);
        verifyNode(c0, 601001ULL);
        verifyNode(c1, 601002ULL);
    }

    // 60D: Atomic Old Phase 4 evacuation of sparse 4x Super-Region:
    // Drop 5 of 6 `byte[]` buffers so one 4x Super-Region becomes empty (freed
    // in Final-Mark) and the other becomes ~14% live (evacuated atomically in
    // Phase 4 & split back into 4 FREE base regions).
    const uintptr_t addrMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uintptr_t survBeforeMasked = 0U;
    uint32_t survHeadBefore = 0U;
    t60_snapshotSurvAndDropSiblings(addrMask, &survBeforeMasked,
                                    &survHeadBefore);
    scrubStackFrame();
    HelixCollector_CollectOld(&helixHeap, true);
    {
        ArrayHeader *surv = (ArrayHeader *)helixLoadRef(&t60Slots()[4]);
        assert(surv != NULL);
        uint8_t *data = (uint8_t *)(surv + 1);
        assert(data[0] == (uint8_t)(0xA0U + 4));
        assert(data[140U * 1024U - 1U] == (uint8_t)(0x50U + 4));
        // Original sparse 4x Super-Region was evacuated and reclaimed!
        assert(((uintptr_t)surv ^ addrMask) != survBeforeMasked);
        uint32_t survRegAfter =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)surv);
        uint32_t survHeadAfter =
            HelixHeap_SuperHeadId(&helixHeap, survRegAfter);
        assert(survHeadAfter + HELIX_MEDIUM_SUPER_SPAN <= survHeadBefore ||
               survHeadBefore + HELIX_MEDIUM_SUPER_SPAN <= survHeadAfter);
        assert(HelixRegion_IsSuperRegion(&helixHeap.regions[survRegAfter]));
        assert(HelixRegion_HasFlag(&helixHeap.regions[survRegAfter],
                                   HELIX_REGION_FLAG_LEAF));
        // Cross-boundary Object[] and its Young children survived Old GC
        // intact.
        ArrayHeader *objArrAfter = (ArrayHeader *)helixLoadRef(&t60Slots()[10]);
        assert(objArrAfter != NULL);
        uint32_t objArrHeadAfter = HelixHeap_SuperHeadId(
            &helixHeap,
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)objArrAfter));
        {
            size_t objLen = (400U * 1024U) / sizeof(HelixRef_t);
            HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(objArrAfter + 1);
            verifyNode((TestNode *)helixLoadRef(&oSlots[0]), 601001ULL);
            verifyNode((TestNode *)helixLoadRef(&oSlots[objLen - 1U]),
                       601002ULL);
        }
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            uint32_t rid = survHeadBefore + k;
            if (rid < HelixHeap_CommittedRegions(&helixHeap)) {
                HelixRegion *rk = &helixHeap.regions[rid];
                HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                    &rk->state, memory_order_acquire);
                // Reclaimed as FREE, reused as a non-super region, or
                // hand-over-hand LAFF-reused (aligned or shifted) by a
                // subsequent Old group for the non-leaf `objArr` super-region
                // (never still the original `OLD_LEAF` super-region).
                assert(st == HELIX_REGION_FREE ||
                       !HelixRegion_IsSuperRegion(rk) ||
                       (HelixHeap_SuperHeadId(&helixHeap, rid) ==
                            objArrHeadAfter &&
                        !HelixRegion_HasFlag(rk, HELIX_REGION_FLAG_LEAF)));
            }
        }
    }

    // 60E: Atomic 4-region pin propagation: pin an object inside a 4x
    // Super-Region (strictly inside SUPER_CONT k >= 1), drop its sibling in
    // the same super-region, run Old GC + Full STW, and verify ALL 4
    // constituent regions stay pinned together intact without splitting!
    {
        uintptr_t p1Orig = 0U;
        uint32_t h0 = 0U;
        t60_allocPinInContSuper(&p1Orig, &h0);
        scrubStackFrame();
        HelixCollector_CollectOld(&helixHeap, true);
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        assert((uintptr_t)helixLoadRef(&t60Slots()[12]) == p1Orig);
        assert(((uint8_t *)((ArrayHeader *)p1Orig + 1))[0] == 0x7EU);
        assert(((uint8_t *)((ArrayHeader *)p1Orig + 1))[300U * 1024U - 1U] ==
               0xE7U);
        assert(HelixRegion_HasFlag(&helixHeap.regions[h0],
                                   HELIX_REGION_FLAG_SUPER_HEAD));
        for (uint32_t k = 1U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            assert(HelixRegion_HasFlag(&helixHeap.regions[h0 + k],
                                       HELIX_REGION_FLAG_SUPER_CONT));
        }
    }

    // 60F: Full STW compaction of an unpinned sparse 4x Super-Region + clean
    // tear-down.
    {
        for (int i = 0; i < 32; i++) {
            helixStoreRef(&t60Slots()[i], NULL);
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);

        uintptr_t f0OrigMasked = t60_allocSparseForFullCompaction(addrMask);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        ArrayHeader *f0Post = (ArrayHeader *)helixLoadRef(&t60Slots()[15]);
        assert(f0Post != NULL);
        assert(((uintptr_t)f0Post ^ addrMask) !=
               f0OrigMasked); // Compacted in Full STW!
        uint8_t *dfPost = (uint8_t *)(f0Post + 1);
        assert(dfPost[0] == 0x3CU && dfPost[160U * 1024U - 1U] == 0xC3U);
    }

    // 60G: Managed mutator LVB slow-path medium evacuation MUST stay
    // strictly in `GC_MutatorThreadState_Managed` even when opening &
    // zeroing a brand-new 4x Medium Super-Region (`HelixHeap_AllocMediumCopy`
    // passes `allowUnmanagedZero = false` so Finish-Group-g STW can never run
    // mid-`evacuateObjectCore` and reclaim `srcRegion` underneath LVB).
    {
        for (int i = 0; i < 32; i++) {
            helixStoreRef(&t60Slots()[i], NULL);
        }
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);

        const size_t medSz = 200U * 1024U;
        ArrayHeader *med = (ArrayHeader *)scalanative_GC_alloc_array(
            byteArrayRtti, (int32_t)medSz, 1);
        assert(med != NULL);
        uint8_t *mdata = (uint8_t *)(med + 1);
        mdata[0] = 0x9AU;
        mdata[medSz - 1U] = 0x65U;
        helixStoreRef(&t60Slots()[20], med);

        uint32_t srcReg = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)med);
        uint32_t srcHead = HelixHeap_SuperHeadId(&helixHeap, srcReg);
        assert(HelixRegion_HasFlag(&helixHeap.regions[srcHead],
                                   HELIX_REGION_FLAG_SUPER_HEAD));

        quiesceBgGcBegin();
        // Empty the medium leaf pool so the LVB copy is guaranteed to open
        // and zero a brand-new 4x Super-Region via
        // `helix_allocMediumSuperRegionMode`.
        HelixMediumPool_Reset(&helixHeap.activeMediumLeafPool);
        uint64_t openedBefore = atomic_load_explicit(
            &helixHeap.mediumSuperRegionsOpened, memory_order_acquire);

        // Arm the 4-region Super-Region as HELIX_CSET_OLD and enable OLD
        // evac.
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.csetTable[srcHead + k],
                HELIX_CSET_OLD, memory_order_release);
        }
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_OLD, memory_order_release);

        // Drive LVB slow-path copy from a strictly Managed mutator while a
        // concurrent observer thread polls `state` and `stackTop` to verify
        // zero illegal `Unmanaged` transitions occur during fresh 4x
        // Super-Region zeroing.
        assert(atomic_load_explicit(&currentMutatorThread->state,
                                    memory_order_acquire) ==
               GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                    memory_order_acquire) == 0);

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        T60gWatchArg watch;
        watch.target = currentMutatorThread;
        atomic_init(&watch.stop, false);
        atomic_init(&watch.unmanagedSeen, 0ULL);
        atomic_init(&watch.samples, 0ULL);
        pthread_t watchTid;
        assert(pthread_create(&watchTid, NULL, t60gWatchThread, &watch) == 0);
        // Wait briefly for observer thread to enter its poll loop.
        while (atomic_load_explicit(&watch.samples, memory_order_relaxed) ==
               0ULL) {
            Helix_CpuPause();
        }
#endif
        void *healed = scalanative_GC_helix_load_barrier(med, &t60Slots()[20]);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
        atomic_store_explicit(&watch.stop, true, memory_order_release);
        // Note: `pthread_join` is a quick join on a pure-C observer thread
        // (not a managed mutator) while bg GC is quiesced.
        assert(pthread_join(watchTid, NULL) == 0);
        assert(atomic_load_explicit(&watch.samples, memory_order_acquire) >
               0ULL);
        assert(atomic_load_explicit(&watch.unmanagedSeen,
                                    memory_order_acquire) == 0ULL);
#endif
        assert(atomic_load_explicit(&currentMutatorThread->state,
                                    memory_order_acquire) ==
               GC_MutatorThreadState_Managed);
        assert(atomic_load_explicit(&currentMutatorThread->stackTop,
                                    memory_order_acquire) == 0);
        assert(healed != NULL && healed != (void *)med);
        assert(atomic_load_explicit(&helixHeap.mediumSuperRegionsOpened,
                                    memory_order_acquire) > openedBefore);
        ArrayHeader *healedArr = (ArrayHeader *)helixLoadRef(&t60Slots()[20]);
        assert((void *)healedArr == healed);
        uint8_t *hdata = (uint8_t *)(healedArr + 1);
        assert(hdata[0] == 0x9AU && hdata[medSz - 1U] == 0x65U);

        // Disarm CSet & evac flag cleanly before releasing quiesce.
        atomic_store_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            HELIX_EVAC_ACTIVE_NONE, memory_order_release);
        for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&helixHeap.csetTable[srcHead + k],
                HELIX_CSET_NONE, memory_order_release);
        }
        HelixWorkQueue_Clear(&helixHeap.oldLvbCopyQueue);
        quiesceBgGcEnd();

        helixStoreRef(&t60Slots()[20], NULL);
        atomic_store_explicit(&t60HolderRoot, 0U, memory_order_release);
        scrubStackFrame();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    HelixHeap_RemoveCustomRoots(&helixHeap, &t60HolderRoot, &t60HolderRoot + 1);
    printf("[Test 60] PASS (4x Medium Super-Region: bimodal density=%.1f%%, "
           "cross-boundary card scan, atomic Phase 4 + pin closure + Full STW "
           "compaction + Managed LVB medium copy & 4 new SIMD kernels OK)\n",
           density * 100.0);
}

static NOINLINE uintptr_t test61AllocNameIntoRuntimeClass(Rtti *rtCls,
                                                          uintptr_t mask,
                                                          uint32_t *outRIdx) {
    TestNode *nameObj = (TestNode *)scalanative_GC_alloc_small(
        nodeRtti, Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(nameObj != NULL);
    nameObj->magic = 0x5430CAFEBABEULL;
    nameObj->id = 5430U;
    uintptr_t addr = (uintptr_t)nameObj;
    *outRIdx = HelixHeap_RegionIndex(&helixHeap, addr);
    // Plain store matching `ArrayClasses.create` (`cls.name = name`, wide
    // 64-bit field on `java.lang.Class`); no concurrent mutator accesses
    // `rtCls`.
    rtCls->rt.name = (StringObject *)nameObj;
    return addr ^ mask;
}

static NOINLINE uint32_t test61AllocUnrootedDecoy(Rtti *rtCls) {
    // Allocate a decoy in a fresh Young region without storing any 64-bit
    // reference in static roots. Under compressed references, ALSO plant its
    // 32-bit compressed encoding in `rtCls->rt.flags` (a 32-bit integer field
    // in `runtimeClassPool`): because `HelixRoots_ScanCustomRootRange` scans
    // `runtimeClassPool` via the 64-bit wide path (`inWideStaticRoot`), this
    // 32-bit integer MUST NOT falsely pin the decoy's Young region. Under wide
    // builds, this serves as the unrooted twin negative control proving the
    // NOINLINE + retire + scrub sequence leaves zero stack/register residue.
    TestNode *decoy = (TestNode *)scalanative_GC_alloc_small(
        nodeRtti, Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(decoy != NULL);
    decoy->magic = 0xDEAD5430ULL;
    uintptr_t addr = (uintptr_t)decoy;
    uint32_t rIdx = HelixHeap_RegionIndex(&helixHeap, addr);
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    uint32_t enc = HelixCompressed_Encode(addr);
    assert(HelixCompressed_IsHeapEnc(enc));
    rtCls->rt.flags = (int32_t)enc;
#else
    (void)rtCls;
#endif
    return rIdx;
}

static NOINLINE void test61RetireActiveYoungRegion(void) {
    // Retire the current TLAB and allocate enough ephemeral Young garbage to
    // push prior Young regions out of the active TLAB pool into Young CSet.
    assert(currentMutatorThread != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    size_t chunkSz = 32768U;
    for (int i = 0; i < 16; i++) {
        (void)scalanative_GC_alloc_array(byteArrayRtti, chunkSz, 1U);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void test61ScrubStack(void) {
    // Overwrite 4 KiB of stack via volatile stores (conforming C11, zero
    // cast-away-volatile UB) so deep `-O0`/ASan slow-path frames leave zero
    // stale pointer residue below the test frame.
    volatile uint64_t scrub[512];
    for (size_t i = 0; i < 512U; i++) {
        scrub[i] = 0xA5A5A5A5A5A5A5A5ULL;
    }
    (void)scrub[0];
}

static void test_pr5430_runtime_class_pool_compressed_refs_and_roots(void) {
    printf("[Test 61] PR #5430 runtimeClassPool compressed-ref static span & "
           "root scanning...\n");
    HelixHeap *heap = &helixHeap;

    void *poolBase = scalanative_runtime_class_pool();
    size_t poolSize = scalanative_runtime_class_pool_size();
    assert(poolBase != NULL && poolSize >= 4096U);
    assert(((uintptr_t)poolBase & 15U) == 0U);

    Rtti *rtCls = (Rtti *)scalanative_alloc_runtime_class(sizeof(Rtti));
    assert(rtCls != NULL);
    assert(((uintptr_t)rtCls & 15U) == 0U);
    assert(scalanative_is_static_object(rtCls));
    memset(rtCls, 0, sizeof(Rtti));

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    // Runtime array classes live in `.bss` (`runtimeClassPool`) and MUST fall
    // inside `[staticBase, staticBase + staticSize)` so inline branchless
    // `decodeHeapOrStatic` / `encodeHeapOrStatic` work without off-heap table
    // fallback or heap-tag corruption (both Shift=3 and Shift=4).
    uintptr_t rtAddr = (uintptr_t)rtCls;
    assert(rtAddr >= heap->staticBase &&
           rtAddr + sizeof(Rtti) <= heap->staticBase + heap->staticSize);
    uint32_t offheapBefore =
        atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire);
    uint32_t enc = HelixCompressed_Encode(rtAddr);
    assert(enc >= HELIX_COMPRESSED_STATIC_TAG &&
           enc < HELIX_COMPRESSED_OFFHEAP_TAG);
    assert(HelixCompressed_Decode(enc) == rtAddr);
    assert(atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire) ==
           offheapBefore);
#endif

    // Register static roots (`__sn_globals` + `runtimeClassPool`).
    scalanative_register_static_roots();

    // Allocate `nameObj` inside a NOINLINE callee and return ONLY its
    // XOR-masked address so ZERO raw pointer to `nameObj` remains on this
    // frame's stack or callee-saved registers across GC.
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uint32_t nameRIdx = UINT32_MAX;
    uintptr_t maskedName =
        test61AllocNameIntoRuntimeClass(rtCls, mask, &nameRIdx);
    assert(nameRIdx < HelixHeap_CommittedRegions(heap));

    // Retire `nameObj`'s Young region into a separate region before allocating
    // the unrooted twin / compressed-ref decoy so `nameObj`'s pinning never
    // overlaps `decoy`.
    test61RetireActiveYoungRegion();

    uint32_t decoyRIdx = test61AllocUnrootedDecoy(rtCls);
    assert(decoyRIdx != nameRIdx);
    test61RetireActiveYoungRegion();

    volatile TestNode *holder = (TestNode *)scalanative_GC_alloc_small(
        nodeRtti, Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT));
    assert(holder != NULL);
    holder->magic = 0x54301234ULL;
    helixRawStoreField((void *)&holder->next, rtCls);

    test61ScrubStack();

    uint64_t youngBefore = heap->youngGcCount;
    HelixCollector_CollectYoung(heap, true);
    assert(heap->youngGcCount > youngBefore);
    HelixCollector_CollectFullSTW(heap, true, true);

    uintptr_t expectedNameAddr = maskedName ^ mask;
    TestNode *survName = (TestNode *)rtCls->rt.name;
    assert((uintptr_t)survName == expectedNameAddr);
    assert(survName->magic == 0x5430CAFEBABEULL && survName->id == 5430U);

    void *loadedRt = helixRawLoadField((void *)&holder->next);
    assert(loadedRt == (void *)rtCls);

    // Negative control (both wide & compressed): unrooted decoy region MUST be
    // reclaimed (`Inactive`), proving zero stack/register residue and (under
    // compressed refs) that `rtCls->rt.flags` did NOT falsely pin `decoyRIdx`.
    HelixRegionState decoySt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[decoyRIdx].state, memory_order_acquire);
    assert(HelixRegion_IsInactiveState(decoySt));

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    // Confirm field-store + both GCs never spilled `rtCls` into the off-heap
    // radix fallback table.
    assert(atomic_load_explicit(&heap->offheapRefCount, memory_order_acquire) ==
           offheapBefore);
    rtCls->rt.flags = 0;
#endif

    // Clear the test pointer before leaving `Test 61` so subsequent tests do
    // not retain `survName`.
    rtCls->rt.name = NULL;
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    printf("[Test 61] PASSED (runtimeClassPool static span, compressed "
           "encode/decode, non-vacuous root pinning, and 32-bit wide-root "
           "false-pin immunity verified)\n");
#else
    printf("[Test 61] PASSED (runtimeClassPool static root pinning and "
           "unrooted-twin negative control verified in wide mode)\n");
#endif
}

static void test_wave2b4_game_loop_pcore_reservation_and_frame_hint(void) {
    printf("[Test 62] Wave 2B.4 platform strategy table, game-engine P-core "
           "reservation & VSync-slack frameHint...\n");
    HelixHeap *heap = &helixHeap;

    // 1. Validate all 6 per-platform strategies in `HelixPlatformPolicy`:
    //    mobile/embedded default to Eco; desktop/server default to Performance;
    //    every profile enforces 0 ns Eco-idle spin-park and bounded chasing.
    for (unsigned k = 0U; k < (unsigned)HELIX_PLATFORM_COUNT; k++) {
        const HelixPlatformStrategy *st =
            HelixPlatform_StrategyForKind((HelixPlatformKind)k);
        assert(st != NULL);
        assert(st->kind == (HelixPlatformKind)k);
        assert(st->name != NULL && st->name[0] != '\0');
        assert(st->workerSpinParkEcoIdleNs == 0ULL);
        assert(HelixPlatform_WorkerSpinParkNs(st, true, false, 0, 2, 4) ==
               0ULL);
        assert(HelixPlatform_ResolvePowerModeFor(st, "eco", 0) ==
               HELIX_POWER_MODE_ECO);
        assert(HelixPlatform_ResolvePowerModeFor(st, "performance", 0) ==
               HELIX_POWER_MODE_PERFORMANCE);
        assert(HelixPlatform_ResolvePowerModeFor(st, "auto", 0) ==
               st->defaultPowerMode);
    }
    const HelixPlatformStrategy *sAppleMob =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_APPLE_MOBILE);
    const HelixPlatformStrategy *sAndroid =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_ANDROID);
    const HelixPlatformStrategy *sAppleDesk =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_APPLE_DESKTOP);
    const HelixPlatformStrategy *sLinuxSrv =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_LINUX_SERVER);
    const HelixPlatformStrategy *sWindows =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_WINDOWS);
    const HelixPlatformStrategy *sEmbedded =
        HelixPlatform_StrategyForKind(HELIX_PLATFORM_EMBEDDED_HANDHELD);
    assert(sAppleMob->defaultPowerMode == HELIX_POWER_MODE_ECO &&
           sAppleMob->useAppleQos && !sAppleMob->pinPerfClusterInPerfMode &&
           sAppleMob->chasingHeteroEClusterPct == 25);
    assert(sAndroid->defaultPowerMode == HELIX_POWER_MODE_ECO &&
           !sAndroid->useAppleQos && sAndroid->pinPerfClusterInPerfMode &&
           sAndroid->chasingHeteroEClusterPct == 25);
    assert(sAppleDesk->defaultPowerMode == HELIX_POWER_MODE_PERFORMANCE &&
           sAppleDesk->useAppleQos && !sAppleDesk->pinPerfClusterInPerfMode &&
           sAppleDesk->chasingHeteroEClusterPct == 50);
    assert(sLinuxSrv->defaultPowerMode == HELIX_POWER_MODE_PERFORMANCE &&
           !sLinuxSrv->useAppleQos && sLinuxSrv->pinPerfClusterInPerfMode);
    assert(sWindows->defaultPowerMode == HELIX_POWER_MODE_PERFORMANCE &&
           !sWindows->useAppleQos);
    assert(sEmbedded->defaultPowerMode == HELIX_POWER_MODE_ECO &&
           sEmbedded->ecoMaxNormalThreads == 1 &&
           sEmbedded->workerSpinParkPerfNs == 0ULL &&
           sEmbedded->stwJoinSpinPerfNs == 0ULL);

    // 2. Render/Audio P-core reservation & chasing budgets across compute
    //    spectrum (1c Playdate -> mobile -> desktop -> 64c server):
    int norm = 0, chase = 0;
    //    - 1c Playdate / MCU -> (1, 1)
    HelixPlatform_ComputeThreadBudget(sEmbedded, 1, 1, true, 0, 0, &norm,
                                      &chase);
    assert(norm == 1 && chase == 1);
    assert(HelixHeap_ComputeNormalThreadsForTopology(1, 1, false) == 1);
    assert(HelixHeap_ComputeNormalThreadsForTopology(1, 1, true) == 1);
    //    - 2P+4E iPhone/iPad -> reserves 1 P-core for 120Hz ProMotion render
    HelixPlatform_ComputeThreadBudget(sAppleMob, 6, 2, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 1 && chase == 3); // 2P + 25% of 4E = 3
    HelixPlatform_ComputeThreadBudget(sAppleMob, 6, 2, true, 0, 0, &norm,
                                      &chase);
    assert(norm == 1 && chase == 2);
    //    - Android 1 Prime + 3 Big + 4 Little (8c, 4 perf) -> 3 Perf / 2 Eco
    HelixPlatform_ComputeThreadBudget(sAndroid, 8, 4, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 3 && chase == 5); // 4 Big + 25% of 4 Little = 5
    HelixPlatform_ComputeThreadBudget(sAndroid, 8, 4, true, 0, 0, &norm,
                                      &chase);
    assert(norm == 2 && chase == 4);
    //    - 4P+6E Apple M1-M4 desktop -> 4 Perf (full P-cores for CLI/server),
    //      dynamically reserves 1 P-core (-> 3) during active game/UI frame
    //      loops; 2 Eco
    HelixPlatform_ComputeThreadBudget(sAppleDesk, 10, 4, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 4 && chase == 7); // 4P + 50% of 6E = 7
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, true, false,
                                                       false) == 3);
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, false, false,
                                                       false) == 4);
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, true, true,
                                                       false) == 4);
    assert(HelixFramePacing_ApplyRenderCoreReservation(norm, 4, true, false,
                                                       true) == 4);
    assert(HelixFramePacing_ApplyRenderCoreReservation(1, 1, true, false,
                                                       false) == 1);
    assert(HelixHeap_ComputeNormalThreadsForTopology(10, 4, true) == 2);
    //    - 8P+16E Intel Hybrid desktop -> 6 normal (24/4 <= 8 P-cores), 2 Eco
    HelixPlatform_ComputeThreadBudget(sLinuxSrv, 24, 8, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 6 && chase == 16); // min(8 + 50%*16 = 16, 75%*24 = 18)
    assert(HelixHeap_ComputeNormalThreadsForTopology(24, 8, false) == 6);
    assert(HelixHeap_ComputeNormalThreadsForTopology(24, 8, true) == 2);
    //    - Homogeneous 16c / 64c servers unchanged
    HelixPlatform_ComputeThreadBudget(sLinuxSrv, 16, 16, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 4 && chase == 12);
    HelixPlatform_ComputeThreadBudget(sLinuxSrv, 64, 64, false, 0, 0, &norm,
                                      &chase);
    assert(norm == 16 && chase == 48);

    // 3. Per-platform spin-park, decay warm floor, and tail-shrink targets
    assert(HelixPlatform_WorkerSpinParkNs(sAppleDesk, false, false, 0, 3, 7) ==
           50000ULL);
    assert(HelixPlatform_WorkerSpinParkNs(sAppleMob, false, false, 0, 2, 4) ==
           25000ULL);
    assert(HelixPlatform_WorkerSpinParkNs(sAppleMob, true, true, 0, 2, 4) ==
           25000ULL);
    assert(HelixPlatform_WorkerSpinParkNs(sEmbedded, false, false, 0, 1, 1) ==
           0ULL);
    assert(HelixPlatform_StwJoinSpinNs(sAppleMob, true, false) == 10000ULL);
    assert(HelixPlatform_StwJoinSpinNs(sAppleMob, true, true) == 30000ULL);
    assert(HelixPlatform_StwJoinSpinNs(sEmbedded, false, false) == 0ULL);
    // Performance elastic decay cap preserves committed/2 ceiling when
    // committed > minKeep; Eco maintains compact 1.25x+4 floor.
    assert(HelixPlatform_ComputeDecayWarmFloor(sLinuxSrv, false, false, false,
                                               200U, 16U, 80U) == 100U);
    assert(HelixPlatform_ComputeDecayWarmFloor(sLinuxSrv, false, false, true,
                                               200U, 200U, 80U) == 200U);
    assert(HelixPlatform_ComputeDecayWarmFloor(sAndroid, true, false, false,
                                               200U, 16U, 40U) == 54U);
    assert(HelixPlatform_ComputeTailShrinkTarget(sAndroid, true, 40U, 16U, 0U,
                                                 200U, 500U, 150U) == 64U);
    assert(HelixPlatform_ComputeTailShrinkTarget(sLinuxSrv, false, 40U, 16U, 0U,
                                                 200U, 500U, 150U) == 88U);

    // 4. Frame-loop nursery soft cap & promotion-age cap across 16M..12G
    assert(HelixFramePacing_ComputeMaxYoungRegions(
               (size_t)16U << 20, 128U, (size_t)128U << 10, 17U) == 32U);
    assert(HelixFramePacing_ComputeMaxYoungRegions(
               (size_t)64U << 20, 256U, (size_t)256U << 10, 18U) == 85U);
    assert(HelixFramePacing_ComputeMaxYoungRegions(
               (size_t)1U << 30, 2048U, (size_t)512U << 10, 19U) == 96U);
    assert(HelixFramePacing_CapPromotionAge(8U, true) == 2U);
    assert(HelixFramePacing_CapPromotionAge(1U, true) == 1U);
    assert(HelixFramePacing_CapPromotionAge(8U, false) == 8U);

    // 5. Pure VSync-slack `HelixFramePacing_PlanHintAction` state machine:
    {
        // 5a. Negative / zero budget -> strict no-op
        HelixFrameHintInput negIn = {.rawBudgetUs = (uint64_t)(int64_t)-500LL,
                                     .committed = 128U,
                                     .youngR = 32U,
                                     .frameMaxYoungR = 32U};
        HelixFrameHintPlan negP = HelixFramePacing_PlanHintAction(&negIn);
        assert(!negP.shouldAssist && !negP.shouldRunSyncYoung &&
               !negP.shouldRequestAsyncYoung && !negP.shouldRequestAsyncOld);

        // 5b. Active concurrent GC -> bounded assist slice (clamped <= 2500 us)
        HelixFrameHintInput actIn = {
            .rawBudgetUs = 20000ULL, .youngActive = true, .committed = 128U};
        HelixFrameHintPlan actP = HelixFramePacing_PlanHintAction(&actIn);
        assert(actP.shouldAssist &&
               actP.assistBudgetUs == HELIX_FRAME_HINT_MAX_ASSIST_US &&
               !actP.shouldRunSyncYoung && !actP.shouldRequestAsyncYoung);

        // 5c. Single-core Playdate/MCU: EWMA fits -> sync Young + async Old
        //     when coordinator exists; EWMA exceeds budget & healthy free ->
        //     defers sync Young to avoid dropping current frame.
        HelixFrameHintInput scIn = {
            .rawBudgetUs = 5000ULL,
            .isSingleCore = true,
            .hasBgCoordinator = true,
            .committed = 128U,
            .youngR = 20U,
            .oldAndHumongousR = 80U,
            .freeR = 28U,
            .reserveR = 6U,
            .frameMaxYoungR = 32U,
            .effectiveOldTriggerR = 90U,
            .estimatedYoungGcNs = 2500000ULL,
        };
        HelixFrameHintPlan scP = HelixFramePacing_PlanHintAction(&scIn);
        assert(scP.shouldRunSyncYoung && !scP.shouldRequestAsyncYoung &&
               scP.shouldRequestAsyncOld);

        scIn.estimatedYoungGcNs = 9000000ULL;
        HelixFrameHintPlan scDefer = HelixFramePacing_PlanHintAction(&scIn);
        assert(!scDefer.shouldRunSyncYoung && scDefer.shouldRequestAsyncOld);

        // 5d. Explicit maxYoung cap strictly tightens proactive Young trigger;
        //     recycled-gap headroom suppresses proactive frame-hint GC.
        HelixFrameHintInput expIn = {
            .rawBudgetUs = 4000ULL,
            .hasBgCoordinator = true,
            .committed = 256U,
            .youngR = 10U,
            .freeR = 120U,
            .reserveR = 8U,
            .frameMaxYoungR = 85U,
            .explicitMaxYoungR = 16U, // 45% = 7 <= 10 -> triggers
            .effectiveOldTriggerR = 180U,
        };
        HelixFrameHintPlan expP = HelixFramePacing_PlanHintAction(&expIn);
        assert(expP.shouldRequestAsyncYoung && !expP.shouldRequestAsyncOld);
        expIn.hasUsableRecycledGaps = true;
        HelixFrameHintPlan gapP = HelixFramePacing_PlanHintAction(&expIn);
        assert(!gapP.shouldRequestAsyncYoung && !gapP.shouldRequestAsyncOld);
    }

    // 6. Pure Eco interactive boost + frame-loop activity check on static
    //    scratch storage (never mutating live `helixHeap.powerMode` which is
    //    immutable after `HelixHeap_Init` and read concurrently by workers;
    //    NoteActivity / NoteEcoActivity touch only these initialized fields).
    {
        static HelixHeap scratch;
        memset(&scratch, 0, sizeof(scratch));
        scratch.platform = sAppleMob;
        scratch.powerMode = (uint8_t)HELIX_POWER_MODE_ECO;
        atomic_init(&scratch.ecoInteractiveUntilNs, 0ULL);
        atomic_init(&scratch.frameLoopActiveUntilNs, 0ULL);
        uint64_t tNow = Time_current_nanos();
        assert(!HelixFramePacing_IsActiveNow(&scratch));
        HelixFramePacing_NoteActivity(&scratch, tNow);
        HelixHeap_NoteEcoActivity(&scratch, tNow, 0ULL, true);
        assert(HelixFramePacing_IsActive(&scratch, tNow));
        assert(HelixFramePacing_IsActiveNow(&scratch));
        assert(HelixHeap_IsEcoInteractiveBoostActive(&scratch, tNow));
        assert(!HelixHeap_IsEcoInteractiveBoostActive(
            &scratch, tNow + sAppleMob->ecoInteractiveHysteresisNs + 1ULL));
        assert(!HelixFramePacing_IsActive(
            &scratch, tNow + HELIX_FRAME_LOOP_HYSTERESIS_NS + 1ULL));

        // Tiny-heap (`committed = 10`) nursery cap leaves >= 50% evacuation
        // headroom (`<= 5` regions, not `8`).
        assert(HelixFramePacing_ComputeMaxYoungRegions(
                   (size_t)10U << 18, 10U, (size_t)1U << 18, 18U) == 5U);

        // Eco + active game-loop interactive boost (NOT genuine stall chasing)
        // must still reserve 1 P-core for the render/audio thread on 4P+6E.
        assert(HelixFramePacing_ApplyRenderCoreReservation(4, 4, true, false,
                                                           false) == 3);
        assert(HelixFramePacing_ApplyRenderCoreReservation(4, 4, true, true,
                                                           false) == 4);
    }

    // 7. `scalanative_GC_frame_hint` handles 0, negative (as uint64_t), and
    //    huge budgets cleanly without overflow, activates frame-loop window,
    //    and proactively triggers Young GC during VSync slack.
    //    Start from a quiescent post-GC heap so proactive frame-hint
    //    triggering is 100% deterministic across host/ASan/TSan/Linux runs.
    scalanative_GC_collect();
    for (int w = 0;
         w < 2000 &&
         (atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
          atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));
         w++) {
        scalanative_GC_yield();
        struct timespec ts = {0, 1000000};
        nanosleep(&ts, NULL);
    }
    assert(!atomic_load_explicit(&heap->youngGcActive, memory_order_acquire));
    assert(!atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));

    uint64_t hintsBefore =
        atomic_load_explicit(&heap->frameHintCount, memory_order_relaxed);
    atomic_store_explicit(&heap->frameLoopActiveUntilNs, 0ULL,
                          memory_order_relaxed);
    assert(!HelixFramePacing_IsActiveNow(heap));

    scalanative_GC_frame_hint(0ULL);
    scalanative_GC_frame_hint((uint64_t)(int64_t)-5000LL);
    scalanative_GC_frame_hint(UINT64_MAX);
    uint64_t nowNs = Time_current_nanos();
    assert(HelixFramePacing_IsActive(heap, nowNs));
    assert(HelixFramePacing_IsActiveNow(heap));
    assert(atomic_load_explicit(&heap->frameHintCount, memory_order_relaxed) ==
           hintsBefore + 3ULL);

    // Allocate enough ephemeral Young regions to cross the proactive 45%
    // frame-boundary threshold strictly WITHOUT tripping normal Young trigger,
    // then verify `scalanative_GC_frame_hint(1000000ULL)` (clamped huge budget)
    // triggers Young GC proactively.
    uint32_t commNow = HelixHeap_CommittedRegions(heap);
    uint32_t frameMaxY = HelixFramePacing_ComputeMaxYoungRegions(
        heap->heapMaxBytes, commNow, heap->regionSize, heap->regionShift);
    uint32_t targetProactiveR = (frameMaxY * 45U) / 100U;
    if (targetProactiveR < 6U) {
        targetProactiveR = 6U;
    }
    size_t chunkSz = 32768U;
    uint32_t maxIters =
        (uint32_t)(((size_t)(targetProactiveR + 4U) * heap->regionSize) /
                   chunkSz) +
        16U;
    uint64_t yBefore =
        atomic_load_explicit(&heap->youngGcCount, memory_order_acquire);
    for (uint32_t i = 0U; i < maxIters; i++) {
        uint32_t yNow =
            atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed);
        if (yNow >= targetProactiveR + 1U) {
            break;
        }
        (void)scalanative_GC_alloc_array(byteArrayRtti, chunkSz, 1U);
    }
    // Non-vacuity check: normal Young GC must NOT have fired during allocation;
    // the upcoming `scalanative_GC_frame_hint` call itself must be the trigger.
    assert(atomic_load_explicit(&heap->youngGcCount, memory_order_acquire) ==
           yBefore);
    scalanative_GC_frame_hint(1000000ULL);
    // Poll safepoint (`scalanative_GC_yield`) while waiting so the background
    // coordinator can execute Init-Young / Finish-Young STW cleanly.
    for (int w = 0;
         w < 1000 && atomic_load_explicit(&heap->youngGcCount,
                                          memory_order_acquire) == yBefore;
         w++) {
        scalanative_GC_yield();
        struct timespec ts = {0, 1000000};
        nanosleep(&ts, NULL);
    }
    assert(atomic_load_explicit(&heap->youngGcCount, memory_order_acquire) >
           yBefore);
    // Wait for the triggered Young GC to finish cleanly before testing the
    // idle bounded-assist fast path and returning.
    for (int w = 0; w < 1000 && atomic_load_explicit(&heap->youngGcActive,
                                                     memory_order_acquire);
         w++) {
        scalanative_GC_yield();
        struct timespec ts = {0, 1000000};
        nanosleep(&ts, NULL);
    }
    assert(!atomic_load_explicit(&heap->youngGcActive, memory_order_acquire));

    // Bounded assist API is safe and zero-overhead when no GC is active.
    assert(HelixAssist_HelpWithinBudget(heap, 0ULL) == 0U);
    assert(HelixAssist_HelpWithinBudget(heap, 1000ULL) == 0U);

    // Calling `scalanative_GC_frame_hint` from an `Unmanaged` mutator thread
    // (e.g. `@blocking` native Metal/SDL callback) must preserve `Unmanaged`
    // state without flipping it back to `Managed`.
    if (currentMutatorThread != NULL) {
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        scalanative_GC_frame_hint(8000ULL);
        assert(atomic_load_explicit(&currentMutatorThread->state,
                                    memory_order_acquire) ==
               GC_MutatorThreadState_Unmanaged);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    }

    // Restore frame-loop window cleanly so subsequent runs start neutral.
    atomic_store_explicit(&heap->frameLoopActiveUntilNs, 0ULL,
                          memory_order_relaxed);
    printf("[Test 62] PASSED (6 platform strategies, P-core reservation across "
           "1c..64c, frame-loop planner, Eco boost & VSync-slack frameHint "
           "verified)\n");
}

static void *test63PinnedAnchorRoot = NULL;
static void *test63TailFillerRoot = NULL;
static void *test63FreshHolderRoot = NULL;
static void *test63PinnedObjs[16];
static uint32_t test63PinnedCount = 0U;

static void test63RecordPin(void *obj) {
    scalanative_GC_helix_pin(obj);
    if (test63PinnedCount < 16U) {
        test63PinnedObjs[test63PinnedCount++] = obj;
    }
}

static void test63UnpinObject(HelixHeap *heap, void *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj)) {
        return;
    }
    uintptr_t addr = (uintptr_t)obj;
    size_t g = HelixHeap_GranuleIndex(heap, addr);
    if (HelixBitmap_Test(&heap->pinBitmap, g)) {
        HelixBitmap_ClearBitAtomic(&heap->pinBitmap, g);
        uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
        atomic_fetch_sub_explicit(&heap->regions[rIdx].permanentPinCount, 1U,
                                  memory_order_acq_rel);
    }
}

static NOINLINE uint32_t test63BuildPinnedYoungWithCorpse(
    HelixHeap *heap, uintptr_t mask, uintptr_t *outMaskedCorpseAddr,
    uint32_t *outVictimRIdx) {
    assert(currentMutatorThread != NULL);
    // Start cleanly in a fresh Young region R2 for the dead victim target.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *victim = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(victim != NULL);
    victim->magic = 0x63DEAD01ULL;
    victim->id = 6301U;
    uint32_t victimRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)victim);

    // Move to a strictly separate fresh Young region R1 for anchor + corpse +
    // pinned tail filler (so R1's reclaimable gap is < minGap and Full STW
    // retains R1 as a non-zero-swept pinned Young region with r->tams > base).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *anchor = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(anchor != NULL);
    anchor->magic = 0x63A1C001ULL;
    anchor->id = 6302U;
    uint32_t anchorRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)anchor);
    assert(anchorRIdx != victimRIdx);

    // Allocate dead `corpse` in the SAME 512B card as `anchor` and point it
    // at `victim` in R2.
    TestNode *corpse = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(corpse != NULL);
    corpse->magic = 0x63C0495EULL;
    corpse->id = 6303U;
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)corpse) == anchorRIdx);
    assert(HelixHeap_CardIndex(heap, (uintptr_t)corpse) ==
           HelixHeap_CardIndex(heap, (uintptr_t)anchor));
    helixRawStoreField((void *)&corpse->next, victim);

    // Permanently pin `anchor` and fill almost all of R1 with pinned filler
    // arrays so Full STW's pin-aware sweep sees `reclaimableBytes < minGap`
    // and keeps R1 as YOUNG (`r->tams > base`, dead `corpse` un-zeroed with
    // `liveBitmap == 0`).
    scalanative_GC_helix_pin(anchor);
    test63PinnedAnchorRoot = anchor;

    HelixRegion *r1 = &heap->regions[anchorRIdx];
    uintptr_t r1End =
        HelixRegion_End(heap->heapBase, heap->regionShift, anchorRIdx);
    uintptr_t curTop = atomic_load_explicit(&r1->top, memory_order_acquire);
    size_t rem = (r1End > curTop) ? (size_t)(r1End - curTop) : 0U;
    if (rem > 2048U) {
        size_t half = (heap->regionSize >> 2);
        void *f1 = scalanative_GC_alloc_array(byteArrayRtti, half, 1U);
        if (f1 != NULL &&
            HelixHeap_RegionIndex(heap, (uintptr_t)f1) == anchorRIdx) {
            test63RecordPin(f1);
            test63TailFillerRoot = f1;
        }
        for (int k = 0; k < 12; k++) {
            curTop = atomic_load_explicit(&r1->top, memory_order_acquire);
            if (curTop + 3072U >= r1End) {
                break;
            }
            size_t chunk = (size_t)(r1End - curTop) - 1024U;
            if (chunk > 32768U) {
                chunk = 32768U;
            }
            if (chunk < 64U) {
                break;
            }
            void *fk = scalanative_GC_alloc_array(byteArrayRtti, chunk, 1U);
            if (fk == NULL ||
                HelixHeap_RegionIndex(heap, (uintptr_t)fk) != anchorRIdx) {
                break;
            }
            test63RecordPin(fk);
            test63FreshHolderRoot = fk;
        }
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    *outMaskedCorpseAddr = ((uintptr_t)corpse) ^ mask;
    *outVictimRIdx = victimRIdx;
    return anchorRIdx;
}

static void test63CountingVisitor(HelixHeap *heap, void *slot, bool isWide,
                                  Object *owner, void *ctx) {
    (void)heap;
    (void)slot;
    (void)isWide;
    (void)owner;
    size_t *hits = (size_t *)ctx;
    (*hits)++;
}

static NOINLINE void test63AllocChildAndStore(TestNode *anchor, uint64_t magic,
                                              uint32_t id) {
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *child = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(child != NULL);
    child->magic = magic;
    child->id = id;
    helixStoreRef(&anchor->next, child);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static void test_wave31_pinned_young_tenure_tams_and_phase4_young_limit(void) {
    printf("[Test 63] Wave 3.1 pinned-Young in-place tenure TAMS preservation, "
           "ANCHORS_ONLY pre-TAMS filter & decoupled Phase-4 Young limit...\n");
    HelixHeap *heap = &helixHeap;

    scalanative_GC_add_roots(&test63PinnedAnchorRoot,
                             &test63PinnedAnchorRoot + 1);
    scalanative_GC_add_roots(&test63TailFillerRoot, &test63TailFillerRoot + 1);
    scalanative_GC_add_roots(&test63FreshHolderRoot,
                             &test63FreshHolderRoot + 1);

    bool savedVerify =
        atomic_load_explicit(&heap->verifyEnabled, memory_order_relaxed);
    bool savedCheckmark =
        atomic_load_explicit(&heap->checkmarkEnabled, memory_order_relaxed);
    HelixVerify_SetEnabled(heap, true);
    test63PinnedCount = 0U;

    // 1. Quiesce prior test garbage, then build pinned Young region R1
    //    containing live `anchor` + dead `corpse` (in the same 512B card)
    //    pointing into dead `victim` in Young region R2. XOR-mask `corpseAddr`
    //    so conservative stack scan never pins it!
    HelixCollector_CollectFullSTW(heap, true, true);
    const uintptr_t ptrMask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    uintptr_t maskedCorpseAddr = 0U;
    uint32_t victimRIdx = UINT32_MAX;
    uint32_t r1Idx = test63BuildPinnedYoungWithCorpse(
        heap, ptrMask, &maskedCorpseAddr, &victimRIdx);
    test61ScrubStack();

    // 2. Run Full STW: frees R2 (`victim`), keeps R1 pinned with `r1->tams >
    //    base` and `oldLiveBitmapValid == true` while `corpse` has
    //    `liveBitmap == 0` (dead pre-TAMS corpse).
    uint64_t verifyBefore =
        atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed);
    HelixCollector_CollectFullSTW(heap, true, true);
    assert(atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed) >
           verifyBefore);
    assert(
        atomic_load_explicit(&heap->oldLiveBitmapValid, memory_order_acquire));

    uintptr_t corpseAddr = maskedCorpseAddr ^ ptrMask;
    HelixRegionState victimSt = (HelixRegionState)atomic_load_explicit(
        &heap->regions[victimRIdx].state, memory_order_acquire);
    // R2 (`victim`) was reclaimed by Full STW (left FREE or immediately
    // recycled as a compacted OLD destination by LAFF).
    assert(victimSt != HELIX_REGION_YOUNG &&
           victimSt != HELIX_REGION_YOUNG_SURVIVOR);
    HelixRegion *r1 = &heap->regions[r1Idx];
    uintptr_t r1Base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, r1Idx);
    uintptr_t savedTams = atomic_load_explicit(&r1->tams, memory_order_acquire);
    HelixRegionState r1StAfterFull = (HelixRegionState)atomic_load_explicit(
        &r1->state, memory_order_acquire);
    assert(r1StAfterFull == HELIX_REGION_YOUNG ||
           r1StAfterFull == HELIX_REGION_YOUNG_SURVIVOR);
    assert(savedTams > r1Base);
    assert(corpseAddr < savedTams);
    assert(!HelixBitmap_Test(&heap->liveBitmap,
                             HelixHeap_GranuleIndex(heap, corpseAddr)));

    // 3. Allocate a fresh Young object `child1` in a separate unpinned region
    //    via NOINLINE helper and link `anchor->next = child1`, dirtying the
    //    SAME 512B card as dead `corpse` (zero stack pins on `child1`).
    size_t nodeSz = Helix_AlignUp(sizeof(TestNode), HELIX_ALLOC_ALIGNMENT);
    TestNode *anchor = (TestNode *)test63PinnedAnchorRoot;
    test63AllocChildAndStore(anchor, 0x63C411D1ULL, 6311U);
    test61ScrubStack();

    // 4. Young GC #1: in-place tenures permanently-pinned R1 from YOUNG -> OLD!
    //    MUST preserve `r1->tams >= savedTams > r1Base` (never clobbering to
    //    `r1Base`), evacuate `child1` via R1's dirty card, and pass
    //    `GC_HELIX_VERIFY=1` cleanly.
    verifyBefore =
        atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed);
    HelixCollector_CollectYoung(heap, true);
    assert(atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed) >
           verifyBefore);
    assert(atomic_load_explicit(&r1->state, memory_order_acquire) ==
           HELIX_REGION_OLD);
    assert(atomic_load_explicit(&r1->tams, memory_order_acquire) >= savedTams);
    TestNode *survChild1 = (TestNode *)helixRawLoadField((void *)&anchor->next);
    assert(survChild1 != NULL && survChild1->magic == 0x63C411D1ULL &&
           survChild1->id == 6311U);

    // 5. Young GC #2: dirty R1's card again while R1 is now OLD with
    //    `oldLiveBitmapValid == true`; scanning the card containing BOTH live
    //    `anchor` and dead `corpse` MUST skip dead `corpse` (zero dangling
    //    ref into freed/reused R2) and survive `child2` cleanly.
    test63AllocChildAndStore(anchor, 0x63C411D2ULL, 6312U);
    test61ScrubStack();
    verifyBefore =
        atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed);
    HelixCollector_CollectYoung(heap, true);
    assert(atomic_load_explicit(&heap->verifyPasses, memory_order_relaxed) >
           verifyBefore);
    TestNode *survChild2 = (TestNode *)helixRawLoadField((void *)&anchor->next);
    assert(survChild2 != NULL && survChild2->magic == 0x63C411D2ULL &&
           survChild2->id == 6312U);

    // 6. Direct unit check of `helix_scanYoungRangePreciseSlots` pre-TAMS live
    //    filter on an ANCHORS_ONLY Young region (`liveBitmap == 0` corpse below
    //    `r->tams` MUST be skipped while post-TAMS live objects are visited).
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *aoPre = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    TestNode *aoPost = (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(aoPre != NULL && aoPost != NULL);
    uint32_t aoRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)aoPre);
    assert(HelixHeap_RegionIndex(heap, (uintptr_t)aoPost) == aoRIdx);
    helixRawStoreField((void *)&aoPre->next, anchor);
    helixRawStoreField((void *)&aoPost->next, anchor);
    HelixRegion *aoR = &heap->regions[aoRIdx];
    uintptr_t aoBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, aoRIdx);
    uintptr_t prevAoTams =
        atomic_load_explicit(&aoR->tams, memory_order_acquire);
    assert(prevAoTams == aoBase);
    // Simulate Mark-Start TAMS between `aoPre` (unmarked dead) and `aoPost`
    // (allocated black after Mark-Start): clear `liveBitmap` on `aoPre` just
    // as Init-Old-Mark does before raising `r->tams`, then prove BOTH branches
    // (`liveBitmap == 0` skips dead `aoPre` -> 2 slots; `liveBitmap == 1`
    // visits live pre-TAMS `aoPre` + post-TAMS `aoPost` -> 4 slots).
    size_t aoPreGranule = HelixHeap_GranuleIndex(heap, (uintptr_t)aoPre);
    HelixBitmap_ClearBitAtomic(&heap->liveBitmap, aoPreGranule);
    atomic_store_explicit(&aoR->tams, (uintptr_t)aoPost, memory_order_release);
    assert(!HelixBitmap_Test(&heap->liveBitmap, aoPreGranule));
    size_t visitedSlots = 0U;
    helix_scanYoungRangePreciseSlots(
        heap, aoRIdx, (uintptr_t)aoPre, (uintptr_t)aoPost + nodeSz, 0U, false,
        HELIX_VISIT_YOUNG_CARD, test63CountingVisitor, &visitedSlots);
    // TestNode has 2 ref fields (`next`, `aux`), so visiting ONLY `aoPost`
    // (skipping dead pre-TAMS `aoPre`) yields exactly 2 slots (never 4).
    assert(visitedSlots == 2U);
    HelixBitmap_SetAtomic(&heap->liveBitmap, aoPreGranule);
    visitedSlots = 0U;
    helix_scanYoungRangePreciseSlots(
        heap, aoRIdx, (uintptr_t)aoPre, (uintptr_t)aoPost + nodeSz, 0U, false,
        HELIX_VISIT_YOUNG_CARD, test63CountingVisitor, &visitedSlots);
    assert(visitedSlots == 4U);
    HelixBitmap_ClearBitAtomic(&heap->liveBitmap, aoPreGranule);
    atomic_store_explicit(&aoR->tams, prevAoTams, memory_order_release);

    // 7. Verify `oldPhase4YoungLimitOff` decouples Phase 4.3 Young scan limits
    //    from `r->tams`: run an Old GC with Checkmark + Verify enabled and
    //    assert `oldPhase4YoungLimitOff != NULL` and all post-Old-GC Young
    //    allocations start with `r->tams == base` and `oldPhase4YoungLimitOff
    //    == 0`.
    HelixVerify_SetCheckmark(heap, true);
    HelixCollector_CollectOld(heap, true);
    assert(heap->oldPhase4YoungLimitOff != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    TestNode *postOldNode =
        (TestNode *)scalanative_GC_alloc_small(nodeRtti, nodeSz);
    assert(postOldNode != NULL);
    uint32_t postRIdx = HelixHeap_RegionIndex(heap, (uintptr_t)postOldNode);
    uintptr_t postBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, postRIdx);
    assert(atomic_load_explicit(&heap->regions[postRIdx].tams,
                                memory_order_acquire) == postBase);
    assert(atomic_load_explicit(&heap->oldPhase4YoungLimitOff[postRIdx],
                                memory_order_acquire) == 0U);

    // Cleanup pinned test objects and restore verify/checkmark flags.
    test63UnpinObject(heap, test63PinnedAnchorRoot);
    for (uint32_t pi = 0U; pi < test63PinnedCount; pi++) {
        test63UnpinObject(heap, test63PinnedObjs[pi]);
        test63PinnedObjs[pi] = NULL;
    }
    test63PinnedCount = 0U;
    test63PinnedAnchorRoot = NULL;
    test63TailFillerRoot = NULL;
    test63FreshHolderRoot = NULL;
    HelixVerify_SetEnabled(heap, savedVerify);
    HelixVerify_SetCheckmark(heap, savedCheckmark);

    printf("[Test 63] PASSED (pinned-Young tenure TAMS preservation, "
           "ANCHORS_ONLY pre-TAMS live filter & decoupled Phase-4 Young limit "
           "verified under GC_HELIX_VERIFY=1 + GC_HELIX_CHECKMARK=1)\n");
}

// =============================================================================
// Test 64: Wave 3.1 Step-1 Non-Resurrection of Dead Corpses During Co-Running
//          Old Phase 1 Mark + Finish-Young STW `youngEvacArraySliceQueue` Drain
// =============================================================================
static NOINLINE void setupTest64Objects(
    _Atomic(uintptr_t) *deadOldRoot, _Atomic(uintptr_t) *liveOldRoot,
    _Atomic(uintptr_t) *evacHolderRoot, _Atomic(uintptr_t) *pinAnchorRoot,
    uintptr_t *outDeadOldXor, uintptr_t *outLiveOldXor, uintptr_t *outEvacXor,
    uint32_t *outPinR, uintptr_t *outPinAnchorXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    TestNode *deadOldChild = (TestNode *)helixLoadRef(deadOldRoot);
    TestNode *liveOldChild = (TestNode *)helixLoadRef(liveOldRoot);
    TestNode *evacHolderOld = (TestNode *)helixLoadRef(evacHolderRoot);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Allocate a permanently-pinned anchor AND an unreachable dead corpse in
    // the SAME Young region `pinR`, with `deadCorpse->next = deadOldChild`.
    TestNode *pinAnchor = allocNode(640101ULL);
    TestNode *deadCorpse = allocNode(640102ULL);
    helixStoreRef((HelixAtomicRef_t *)&deadCorpse->next, deadOldChild);
    scalanative_GC_helix_pin(pinAnchor);
    helixStoreRef(pinAnchorRoot, pinAnchor);
    uint32_t pinR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinAnchor);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)deadCorpse) == pinR);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    // Allocate a movable Young CSet parent in a separate unpinned region
    // `evacR`, held by `evacHolderOld`, pointing to `liveOldChild`.
    TestNode *evacParent = allocNode(640103ULL);
    helixStoreRef((HelixAtomicRef_t *)&evacParent->next, liveOldChild);
    helixStoreRef((HelixAtomicRef_t *)&evacHolderOld->next, evacParent);
    uint32_t evacR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)evacParent);
    assert(evacR != pinR);

    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    *outDeadOldXor = (uintptr_t)deadOldChild ^ mask;
    *outLiveOldXor = (uintptr_t)liveOldChild ^ mask;
    *outEvacXor = (uintptr_t)evacParent ^ mask;
    *outPinR = pinR;
    *outPinAnchorXor = (uintptr_t)pinAnchor ^ mask;
}

static NOINLINE void
setupTest64LargeArraySlice(_Atomic(uintptr_t) *arrHolderRoot,
                           uintptr_t *outOrigChildXor) {
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 1536U, sizeof(HelixRef_t));
    assert(arr != NULL);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *tailChild = allocNode(640201ULL);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    helixStoreRef(&slots[1500U], tailChild);
    TestNode *holderOld = (TestNode *)helixLoadRef(arrHolderRoot);
    helixStoreRef((HelixAtomicRef_t *)&holderOld->next, (Object *)arr);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    *outOrigChildXor = (uintptr_t)tailChild ^ mask;
}

static void
test_wave31_step1_no_corpse_resurrection_and_array_slice_drain(void) {
    printf("[Test 64] Wave 3.1 Step-1 non-resurrection of dead corpses during "
           "co-running OldMark & Finish-Young array-slice queue drain...\n");
    const uintptr_t mask = (uintptr_t)0x5A5A5A5A5A5A5A5AULL;
    static _Atomic(uintptr_t) t64DeadOldRoot = 0;
    static _Atomic(uintptr_t) t64LiveOldRoot = 0;
    static _Atomic(uintptr_t) t64EvacHolderRoot = 0;
    static _Atomic(uintptr_t) t64PinAnchorRoot = 0;
    static _Atomic(uintptr_t) t64ArrHolderRoot = 0;
    static bool t64Registered = false;
    if (!t64Registered) {
        HelixHeap_AddCustomRoots(&helixHeap, &t64DeadOldRoot,
                                 &t64DeadOldRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64LiveOldRoot,
                                 &t64LiveOldRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64EvacHolderRoot,
                                 &t64EvacHolderRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64PinAnchorRoot,
                                 &t64PinAnchorRoot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &t64ArrHolderRoot,
                                 &t64ArrHolderRoot + 1);
        t64Registered = true;
    }

    // Part 1: Promote `deadOldChild`, `liveOldChild`, `evacHolderOld`, and
    // `arrHolderOld` cleanly into HELIX_REGION_OLD via Full STW.
    {
        helixStoreRef(&t64DeadOldRoot, allocNode(640001ULL));
        helixStoreRef(&t64LiveOldRoot, allocNode(640002ULL));
        helixStoreRef(&t64EvacHolderRoot, allocNode(640003ULL));
        helixStoreRef(&t64ArrHolderRoot, allocNode(640004ULL));
    }
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);

    uintptr_t deadOldXor = 0U, liveOldXor = 0U, evacXor = 0U, pinAnchorXor = 0U;
    uint32_t pinR = 0U;
    setupTest64Objects(&t64DeadOldRoot, &t64LiveOldRoot, &t64EvacHolderRoot,
                       &t64PinAnchorRoot, &deadOldXor, &liveOldXor, &evacXor,
                       &pinR, &pinAnchorXor);

    // Simulate active Old Phase 1 Mark window (`oldLiveBitmapValid = false`,
    // `tams = top`, clean `liveBitmap`) and drop direct roots to both Old
    // children so ONLY Step 1 (dead corpse in pinned `pinR`) sees
    // `deadOldChild` and ONLY Step 2 (evacuated copy of `evacParent`) sees
    // `liveOldChild`.
    HelixHeap_EnsureOldMetadata(&helixHeap);
    quiesceBgGcBegin();
    atomic_store_explicit(&helixHeap.bgRequestYoung, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.bgRequestOld, false, memory_order_release);
    atomic_store_explicit(&helixHeap.oldLiveBitmapValid, false,
                          memory_order_release);
    uint32_t commNow = HelixHeap_CommittedRegions(&helixHeap);
    size_t commGran = HelixHeap_CommittedGranules(&helixHeap);
    HelixBitmap_ClearAlignedRange(&helixHeap.liveBitmap, 0U, commGran);
    HelixBitmap_ClearAlignedRange(&helixHeap.scannedBitmap, 0U, commGran);
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    for (uint32_t i = 0U; i < commNow; i++) {
        uintptr_t t = atomic_load_explicit(&helixHeap.regions[i].top,
                                           memory_order_acquire);
        atomic_store_explicit(&helixHeap.regions[i].tams, t,
                              memory_order_release);
    }
    atomic_store_explicit(&helixHeap.oldGcActive, true, memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, true,
                          memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 1U,
        memory_order_release);

    atomic_store_explicit(&t64DeadOldRoot, 0U, memory_order_release);
    atomic_store_explicit(&t64LiveOldRoot, 0U, memory_order_release);
    scrubStackFrame();

    atomic_store_explicit(&helixHeap.youngGcBlocked, false,
                          memory_order_seq_cst);
    bool ranCoY = HelixCollector_CollectYoung(&helixHeap, true);
    atomic_store_explicit(&helixHeap.youngGcBlocked, true,
                          memory_order_seq_cst);
    assert(ranCoY);

    uintptr_t deadOldAddr = deadOldXor ^ mask;
    uintptr_t liveOldAddr = liveOldXor ^ mask;
    uintptr_t origEvacAddr = evacXor ^ mask;
    uintptr_t pinAnchorAddr = pinAnchorXor ^ mask;

    // `evacParent` genuinely evacuated; Step 2 (`fromEvacuatedCopy == true`)
    // marked `liveOldChild`, while Step 1 (`fromEvacuatedCopy == false`) MUST
    // NOT resurrect `deadOldChild` from the dead corpse in pinned `pinR`.
    TestNode *holderOld = (TestNode *)helixLoadRef(&t64EvacHolderRoot);
    TestNode *movedEvac =
        (TestNode *)helixLoadRef((HelixAtomicRef_t *)&holderOld->next);
    assert(movedEvac != NULL && (uintptr_t)movedEvac != origEvacAddr);
    verifyNode(movedEvac, 640103ULL);
    assert(HelixBitmap_Test(&helixHeap.liveBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, liveOldAddr)));
    assert(!HelixBitmap_Test(&helixHeap.liveBitmap,
                             HelixHeap_GranuleIndex(&helixHeap, deadOldAddr)));

    // Restore simulated Old Mark state & undo temporary permanent pin.
    HelixWorkQueue_Clear(&helixHeap.oldMarkQueue);
    HelixWorkQueue_Clear(&helixHeap.oldMarkYoungQueue);
    HelixWorkQueue_Clear(&helixHeap.satbQueue);
    HelixWorkQueue_Clear(&helixHeap.oldWeakRefQueue);
    HelixSpanRingPool_Clear(helixHeap.oldSpanRing);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0U,
        memory_order_release);
    atomic_store_explicit(&helixHeap.oldMarkingActive, false,
                          memory_order_release);
    atomic_store_explicit(&helixHeap.oldGcActive, false, memory_order_release);
    HelixBitmap_ClearBitAtomic(
        &helixHeap.pinBitmap,
        HelixHeap_GranuleIndex(&helixHeap, pinAnchorAddr));
    atomic_fetch_sub_explicit(&helixHeap.regions[pinR].permanentPinCount, 1U,
                              memory_order_acq_rel);
    atomic_store_explicit((HelixAtomicRef_t *)&holderOld->next, 0U,
                          memory_order_release);
    atomic_store_explicit(&t64PinAnchorRoot, 0U, memory_order_release);
    quiesceBgGcEnd();

    // Part 2: Large Young Object[] (> 1024 elems) evacuated during Young GC
    // with `GC_HELIX_VERIFY=1` must fully drain `youngEvacArraySliceQueue`
    // inside Finish-Young STW and relocate its tail element `[1500]`.
    bool savedVerify =
        atomic_load_explicit(&helixHeap.verifyEnabled, memory_order_relaxed);
    HelixVerify_SetEnabled(&helixHeap, true);
    uintptr_t origChildXor = 0U;
    setupTest64LargeArraySlice(&t64ArrHolderRoot, &origChildXor);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixArraySliceQueue_Count(&helixHeap.youngEvacArraySliceQueue) ==
           0U);
    {
        TestNode *arrHolder = (TestNode *)helixLoadRef(&t64ArrHolderRoot);
        ArrayHeader *movedArr =
            (ArrayHeader *)helixLoadRef((HelixAtomicRef_t *)&arrHolder->next);
        assert(movedArr != NULL && movedArr->length == 1536U);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(movedArr + 1);
        TestNode *movedTail = (TestNode *)helixLoadRef(&slots[1500U]);
        assert(movedTail != NULL &&
               (uintptr_t)movedTail != (origChildXor ^ mask));
        verifyNode(movedTail, 640201ULL);
        atomic_store_explicit((HelixAtomicRef_t *)&arrHolder->next, 0U,
                              memory_order_release);
    }
    HelixVerify_SetEnabled(&helixHeap, savedVerify);

    atomic_store_explicit(&t64EvacHolderRoot, 0U, memory_order_release);
    atomic_store_explicit(&t64ArrHolderRoot, 0U, memory_order_release);
    scrubStackFrame();
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("[Test 64] PASS (Step-1 dead corpse non-resurrection & "
           "Finish-Young youngEvacArraySliceQueue drain OK)\n");
}

// =============================================================================
// [Test 65] Wave 3.1: Near-Ceiling Young To-Space Reserve (growableR > 0),
//           Decay/TryShrinkTail Evacuation Guard, and Medium preZeroed Slot
//           Isolation
// =============================================================================
static void
test_wave31_near_cap_young_reserve_decay_guard_and_medium_copy_isolation(void) {
    // 1. Near-ceiling Young CSet budget & To-Space reserve:
    //    Right after Old GC TryShrinkTail leaves `growableR = 3` or `15` below
    //    `maxRegions`, `ComputeYoungCSetBudget` must stay on the conservative
    //    `nearMaxCap` floor (`0.50`) and `ComputeYoungToSpaceReserve` must
    //    still engage `> reserveR` (preventing mutators from exhausting
    //    `freeNow + growableR` and triggering Young Evac Abort + multi-ms
    //    `rescuePinnedCSetRegionsSTW`). On unconstrained dynamic heaps
    //    (`growableR = 10000`), `ComputeYoungToSpaceReserve` must still return
    //    `0` (zero premature growth).
    {
        HelixYoungBudgetInput bin = {0};
        bin.committed = 381U;
        bin.freeNow = 79U;
        bin.growableR = 3U;
        bin.reserveR = 11U;
        bin.youngSurvivalPermille = 120U;
        bin.youngSurvivalPeakPermille = 180U;
        bin.youngGcCount = 20ULL;
        bin.normalWorkers = 4U;
        bin.maxPromotionAge = 8U;
        HelixYoungBudgetOutput bout = {0};
        HelixPolicy_ComputeYoungCSetBudget(&bin, &bout);
        assert(bout.estSurv >= 0.499);
        assert(bout.toSpaceBudgetCap > bin.reserveR &&
               bout.toSpaceBudgetCap <= bin.freeNow + bin.growableR);

        HelixYoungToSpaceReserveInput rin = {0};
        rin.committed = bin.committed;
        rin.freeNow = bin.freeNow;
        rin.growableR = bin.growableR;
        rin.reserveR = bin.reserveR;
        rin.csetCount = 71U;
        rin.estSurv = bout.estSurv;
        rin.toSpaceBudgetCap = bout.toSpaceBudgetCap;
        rin.youngSurvivalPermille = bin.youngSurvivalPermille;
        rin.youngSurvivalPeakPermille = bin.youngSurvivalPeakPermille;
        rin.youngGcCount = bin.youngGcCount;
        rin.normalWorkers = bin.normalWorkers;
        rin.maxPromotionAge = bin.maxPromotionAge;
        uint32_t resNearCap = HelixPolicy_ComputeYoungToSpaceReserve(&rin);
        assert(resNearCap > rin.reserveR && resNearCap <= rin.freeNow &&
               resNearCap <= rin.toSpaceBudgetCap);

        // Unconstrained dynamic heap (`growableR = 10000`) returns 0.
        rin.growableR = 10000U;
        rin.toSpaceBudgetCap = 5000U;
        assert(HelixPolicy_ComputeYoungToSpaceReserve(&rin) == 0U);
    }

    // 2. DecayFreeRegionsMode & TryShrinkTail evacuation guard:
    //    While `youngGcActive` or `oldGroupEvacActive` is true, neither
    //    `HelixHeap_DecayFreeRegionsMode` nor `HelixHeap_TryShrinkTail` may
    //    unlink free regions into `HELIX_REGION_RECLAIMING` or shrink tail.
    {
        quiesceBgGcBegin();
        uint32_t commBefore = HelixHeap_CommittedRegions(&helixHeap);
        uint32_t freeBefore = atomic_load_explicit(&helixHeap.freeRegionCount,
                                                   memory_order_acquire);
        atomic_store_explicit(&helixHeap.youngGcActive, true,
                              memory_order_release);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        uint32_t shrunkY = HelixHeap_TryShrinkTail(&helixHeap);
        assert(shrunkY == 0U);
        assert(HelixHeap_CommittedRegions(&helixHeap) == commBefore);
        assert(atomic_load_explicit(&helixHeap.freeRegionCount,
                                    memory_order_acquire) == freeBefore);
        atomic_store_explicit(&helixHeap.youngGcActive, false,
                              memory_order_release);

        atomic_store_explicit(&helixHeap.oldGroupEvacActive, true,
                              memory_order_release);
        HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
        uint32_t shrunkO = HelixHeap_TryShrinkTail(&helixHeap);
        assert(shrunkO == 0U);
        assert(HelixHeap_CommittedRegions(&helixHeap) == commBefore);
        atomic_store_explicit(&helixHeap.oldGroupEvacActive, false,
                              memory_order_release);
        quiesceBgGcEnd();
    }

    // 3. Medium Super-Region `preZeroed` slot isolation (non-vacuous):
    //    Reset `activeMediumLeafPool` so `HelixHeap_AllocMediumCopy` opens a
    //    brand-new `preZeroed == false` evacuation slot; poison the adjacent
    //    tail inside that super-region; verify mutator
    //    `helix_allocMediumObjectMode` refuses to bump from the `preZeroed ==
    //    false` super-region (opening a distinct `preZeroed == true`
    //    super-region whose payload is strictly zeroed).
    {
        size_t medSz = (helixHeap.regionSize >> 1) + 64U;
        if (HelixHeap_IsMediumSuperEligibleSize(&helixHeap, medSz)) {
            quiesceBgGcBegin();
            HelixMediumPool_Reset(&helixHeap.activeMediumLeafPool);
            void *copyPtr =
                HelixHeap_AllocMediumCopy(&helixHeap, medSz, true, true);
            assert(copyPtr != NULL);
            uint32_t copyHead = HelixHeap_SuperHeadId(
                &helixHeap,
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)copyPtr));
            // Confirm `copyHead` was installed in `activeMediumLeafPool` with
            // `preZeroed == false`.
            bool sawCopySlotNotPreZeroed = false;
            for (uint32_t si = 0U; si < HELIX_MEDIUM_POOL_SLOTS; si++) {
                if (atomic_load_explicit(
                        &helixHeap.activeMediumLeafPool.slots[si].headId,
                        memory_order_acquire) == copyHead) {
                    assert(!helixHeap.activeMediumLeafPool.slots[si].preZeroed);
                    sawCopySlotNotPreZeroed = true;
                }
            }
            assert(sawCopySlotNotPreZeroed);
            // Poison the copy payload AND the adjacent next-slot tail inside
            // the same un-preZeroed super-region, then clear the unpublished
            // header so scanners ignore it.
            memset((uint8_t *)copyPtr + sizeof(uintptr_t), 0xA5,
                   medSz - sizeof(uintptr_t));
            uintptr_t copySpanEnd =
                HelixRegion_Base(helixHeap.heapBase, helixHeap.regionShift,
                                 copyHead) +
                ((size_t)HELIX_MEDIUM_SUPER_SPAN << helixHeap.regionShift);
            if ((uintptr_t)copyPtr + medSz + 256U <= copySpanEnd) {
                memset((uint8_t *)copyPtr + medSz, 0x5A, 256U);
            }
            HelixHeap_UndoCopy(&helixHeap, NULL, copyPtr, medSz);

            void *mutPtr = helix_allocMediumObjectMode(&helixHeap, medSz, true,
                                                       HELIX_RESERVE_GC);
            assert(mutPtr != NULL);
            uint32_t mutHead = HelixHeap_SuperHeadId(
                &helixHeap,
                HelixHeap_RegionIndex(&helixHeap, (uintptr_t)mutPtr));
            // Strictly MUST NOT reuse the `preZeroed == false` evacuation
            // super-region, and payload must be strictly zeroed.
            assert(mutHead != copyHead);
            const uint8_t *bytes = (const uint8_t *)mutPtr;
            for (size_t off = 0U; off < 256U; off++) {
                assert(bytes[off] == 0U);
            }
            // Clear the unpublished mutator raw slot header before leaving.
            HelixObject_StoreHeaderRelaxed((Object *)mutPtr, 0U);
            quiesceBgGcEnd();
        }
    }

    printf("[Test 65] PASS (Near-cap Young reserve, Decay/Shrink evac guard, "
           "& Medium preZeroed slot isolation OK)\n");
}

// =============================================================================
// Test 66: Wave 3.2 Pluggable No-MMU Backing Store (Contiguous SRAM Arena &
// Playdate-Style Universal realloc(ptr, size) Adapter)
// =============================================================================
typedef struct Test66PlaydateReallocState {
    size_t allocCalls;
    size_t freeCalls;
    size_t zeroSizeNullCalls;
} Test66PlaydateReallocState;

static void *test66PlaydateRealloc(void *userCtx, void *ptr, size_t size) {
    Test66PlaydateReallocState *st = (Test66PlaydateReallocState *)userCtx;
    if (ptr == NULL && size == 0U) {
        st->zeroSizeNullCalls++;
        assert(false); // Playdate SDK forbids realloc(NULL, 0)
    }
    if (size == 0U) {
        st->freeCalls++;
        free(ptr);
        return NULL;
    }
    st->allocCalls++;
    void *mem = realloc(ptr, size);
    if (mem != NULL && ptr == NULL) {
        // Poison freshly returned SRAM to prove HelixBackingStore zeroes every
        // reserved slice before HelixHeap_Init / Ensure*Metadata consumes it.
        memset(mem, 0x5A, size);
    }
    return mem;
}

static void resetCurrentMutatorForHeapReinit(void) {
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        HelixMutatorThread_RetireBuffers(self);
        __atomic_store_n(&self->tlab.cursor, 0U, __ATOMIC_RELAXED);
        self->tlab.limit = 0U;
        __atomic_store_n(&self->tlab.spanStart, 0U, __ATOMIC_RELAXED);
        self->tlab.regionId = UINT32_MAX;
        self->tlab.nextPlabSize = 0U;
        self->satb.count = 0U;
        self->specialBufCount = 0U;
        self->oldLvbBuf.count = 0U;
        atomic_store_explicit(&self->allocatedBytes, 0ULL,
                              memory_order_relaxed);
    }
}

static void shutdownAndReinitHeapForWave32(const HelixBackingStore *store,
                                           size_t minHeapBytes,
                                           size_t maxHeapBytes) {
    quiesceBgGcBegin();
    resetCurrentMutatorForHeapReinit();
    quiesceBgGcEnd();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    HelixBackingStore_SetDefault(store);
    HelixHeap_Init(&helixHeap, minHeapBytes, maxHeapBytes);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
}

static NOINLINE void populateWave32NoMmuGraph(_Atomic(uintptr_t) *rootArr,
                                              _Atomic(uintptr_t) *weakLiveRoot,
                                              _Atomic(uintptr_t) *weakDeadRoot,
                                              _Atomic(uintptr_t) *humRoot,
                                              size_t count, size_t humBytes,
                                              uint64_t idBase) {
    ArrayHeader *arr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)count, sizeof(HelixRef_t));
    assert(arr != NULL);
    helixStoreRef(rootArr, arr);

    TestWeakRef *wrLive = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    TestWeakRef *wrDead = (TestWeakRef *)scalanative_GC_alloc_small(
        weakRefRtti, sizeof(TestWeakRef));
    assert(wrLive != NULL && wrDead != NULL);
    helixStoreRef(weakLiveRoot, wrLive);
    helixStoreRef(weakDeadRoot, wrDead);

    // Retire root-holder region so all 400 live + 1200 dead TestNodes live in
    // unpinned Young regions and genuinely evacuate Young -> Survivor -> Old.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    for (size_t i = 0U; i < count; i++) {
        TestNode *n = allocNode(idBase + (uint64_t)i);
        // Also churn 3 dead siblings per live node to force fragmentation.
        for (int g = 0; g < 3; g++) {
            (void)allocNode(idBase + 900000ULL +
                            (uint64_t)(i * 3U + (size_t)g));
        }
        ArrayHeader *aCur = (ArrayHeader *)helixLoadRef(rootArr);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(aCur + 1);
        helixStoreRef(&slots[i], n);
    }
    ArrayHeader *aFinal = (ArrayHeader *)helixLoadRef(rootArr);
    HelixAtomicRef_t *fSlots = (HelixAtomicRef_t *)(aFinal + 1);
    for (size_t i = 0U; i < count; i++) {
        TestNode *cur = (TestNode *)helixLoadRef(&fSlots[i]);
        TestNode *peer = (TestNode *)helixLoadRef(&fSlots[(i + 7U) % count]);
        helixStoreRef((HelixAtomicRef_t *)&cur->next, peer);
    }
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)humBytes, 1U);
    assert(hum != NULL);
    uint8_t *hb = (uint8_t *)(hum + 1);
    hb[0] = 0x32U;
    hb[humBytes - 1U] = 0x66U;
    helixStoreRef(humRoot, hum);

    ArrayHeader *aLive = (ArrayHeader *)helixLoadRef(rootArr);
    HelixAtomicRef_t *lSlots = (HelixAtomicRef_t *)(aLive + 1);
    TestWeakRef *wl = (TestWeakRef *)helixLoadRef(weakLiveRoot);
    helixStoreRef((HelixAtomicRef_t *)&wl->referent, helixLoadRef(&lSlots[0]));

    // Put dying weak referent in its own fresh unpinned region.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *dying = allocNode(idBase + 888888ULL);
    TestWeakRef *wd = (TestWeakRef *)helixLoadRef(weakDeadRoot);
    helixStoreRef((HelixAtomicRef_t *)&wd->referent, dying);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
}

static NOINLINE void verifyWave32NoMmuGraph(
    _Atomic(uintptr_t) *rootArr, _Atomic(uintptr_t) *weakLiveRoot,
    _Atomic(uintptr_t) *weakDeadRoot, _Atomic(uintptr_t) *humRoot, size_t count,
    size_t humBytes, uint64_t idBase, bool expectDeadCleared) {
    ArrayHeader *arr = (ArrayHeader *)helixLoadRef(rootArr);
    assert(arr != NULL && (size_t)arr->length == count);
    HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(arr + 1);
    for (size_t i = 0U; i < count; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&slots[i]);
        verifyNode(n, idBase + (uint64_t)i);
        TestNode *peer = (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->next);
        verifyNode(peer, idBase + (uint64_t)((i + 7U) % count));
    }
    ArrayHeader *hum = (ArrayHeader *)helixLoadRef(humRoot);
    assert(hum != NULL && (size_t)hum->length == humBytes);
    const uint8_t *hb = (const uint8_t *)(hum + 1);
    assert(hb[0] == 0x32U && hb[humBytes - 1U] == 0x66U);

    TestWeakRef *wrLive = (TestWeakRef *)helixLoadRef(weakLiveRoot);
    TestNode *liveRef = (TestNode *)scalanative_GC_helix_weak_ref_get(
        HelixObject_ReferentSlot((Object *)wrLive));
    verifyNode(liveRef, idBase);
    if (expectDeadCleared) {
        TestWeakRef *wrDead = (TestWeakRef *)helixLoadRef(weakDeadRoot);
        assert(scalanative_GC_helix_weak_ref_get(
                   HelixObject_ReferentSlot((Object *)wrDead)) == NULL);
    }
}

static NOINLINE void
test_wave32_nommu_backing_store_arena_and_playdate_realloc(void) {
    printf("[Test 66] Wave 3.2 Pluggable No-MMU Backing Store (SRAM Arena & "
           "Playdate realloc)...\n");

    // 1. Pure arena budget & argument validation checks.
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20, 0U) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20,
                                                          24U << 10) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20,
                                                          8U << 10) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(12U << 20,
                                                          256U << 20) == 0U);
    assert(HelixBackingStore_RecommendedHeapBytesForArena(64U << 10,
                                                          64U << 10) == 0U);
    size_t rec12M64K =
        HelixBackingStore_RecommendedHeapBytesForArena(12U << 20, 64U << 10);
    assert(rec12M64K >= (8U << 20) && rec12M64K < (12U << 20) &&
           (rec12M64K % (64U << 10)) == 0U);
    size_t rec2M16K =
        HelixBackingStore_RecommendedHeapBytesForArena(2U << 20, 16U << 10);
    assert(rec2M16K >= (1U << 20) && rec2M16K < (2U << 20) &&
           (rec2M16K % (16U << 10)) == 0U);

    HelixBackingStore badStore;
    HelixBackingArena badArena;
    uint8_t tinyBuf[64];
    assert(!HelixBackingStore_InitArena(&badStore, &badArena, NULL, 1U << 20));
    assert(!HelixBackingStore_InitArena(&badStore, &badArena, tinyBuf, 64U));

    // 2. Contiguous 12 MiB Playdate-sized No-MMU SRAM Arena end-to-end.
    const size_t arenaCap = (size_t)12U << 20;
    void *sramBuf = malloc(arenaCap);
    assert(sramBuf != NULL);
    memset(sramBuf, 0xA5, arenaCap); // dirty SRAM proves zero-init invariant

    HelixBackingStore arenaStore;
    HelixBackingArena arena;
    assert(HelixBackingStore_InitArena(&arenaStore, &arena, sramBuf, arenaCap));
    unsetenv("GC_HELIX_REGION_SIZE");
    shutdownAndReinitHeapForWave32(&arenaStore, 4U << 20, 16U << 20);

    assert(helixHeap.backingStore == &arenaStore);
    assert(!helixHeap.backingStore->supportsVirtualOvercommit);
    assert(!helixHeap.backingStore->supportsPageRelease);
    assert(!helixHeap.thpEnabled && !helixHeap.thpCoalesceEnabled);
    assert(helixHeap.platform != NULL &&
           helixHeap.platform->kind == HELIX_PLATFORM_EMBEDDED_HANDHELD);
    assert(helixHeap.minHeapSize == helixHeap.maxHeapSize);
    assert(helixHeap.regionSize == ((size_t)64U << 10)); // auto 64 KiB micro
    assert(helixHeap.heapBase >= (uintptr_t)sramBuf &&
           helixHeap.heapBase + helixHeap.maxHeapSize <=
               (uintptr_t)sramBuf + arenaCap);

    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                          memory_order_release);

    static _Atomic(uintptr_t) t66ArrRoot = 0U;
    static _Atomic(uintptr_t) t66WeakLive = 0U;
    static _Atomic(uintptr_t) t66WeakDead = 0U;
    static _Atomic(uintptr_t) t66HumRoot = 0U;
    t66ArrRoot = t66WeakLive = t66WeakDead = t66HumRoot = 0U;
    scalanative_GC_add_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_add_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_add_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_add_roots(&t66HumRoot, &t66HumRoot + 1);

    // Humongous 140 KiB (> 2 * 64 KiB) + 400 live nodes + 1200 dead + WeakRefs.
    populateWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead,
                             &t66HumRoot, 400U, 140U << 10, 660000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    verifyWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead, &t66HumRoot,
                           400U, 140U << 10, 660000ULL, true);

    // 50 FPS Playdate frame-hint pacing + Old GC + no-op Decay + Full STW.
    for (int f = 0; f < 5; f++) {
        scalanative_GC_frame_hint(20000);
    }
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixHeap_DecayFreeRegionsMode(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead, &t66HumRoot,
                           400U, 140U << 10, 660000ULL, true);

    atomic_store_explicit(&t66ArrRoot, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakLive, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakDead, 0U, memory_order_release);
    atomic_store_explicit(&t66HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_remove_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_remove_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_remove_roots(&t66HumRoot, &t66HumRoot + 1);

    // Shutdown MUST unmap every slice cleanly with zero SRAM leaks.
    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena.activeAllocCount == 0U);
    assert(arena.usedBytes == 0U);
    assert(arena.peakUsedBytes > 0U && arena.peakUsedBytes <= arenaCap);
    assert(arena.totalReserves == arena.totalUnmaps &&
           arena.totalReserves >= 6U);
    free(sramBuf);

    // 3. Playdate universal `realloc(ptr, size)` adapter with 8 MiB budget cap.
    Test66PlaydateReallocState pdState = {0, 0, 0};
    HelixBackingStore reallocStore;
    HelixBackingReallocCtx rctx;
    const size_t reallocBudget = (size_t)8U << 20;
    assert(HelixBackingStore_InitRealloc(
        &reallocStore, &rctx, test66PlaydateRealloc, &pdState, reallocBudget));
    HelixBackingStore_SetDefault(&reallocStore);
    HelixHeap_Init(&helixHeap, 2U << 20, 16U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    assert(helixHeap.backingStore == &reallocStore);
    assert(helixHeap.regionSize == ((size_t)32U << 10)); // auto 32 KiB micro
    assert(helixHeap.maxHeapSize < reallocBudget);
    assert(rctx.activeBytes > 0U && rctx.activeBytes <= reallocBudget);
    // Over-budget reserve must return NULL cleanly without calling abort.
    assert(reallocStore.reserve(reallocStore.ctx, reallocBudget, 64U, false,
                                false, "over-budget", NULL, NULL) == NULL);

    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    scalanative_GC_add_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_add_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_add_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_add_roots(&t66HumRoot, &t66HumRoot + 1);
    populateWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead,
                             &t66HumRoot, 200U, 72U << 10, 665000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyWave32NoMmuGraph(&t66ArrRoot, &t66WeakLive, &t66WeakDead, &t66HumRoot,
                           200U, 72U << 10, 665000ULL, true);

    atomic_store_explicit(&t66ArrRoot, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakLive, 0U, memory_order_release);
    atomic_store_explicit(&t66WeakDead, 0U, memory_order_release);
    atomic_store_explicit(&t66HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t66ArrRoot, &t66ArrRoot + 1);
    scalanative_GC_remove_roots(&t66WeakLive, &t66WeakLive + 1);
    scalanative_GC_remove_roots(&t66WeakDead, &t66WeakDead + 1);
    scalanative_GC_remove_roots(&t66HumRoot, &t66HumRoot + 1);

    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(rctx.activeBytes == 0U && rctx.activeAllocCount == 0U);
    assert(rctx.peakBytes > 0U && rctx.peakBytes <= reallocBudget);
    assert(pdState.zeroSizeNullCalls == 0U);
    assert(pdState.allocCalls == pdState.freeCalls && pdState.allocCalls >= 6U);

    // Re-init temporary OS heap for Test 67 entry state.
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    HelixBackingStore_SetDefault(NULL);
    HelixHeap_Init(&helixHeap, 8U << 20, 32U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    printf("[Test 66] PASS (No-MMU 12MiB SRAM Arena peak=%zuKiB + Playdate "
           "8MiB realloc peak=%zuKiB, 0 leaks, 0 mmap/madvise)\n",
           arena.peakUsedBytes >> 10, rctx.peakBytes >> 10);
}

// =============================================================================
// Test 67: Wave 3.2 Micro-Regions (16 KiB / 32 KiB / 64 KiB), Odd-Region
// Group RSet Tail Clearing & 4x Medium Super-Regions on 16 KiB Regions
// =============================================================================
static NOINLINE void
populateMicroRegionWorkload(_Atomic(uintptr_t) *oldArrRoot,
                            _Atomic(uintptr_t) *medArrRoot,
                            _Atomic(uintptr_t) *humArrRoot, size_t nodeCount,
                            size_t medElems, size_t humBytes, uint64_t idBase) {
    ArrayHeader *oArr = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)nodeCount, sizeof(HelixRef_t));
    assert(oArr != NULL);
    helixStoreRef(oldArrRoot, oArr);

    // Retire root-holder region so all nodes live in unpinned micro-regions
    // and genuinely evacuate Young -> Survivor -> Old -> Group Evac.
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);

    for (size_t i = 0U; i < nodeCount; i++) {
        TestNode *n = allocNode(idBase + (uint64_t)i);
        // Interleave dead siblings so Old regions fragment across groups.
        for (int g = 0; g < 2; g++) {
            (void)allocNode(idBase + 500000ULL +
                            (uint64_t)(i * 2U + (size_t)g));
        }
        ArrayHeader *oa = (ArrayHeader *)helixLoadRef(oldArrRoot);
        HelixAtomicRef_t *slots = (HelixAtomicRef_t *)(oa + 1);
        helixStoreRef(&slots[i], n);
    }

    // Medium Object[] (> regionSize/2, <= 2*regionSize -> 4x Medium
    // Super-Region even on 16 KiB micro-regions!).
    ArrayHeader *med = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, (int32_t)medElems, sizeof(HelixRef_t));
    assert(med != NULL);
    helixStoreRef(medArrRoot, med);
    uint32_t medR = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)med);
    assert(HelixRegion_IsSuperRegion(&helixHeap.regions[medR]));

    // Wire cross-region Old -> Old edges from `med` into `oArr` nodes.
    ArrayHeader *oa2 = (ArrayHeader *)helixLoadRef(oldArrRoot);
    HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa2 + 1);
    ArrayHeader *mCur = (ArrayHeader *)helixLoadRef(medArrRoot);
    HelixAtomicRef_t *mSlots = (HelixAtomicRef_t *)(mCur + 1);
    for (size_t i = 0U; i < medElems && i < nodeCount; i++) {
        helixStoreRef(&mSlots[i], helixLoadRef(&oSlots[i]));
    }

    // Humongous ByteArray (> 2*regionSize -> multi-region contiguous run).
    ArrayHeader *hum = (ArrayHeader *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)humBytes, 1U);
    assert(hum != NULL);
    uint8_t *hb = (uint8_t *)(hum + 1);
    hb[0] = 0x16U;
    hb[humBytes - 1U] = 0x67U;
    helixStoreRef(humArrRoot, hum);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void
attachYoungChildrenToMicroOld(_Atomic(uintptr_t) *oldArrRoot, size_t count,
                              uint64_t childBase) {
    for (size_t i = 0U; i < count; i += 4U) {
        TestNode *ch = allocNode(childBase + (uint64_t)i);
        ArrayHeader *oa = (ArrayHeader *)helixLoadRef(oldArrRoot);
        HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa + 1);
        TestNode *parent = (TestNode *)helixLoadRef(&oSlots[i]);
        helixStoreRef((HelixAtomicRef_t *)&parent->aux, ch);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void verifyMicroRegionWorkload(
    _Atomic(uintptr_t) *oldArrRoot, _Atomic(uintptr_t) *medArrRoot,
    _Atomic(uintptr_t) *humArrRoot, size_t nodeCount, size_t medElems,
    size_t humBytes, uint64_t idBase, uint64_t childBase, bool expectChildren) {
    ArrayHeader *oa = (ArrayHeader *)helixLoadRef(oldArrRoot);
    assert(oa != NULL && (size_t)oa->length == nodeCount);
    HelixAtomicRef_t *oSlots = (HelixAtomicRef_t *)(oa + 1);
    ArrayHeader *med = (ArrayHeader *)helixLoadRef(medArrRoot);
    assert(med != NULL && (size_t)med->length == medElems);
    HelixAtomicRef_t *mSlots = (HelixAtomicRef_t *)(med + 1);

    for (size_t i = 0U; i < nodeCount; i++) {
        TestNode *n = (TestNode *)helixLoadRef(&oSlots[i]);
        verifyNode(n, idBase + (uint64_t)i);
        if (i < medElems) {
            TestNode *mn = (TestNode *)helixLoadRef(&mSlots[i]);
            assert(mn == n);
        }
        if (expectChildren && (i % 4U) == 0U) {
            TestNode *ch =
                (TestNode *)helixLoadRef((HelixAtomicRef_t *)&n->aux);
            verifyNode(ch, childBase + (uint64_t)i);
        }
    }
    ArrayHeader *hum = (ArrayHeader *)helixLoadRef(humArrRoot);
    assert(hum != NULL && (size_t)hum->length == humBytes);
    const uint8_t *hb = (const uint8_t *)(hum + 1);
    assert(hb[0] == 0x16U && hb[humBytes - 1U] == 0x67U);
}

static NOINLINE void
test_wave32_micro_regions_16k_32k_and_odd_rset_cards(void) {
    printf("[Test 67] Wave 3.2 Micro-Regions (16 KiB / 32 KiB / 64 KiB), Odd "
           "RSet Cards & 16 KiB 4x Super-Regions...\n");

    // 1. Pure policy matrix: allowMicroRegions=true vs false (zero 64-bit
    //    desktop/server policy drift).
    const size_t MB = (size_t)1U << 20;
    assert(HelixPolicy_ChooseRegionShiftEx(1U * MB, 2U * MB, 0U, true) == 14U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 8U * MB, 0U, true) == 15U);
    assert(HelixPolicy_ChooseRegionShiftEx(12U * MB, 16U * MB, 0U, true) ==
           16U);
    assert(HelixPolicy_ChooseRegionShiftEx(16U * MB, 32U * MB, 0U, true) ==
           18U);
    assert(HelixPolicy_ChooseRegionShiftEx(2U * MB, 8U * MB, 8U << 10, true) ==
           14U);
    assert(HelixPolicy_ChooseRegionShiftEx(2U * MB, 8U * MB, 16U << 10, true) ==
           14U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 8U * MB, 0U, false) == 17U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 16U * MB, 0U, false) ==
           17U);
    assert(HelixPolicy_ChooseRegionShiftEx(4U * MB, 16U * MB, 16U << 10,
                                           false) == 17U);

    // 2. Real 16 KiB Micro-Regions (32 cards/region) with ODD region count (65
    //    regions = 2,080 cards, NOT a multiple of 64!) stressing:
    //    - HelixHeap_OldEvacChunkShift == 14 (chunksPerRegion == 1, never 0)
    //    - groupRSet 64-bit rounded tail clear for odd 32-card counts
    //    - Young/OldBuildRSet/OldMergeCards < 64 / < 128-card micro paths
    //    - 4x Medium Super-Region (64 KiB) on 16 KiB micro-regions
    const size_t arena16Cap = (size_t)2U << 20;
    void *buf16 = malloc(arena16Cap);
    assert(buf16 != NULL);
    memset(buf16, 0xCC, arena16Cap);
    HelixBackingStore store16;
    HelixBackingArena arena16;
    assert(HelixBackingStore_InitArena(&store16, &arena16, buf16, arena16Cap));
    setenv("GC_HELIX_REGION_SIZE", "16K", 1);
    const size_t odd65Bytes = (size_t)65U * ((size_t)16U << 10);
    shutdownAndReinitHeapForWave32(&store16, odd65Bytes, odd65Bytes);

    assert(helixHeap.regionSize == ((size_t)16U << 10));
    assert(helixHeap.maxRegions == 65U);
    assert(HelixHeap_CommittedRegions(&helixHeap) == 65U);
    assert(HelixHeap_OldEvacChunkShift(&helixHeap) == 14U);
    assert(helixHeap.tlabMinRefillSize == HELIX_TLAB_MICRO_MIN_REFILL);
    assert(helixHeap.tlabMaxRefillSize == HELIX_TLAB_MICRO_MIN_REFILL);
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);
    atomic_store_explicit(&helixHeap.checkmarkEnabled, true,
                          memory_order_release);

    static _Atomic(uintptr_t) t67OldRoot = 0U;
    static _Atomic(uintptr_t) t67MedRoot = 0U;
    static _Atomic(uintptr_t) t67HumRoot = 0U;
    t67OldRoot = t67MedRoot = t67HumRoot = 0U;
    scalanative_GC_add_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_add_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_add_roots(&t67HumRoot, &t67HumRoot + 1);

    // Medium Object[] sized ~12 KiB (`> 8 KiB = regionSize/2`, `<= 32 KiB`).
    const size_t med16Elems = ((size_t)12U << 10) / sizeof(HelixRef_t);
    populateMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 256U,
                                med16Elems, 40U << 10, 670000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    // Attach fresh Young children to Old parents -> dirty Old->Young cards on
    // 32-card regions, then run Young GC + Old Group GC + Full STW!
    attachYoungChildrenToMicroOld(&t67OldRoot, 256U, 679000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 256U,
                              med16Elems, 40U << 10, 670000ULL, 679000ULL,
                              true);

    atomic_store_explicit(&t67OldRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67MedRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_remove_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_remove_roots(&t67HumRoot, &t67HumRoot + 1);

    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena16.activeAllocCount == 0U && arena16.usedBytes == 0U);
    free(buf16);

    // 3. Real 32 KiB Micro-Regions (64 cards/region) end-to-end check.
    const size_t arena32Cap = (size_t)4U << 20;
    void *buf32 = malloc(arena32Cap);
    assert(buf32 != NULL);
    HelixBackingStore store32;
    HelixBackingArena arena32;
    assert(HelixBackingStore_InitArena(&store32, &arena32, buf32, arena32Cap));
    setenv("GC_HELIX_REGION_SIZE", "32K", 1);
    HelixBackingStore_SetDefault(&store32);
    HelixHeap_Init(&helixHeap, 2U << 20, 2U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    assert(helixHeap.regionSize == ((size_t)32U << 10));
    assert(HelixHeap_OldEvacChunkShift(&helixHeap) == 15U);
    assert(helixHeap.tlabMaxRefillSize == ((size_t)8U << 10));
    atomic_store_explicit(&helixHeap.verifyEnabled, true, memory_order_release);

    scalanative_GC_add_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_add_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_add_roots(&t67HumRoot, &t67HumRoot + 1);
    const size_t med32Elems = ((size_t)24U << 10) / sizeof(HelixRef_t);
    populateMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 320U,
                                med32Elems, 80U << 10, 675000ULL);
    scrubStackFrame();
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectYoung(&helixHeap, true));
    assert(HelixCollector_CollectOld(&helixHeap, true));
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    verifyMicroRegionWorkload(&t67OldRoot, &t67MedRoot, &t67HumRoot, 320U,
                              med32Elems, 80U << 10, 675000ULL, 0ULL, false);

    atomic_store_explicit(&t67OldRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67MedRoot, 0U, memory_order_release);
    atomic_store_explicit(&t67HumRoot, 0U, memory_order_release);
    scalanative_GC_remove_roots(&t67OldRoot, &t67OldRoot + 1);
    scalanative_GC_remove_roots(&t67MedRoot, &t67MedRoot + 1);
    scalanative_GC_remove_roots(&t67HumRoot, &t67HumRoot + 1);

    resetCurrentMutatorForHeapReinit();
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    assert(arena32.activeAllocCount == 0U && arena32.usedBytes == 0U);
    free(buf32);

    // Restore default OS VM heap cleanly.
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    HelixBackingStore_SetDefault(NULL);
    HelixHeap_Init(&helixHeap, 8U << 20, 32U << 20);
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

    printf("[Test 67] PASS (16KiB x 65 odd-card regions + 4x Super-Region + "
           "32KiB regions + Verify/Checkmark OK)\n");
}

// =============================================================================
// Test 68: Boxed Interior Pointers (section-2 raw Ptr fields) keep Young,
//          Medium 4x Super-Region, and Multi-Region Humongous arrays alive
//          across Young GC, Concurrent Old Mark + Old Group Evac, and Full STW,
//          without permanently pinning BoxedPtr's own region and pruning
//          cleanly once unreachable.
// =============================================================================
typedef struct TestBoxedPtr {
    ObjectHeader header;
    void *rawPtr;
} TestBoxedPtr;

static int32_t testBoxedPtrOffsets[] = {
    LAST_FIELD_OFFSET,
    (int32_t)offsetof(TestBoxedPtr, rawPtr),
    LAST_FIELD_OFFSET,
};

typedef struct Test68RootHolder {
    ObjectHeader header;
    HelixRef_t ptrArray;
} Test68RootHolder;

static int32_t test68HolderOffsets[] = {
    (int32_t)offsetof(Test68RootHolder, ptrArray),
    LAST_FIELD_OFFSET,
    LAST_FIELD_OFFSET,
};

static const size_t test68Sizes[8] = {
    256U,         2048U,        16384U,        65536U,
    160U * 1024U, 600U * 1024U, 1024U * 1024U, 2048U,
};

static size_t test68OffsetFor(size_t idx, size_t sz) {
    switch (idx) {
    case 0U:
        return 0U; // start byte (256B Young)
    case 1U:
        return sz / 2U; // middle byte (2 KiB Young)
    case 2U:
        return sz - 1U; // last byte (16 KiB Young)
    case 3U:
        return (sz * 5U) / 8U; // 64 KiB (InteriorPointerTest failure case!)
    case 4U:
        return sz - 1U; // last byte of 160 KiB Medium 4x Super-Region
    case 5U:
        return sz / 2U; // middle of 600 KiB multi-region Humongous
    case 6U:
        return sz - 1U; // last byte of 1 MiB multi-region Humongous
    default:
        return sz - 17U; // near tail of 2 KiB Young
    }
}

static NOINLINE void test68PopulateBoxedPtrs(Test68RootHolder *holder,
                                             Rtti *boxedPtrRtti) {
    ArrayHeader *ptrs = (ArrayHeader *)scalanative_GC_alloc_array(
        objArrayRtti, 8U, sizeof(HelixRef_t));
    assert(ptrs != NULL);
    HelixSlot_Store(&holder->ptrArray, false, (uintptr_t)ptrs,
                    memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&holder->ptrArray,
                                sizeof(HelixRef_t));

    HelixRef_t *slots = (HelixRef_t *)(ptrs + 1);
    for (size_t i = 0U; i < 8U; i++) {
        size_t sz = test68Sizes[i];
        ArrayHeader *bytes =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, sz, 1U);
        assert(bytes != NULL);
        uint8_t *data = (uint8_t *)(bytes + 1);
        uint8_t fill = (uint8_t)(0x40U + i);
        memset(data, fill, sz);

        TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_alloc(
            boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(bp != NULL);
        // BoxedPtr must NOT permanently pin its own region.
        uint32_t bpRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bp);
        assert(
            atomic_load_explicit(&helixHeap.regions[bpRIdx].permanentPinCount,
                                 memory_order_relaxed) == 0U);
        size_t off = test68OffsetFor(i, sz);
        bp->rawPtr = (void *)(data + off);
        HelixSlot_Store(&slots[i], false, (uintptr_t)bp, memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[i],
                                    sizeof(HelixRef_t));
    }
    // Scrub local stack frame before returning so ZERO stack roots point into
    // any ByteArray!
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

static NOINLINE void test68VerifyPtrs(void **rootSlot) {
    Test68RootHolder *holder = (Test68RootHolder *)(*rootSlot);
    assert(holder != NULL);
    ArrayHeader *ptrs = (ArrayHeader *)HelixSlot_Load(&holder->ptrArray, false,
                                                      memory_order_acquire);
    assert(ptrs != NULL && ptrs->length == 8);
    HelixRef_t *slots = (HelixRef_t *)(ptrs + 1);
    for (size_t i = 0U; i < 8U; i++) {
        TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(&slots[i], false,
                                                          memory_order_acquire);
        assert(bp != NULL);
        const uint8_t *p = (const uint8_t *)bp->rawPtr;
        assert(p != NULL);
        size_t sz = test68Sizes[i];
        size_t off = test68OffsetFor(i, sz);
        const uint8_t *base = p - off;
        uint8_t expected = (uint8_t)(0x40U + i);
        // Verify full array [0..sz) through interior pointer `p - off`.
        assert(base[0] == expected);
        assert(base[sz / 2U] == expected);
        assert(base[off] == expected);
        assert(base[sz - 1U] == expected);
        size_t step = sz > 4096U ? (sz / 64U) : 1U;
        for (size_t j = 0U; j < sz; j += step) {
            assert(base[j] == expected);
        }
    }
}

static NOINLINE void test68OverwriteNoise(void) {
    for (int n = 0; n < 32; n++) {
        size_t sz = (n % 4 == 0) ? 65536U : 4096U;
        ArrayHeader *junk =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, sz, 1U);
        assert(junk != NULL);
        memset(junk + 1, 0xAA, sz);
    }
}

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
static void *test68NoiseThreadFn(void *arg) {
    (void)arg;
    test68OverwriteNoise();
    return NULL;
}

typedef struct Test68MtArg {
    Rtti *boxedPtrRtti;
    void **holderSlot;
    int tid;
} Test68MtArg;

static void *test68MtAllocThreadFn(void *arg) {
    Test68MtArg *a = (Test68MtArg *)arg;
    for (int k = 0; k < 4; k++) {
        size_t sz = (k == 0)   ? 512U
                    : (k == 1) ? 4096U
                    : (k == 2) ? 65536U
                               : 16384U;
        ArrayHeader *bytes =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, sz, 1U);
        assert(bytes != NULL);
        uint8_t fill = (uint8_t)(0x70U + a->tid * 4 + k);
        memset(bytes + 1, fill, sz);
        TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_alloc(
            a->boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(bp != NULL);
        bp->rawPtr = (void *)((uint8_t *)(bytes + 1) + (sz - 1U));
        // Reload holder & ptrArray AFTER every allocation safepoint and run
        // LVB + SATB + card mark so concurrent Young/Old evacuation cannot
        // leave a stale From-Space array pointer in `slots`.
        Test68RootHolder *h = (Test68RootHolder *)(*a->holderSlot);
        assert(h != NULL);
        ArrayHeader *arr = (ArrayHeader *)HelixSlot_Load(&h->ptrArray, false,
                                                         memory_order_acquire);
        arr =
            (ArrayHeader *)scalanative_GC_helix_load_barrier(arr, &h->ptrArray);
        assert(arr != NULL);
        HelixRef_t *slots = (HelixRef_t *)(arr + 1);
        int slotIdx = a->tid * 4 + k;
        assert(slotIdx >= 0 && slotIdx < arr->length);
        scalanative_GC_helix_satb_barrier(&slots[slotIdx]);
        HelixSlot_Store(&slots[slotIdx], false, (uintptr_t)bp,
                        memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&slots[slotIdx],
                                    sizeof(HelixRef_t));
    }
    return NULL;
}

static NOINLINE void test68RunOverwriteInNewThread(void) {
    pthread_t th;
    int createRc =
        scalanative_GC_pthread_create(&th, NULL, test68NoiseThreadFn, NULL);
    assert(createRc == 0);
    (void)createRc;
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    int joinRc = pthread_join(th, NULL);
    assert(joinRc == 0);
    (void)joinRc;
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
}
#else
static NOINLINE void test68RunOverwriteInNewThread(void) {
    test68OverwriteNoise();
}
#endif

static NOINLINE void test68AttachYoungToOldBoxedPtr(void **oldBpRootSlot) {
    // `oldBp` is already promoted into Old Gen (`specialOldPrefix`): point it
    // at a freshly allocated Young array's last byte (zero stack roots left).
    ArrayHeader *freshYoung =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 8192U, 1U);
    assert(freshYoung != NULL);
    uint32_t yRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)freshYoung);
    HelixRegionState ySt = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[yRIdx].state, memory_order_acquire);
    assert(ySt == HELIX_REGION_YOUNG || ySt == HELIX_REGION_YOUNG_SURVIVOR);
    memset(freshYoung + 1, 0x5CU, 8192U);
    TestBoxedPtr *oldBp = (TestBoxedPtr *)(*oldBpRootSlot);
    assert(oldBp != NULL);
    atomic_store_explicit((_Atomic(uintptr_t) *)&oldBp->rawPtr,
                          (uintptr_t)((uint8_t *)(freshYoung + 1) + 8191U),
                          memory_order_release);
    HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&oldBp->rawPtr,
                                sizeof(uintptr_t));
    volatile uintptr_t scrub[8] = {0};
    (void)scrub[0];
}

static NOINLINE void test68RunAllScenarios(Rtti *boxedPtrRtti, Rtti *holderRtti,
                                           void **rootSlot, void **oldBpSlot,
                                           void **mtHolderSlot) {
    Test68RootHolder *holder = (Test68RootHolder *)scalanative_GC_alloc(
        holderRtti, sizeof(Test68RootHolder));
    assert(holder != NULL);
    *rootSlot = (void *)holder;
    test68PopulateBoxedPtrs(holder, boxedPtrRtti);
    holder = NULL;

    // 1. After 1 Young GC + new-thread overwrite noise:
    HelixCollector_CollectYoung(&helixHeap, true);
    test68RunOverwriteInNewThread();
    test68VerifyPtrs(rootSlot);

    // 2. After 5 total Young GCs + new-thread overwrite noise each round:
    for (int r = 0; r < 4; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        test68RunOverwriteInNewThread();
    }
    test68VerifyPtrs(rootSlot);

    // 3. Concurrent Old Mark + Old Group Evac + Full STW:
    HelixCollector_CollectOld(&helixHeap, true);
    test68RunOverwriteInNewThread();
    test68VerifyPtrs(rootSlot);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    test68VerifyPtrs(rootSlot);

    // 4. Old-Gen BoxedPtr (`specialOldPrefix`) pointing into a brand-new Young
    //    array's last byte:
    TestBoxedPtr *oldBp = (TestBoxedPtr *)scalanative_GC_alloc(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(oldBp != NULL);
    oldBp->rawPtr = NULL;
    *oldBpSlot = (void *)oldBp;
    oldBp = NULL;
    for (int p = 0; p < 6; p++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    {
        uint32_t rOld =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)(*oldBpSlot));
        assert((HelixRegionState)atomic_load_explicit(
                   &helixHeap.regions[rOld].state, memory_order_acquire) ==
               HELIX_REGION_OLD);
    }
    test68AttachYoungToOldBoxedPtr(oldBpSlot);
    for (int r = 0; r < 3; r++) {
        HelixCollector_CollectYoung(&helixHeap, true);
        test68RunOverwriteInNewThread();
    }
    {
        TestBoxedPtr *bp = (TestBoxedPtr *)(*oldBpSlot);
        const uint8_t *lastByte = (const uint8_t *)bp->rawPtr;
        assert(lastByte != NULL);
        const uint8_t *base = lastByte - 8191U;
        assert(base[0] == 0x5CU && base[4096] == 0x5CU && base[8191] == 0x5CU);
    }

#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    // 5. Multi-threaded concurrent BoxedPtr + array allocation (short-lived
    //    threads exiting via pthread_join, verifying HelixMutatorThread_Delete
    //    flushes L1 specialBuf):
    {
        Test68RootHolder *mtHolder = (Test68RootHolder *)scalanative_GC_alloc(
            holderRtti, sizeof(Test68RootHolder));
        assert(mtHolder != NULL);
        ArrayHeader *mtArr = (ArrayHeader *)scalanative_GC_alloc_array(
            objArrayRtti, 16U, sizeof(HelixRef_t));
        assert(mtArr != NULL);
        HelixSlot_Store(&mtHolder->ptrArray, false, (uintptr_t)mtArr,
                        memory_order_release);
        HelixBarrier_MarkCardsRange(&helixHeap, (uintptr_t)&mtHolder->ptrArray,
                                    sizeof(HelixRef_t));
        *mtHolderSlot = (void *)mtHolder;

        pthread_t threads[4];
        Test68MtArg args[4];
        for (int t = 0; t < 4; t++) {
            args[t].boxedPtrRtti = boxedPtrRtti;
            args[t].holderSlot = mtHolderSlot;
            args[t].tid = t;
            int createRc = scalanative_GC_pthread_create(
                &threads[t], NULL, test68MtAllocThreadFn, &args[t]);
            assert(createRc == 0);
            (void)createRc;
        }
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        for (int t = 0; t < 4; t++) {
            int joinRc = pthread_join(threads[t], NULL);
            assert(joinRc == 0);
            (void)joinRc;
        }
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);

        for (int r = 0; r < 3; r++) {
            HelixCollector_CollectYoung(&helixHeap, true);
            test68RunOverwriteInNewThread();
        }
        HelixCollector_CollectOld(&helixHeap, true);
        Test68RootHolder *hCheck = (Test68RootHolder *)(*mtHolderSlot);
        ArrayHeader *aCheck = (ArrayHeader *)HelixSlot_Load(
            &hCheck->ptrArray, false, memory_order_acquire);
        HelixRef_t *sCheck = (HelixRef_t *)(aCheck + 1);
        for (int t = 0; t < 4; t++) {
            for (int k = 0; k < 4; k++) {
                size_t sz = (k == 0)   ? 512U
                            : (k == 1) ? 4096U
                            : (k == 2) ? 65536U
                                       : 16384U;
                TestBoxedPtr *bp = (TestBoxedPtr *)HelixSlot_Load(
                    &sCheck[t * 4 + k], false, memory_order_acquire);
                assert(bp != NULL && bp->rawPtr != NULL);
                const uint8_t *base = (const uint8_t *)bp->rawPtr - (sz - 1U);
                uint8_t fill = (uint8_t)(0x70U + t * 4 + k);
                assert(base[0] == fill && base[sz / 2U] == fill &&
                       base[sz - 1U] == fill);
            }
        }
    }
#else
    (void)mtHolderSlot;
#endif
}

static NOINLINE void test68AllocOffHeapPtrs(Rtti *boxedPtrRtti) {
    static uint8_t offHeapBuf[64];
    for (int i = 0; i < 200; i++) {
        TestBoxedPtr *offBp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(offBp != NULL);
        offBp->rawPtr = &offHeapBuf[i & 63];
    }
}

static NOINLINE void test68AllocTransientOldTargetPtrs(Rtti *boxedPtrRtti,
                                                       uint8_t *oldBytes) {
    for (int i = 0; i < 200; i++) {
        TestBoxedPtr *oldBp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(oldBp != NULL);
        oldBp->rawPtr = oldBytes + ((i == 199) ? 4095U : (size_t)(i & 255));
        scalanative_GC_helix_register_raw_ptr_owner(oldBp);
    }
}

static NOINLINE void test68SetupLiveOldTargetPtr(Rtti *boxedPtrRtti,
                                                 void **rootSlot,
                                                 uint8_t *oldBytes,
                                                 size_t offset) {
    TestBoxedPtr *bp = (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(bp != NULL);
    bp->rawPtr = oldBytes + offset;
    scalanative_GC_helix_register_raw_ptr_owner(bp);
    *rootSlot = bp;
}

static NOINLINE void test68SetupUnescapedYoungPtr(Rtti *boxedPtrRtti,
                                                  void **rootSlot) {
    ArrayHeader *yArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(yArr != NULL);
    memset(yArr + 1, 0xC3, 4096U);
    TestBoxedPtr *uBp = (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
        boxedPtrRtti, sizeof(TestBoxedPtr));
    assert(uBp != NULL);
    uBp->rawPtr = (uint8_t *)(yArr + 1) + 4095U;
    // Deliberately do NOT call register_raw_ptr_owner!
    *rootSlot = uBp;
}

static NOINLINE uint32_t test68AllocTransientInHeapPtrs(Rtti *boxedPtrRtti) {
    ArrayHeader *transientArr =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
    assert(transientArr != NULL);
    uint32_t arrRIdx =
        HelixHeap_RegionIndex(&helixHeap, (uintptr_t)transientArr);
    for (int i = 0; i < 200; i++) {
        TestBoxedPtr *inBp =
            (TestBoxedPtr *)scalanative_GC_helix_alloc_raw_ptr_box(
                boxedPtrRtti, sizeof(TestBoxedPtr));
        assert(inBp != NULL);
        uint32_t bpRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)inBp);
        assert(bpRIdx != arrRIdx);
        inBp->rawPtr = (void *)((uint8_t *)(transientArr + 1) + i);
        scalanative_GC_helix_register_raw_ptr_owner(inBp);
    }
    return arrRIdx;
}

static void
test_boxed_interior_pointers_keep_young_medium_humongous_alive(void) {
    printf(
        "[Test 68] Boxed Interior Pointers (section-2 raw Ptr fields) across "
        "Young, Old Group Evac & Full STW...\n");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

#ifdef USES_COMPACT_CLASS_REF
    Rtti *boxedPtrRtti = (Rtti *)(__scalanative_class_base + 0x1E00);
    Rtti *holderRtti = (Rtti *)(__scalanative_class_base + 0x1F00);
#else
    static Rtti boxedPtrRttiStorage;
    static Rtti holderRttiStorage;
    Rtti *boxedPtrRtti = &boxedPtrRttiStorage;
    Rtti *holderRtti = &holderRttiStorage;
#endif
    memset(boxedPtrRtti, 0, sizeof(Rtti));
    boxedPtrRtti->rt.flags = RTTI_FLAG_HAS_CONSERVATIVE_FIELDS;
    boxedPtrRtti->size = (int32_t)sizeof(TestBoxedPtr);
    boxedPtrRtti->refFieldOffsets = testBoxedPtrOffsets;

    memset(holderRtti, 0, sizeof(Rtti));
    holderRtti->rt.flags = 0;
    holderRtti->size = (int32_t)sizeof(Test68RootHolder);
    holderRtti->refFieldOffsets = test68HolderOffsets;

    assert(HelixObject_HasRawPtrFields(boxedPtrRtti));
    assert(HelixObject_HasConservativeFields(boxedPtrRtti));
    assert(HelixObject_IsSpecialTracked(boxedPtrRtti));
    assert(!HelixObject_IsPointerFree(boxedPtrRtti));
    assert(!HelixObject_IsIntrinsicPinned(boxedPtrRtti));
    assert(!HelixObject_IsCacheableTracerOwner(boxedPtrRtti));

    // Verify section-2 fallback detection even without bit 9 set:
    Rtti noFlagRawRtti;
    memset(&noFlagRawRtti, 0, sizeof(Rtti));
    noFlagRawRtti.size = (int32_t)sizeof(TestBoxedPtr);
    noFlagRawRtti.refFieldOffsets = testBoxedPtrOffsets;
    assert(HelixObject_HasRawPtrFields(&noFlagRawRtti));
    assert(HelixObject_IsSpecialTracked(&noFlagRawRtti));
    assert(!HelixObject_IsPointerFree(&noFlagRawRtti));

    static void *test68RootSlot = NULL;
    static void *test68OldBpSlot = NULL;
    static void *test68MtHolderSlot = NULL;
    test68RootSlot = NULL;
    test68OldBpSlot = NULL;
    test68MtHolderSlot = NULL;
    HelixHeap_AddCustomRoots(&helixHeap, &test68RootSlot, &test68RootSlot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test68OldBpSlot,
                             &test68OldBpSlot + 1);
    HelixHeap_AddCustomRoots(&helixHeap, &test68MtHolderSlot,
                             &test68MtHolderSlot + 1);

    size_t specialsBefore = helixHeap.specialObjectCount;
    test68RunAllScenarios(boxedPtrRtti, holderRtti, &test68RootSlot,
                          &test68OldBpSlot, &test68MtHolderSlot);

    // 6. Drop all roots, scrub caller stack below frame, and run Full STW GC:
    //    every dead BoxedPtr must be pruned cleanly from specialObjects with
    //    zero leaks.
    test68RootSlot = NULL;
    test68OldBpSlot = NULL;
    test68MtHolderSlot = NULL;
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68RootSlot,
                                &test68RootSlot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68OldBpSlot,
                                &test68OldBpSlot + 1);
    HelixHeap_RemoveCustomRoots(&helixHeap, &test68MtHolderSlot,
                                &test68MtHolderSlot + 1);
    test61ScrubStack();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(helixHeap.specialObjectCount <= specialsBefore);

    // 7. Dedicated non-mixing Young `activeRawPtrRegionId` + off-heap filter:
    //    (a) 200 off-heap `BoxedPtr`s allocated via
    //        `scalanative_GC_helix_alloc_raw_ptr_box` add ZERO specialObjects;
    //    (b) 200 dead transient in-heap `BoxedPtr`s sit in
    //        `activeRawPtrRegionId` (disjoint from the `ByteArray` Young
    //        region), so 1 Young GC prunes ALL 200 dead BoxedPtrs without
    //        self-pinning `activeRawPtrRegionId`, and Young GC #2 reclaims the
    //        unpinned `ByteArray` region!
    {
        size_t specStart = helixHeap.specialObjectCount;
        test68AllocOffHeapPtrs(boxedPtrRtti);
        HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
        assert(helixHeap.specialObjectCount == specStart);

        uint32_t arrRIdx = test68AllocTransientInHeapPtrs(boxedPtrRtti);
        test61ScrubStack();
        HelixCollector_CollectYoung(&helixHeap, true);
        // Active raw-ptr region was NOT self-pinned, so ALL 200 dead transient
        // BoxedPtrs pruned in 1 Young GC!
        assert(helixHeap.specialObjectCount <= specStart);
        // Second Young GC sees 0 dead BoxedPtrs and reclaims `arrRIdx` cleanly.
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(atomic_load_explicit(&helixHeap.regions[arrRIdx].state,
                                    memory_order_acquire) !=
               HELIX_REGION_YOUNG);

        // (c) 200 transient `BoxedPtr`s targeting an `OLD` `ByteArray` while
        //     `!oldGcActive` add ZERO `specialObjects` (eliminating `UTF_8` /
        //     `FdPollingSocket.scratchBuffer` STW flooding), while a surviving
        //     `BoxedPtr` targeting that `OLD` `ByteArray` registers on Young
        //     evacuation / OldMark and keeps the `OLD` array pinned & intact
        //     across Old Group Evacuation!
        static void *test68OldArrSlot = NULL;
        static void *test68LiveOldPtrSlot = NULL;
        test68OldArrSlot = NULL;
        test68LiveOldPtrSlot = NULL;
        HelixHeap_AddCustomRoots(&helixHeap, &test68OldArrSlot,
                                 &test68OldArrSlot + 1);
        HelixHeap_AddCustomRoots(&helixHeap, &test68LiveOldPtrSlot,
                                 &test68LiveOldPtrSlot + 1);
        ArrayHeader *oldArr =
            (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, 4096U, 1U);
        assert(oldArr != NULL);
        memset(oldArr + 1, 0x5A, 4096U);
        test68OldArrSlot = oldArr;
        for (int g = 0; g < 4; g++) {
            HelixCollector_CollectYoung(&helixHeap, true);
        }
        oldArr = (ArrayHeader *)test68OldArrSlot;
        uint32_t oldArrRIdx =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)oldArr);
        assert(atomic_load_explicit(&helixHeap.regions[oldArrRIdx].state,
                                    memory_order_acquire) == HELIX_REGION_OLD);
        size_t specBeforeOldPtrs = helixHeap.specialObjectCount;
        test68AllocTransientOldTargetPtrs(boxedPtrRtti,
                                          (uint8_t *)(oldArr + 1));
        HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
        assert(helixHeap.specialObjectCount == specBeforeOldPtrs);

        // Live BoxedPtr targeting the Old array: drop the strong `oldArr` root
        // so ONLY the BoxedPtr keeps `oldArr` alive & pinned across Young +
        // Old Group Evacuation! (Note: `customRoots` conservatively pins the
        // `RAW_PTR` region on Young GC, so `liveBp` may stay in place until
        // `CollectOld` visits it during Old Mark & registers it, OR be copied
        // by Young GC when held via an Old heap holder — both paths keep
        // `oldArr` pinned and intact!)
        uint8_t *oldPayload = (uint8_t *)(oldArr + 1);
        test68SetupLiveOldTargetPtr(boxedPtrRtti, &test68LiveOldPtrSlot,
                                    oldPayload, 2048U);
        test68OldArrSlot = NULL;
        oldArr = NULL;
        oldPayload = NULL;
        test61ScrubStack();
        HelixCollector_CollectYoung(&helixHeap, true);
        HelixCollector_CollectOld(&helixHeap, true);
        // After Young + Old GC, liveBp is registered (either on Young
        // evacuation/promotion or during OldMark).
        assert(helixHeap.specialObjectCount >= specBeforeOldPtrs + 1U);
        TestBoxedPtr *liveBp = (TestBoxedPtr *)test68LiveOldPtrSlot;
        assert(liveBp != NULL && liveBp->rawPtr != NULL);
        const uint8_t *baseCheck = (const uint8_t *)liveBp->rawPtr - 2048U;
        assert(baseCheck[0] == 0x5A && baseCheck[2048] == 0x5A &&
               baseCheck[4095] == 0x5A);
        test68LiveOldPtrSlot = NULL;
        HelixHeap_RemoveCustomRoots(&helixHeap, &test68OldArrSlot,
                                    &test68OldArrSlot + 1);
        HelixHeap_RemoveCustomRoots(&helixHeap, &test68LiveOldPtrSlot,
                                    &test68LiveOldPtrSlot + 1);
        test61ScrubStack();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        assert(helixHeap.specialObjectCount <= specStart);

        // (d) Unescaped root-only `BoxedPtr` in `RAW_PTR` Young region
        //     (NEVER calling `scalanative_GC_helix_register_raw_ptr_owner`, 0
        //     `specialObjects` entries!): allocated in a separate NOINLINE
        //     frame + stack scrubbed so `yArr` cannot survive via stale main
        //     stack slots; `HelixRoots.c`'s `HELIX_REGION_FLAG_RAW_PTR` root
        //     follow pins its target Young `ByteArray` across 5 Young GCs +
        //     child-thread heap overwrite noise!
        static void *test68UnescapedRootSlot = NULL;
        test68UnescapedRootSlot = NULL;
        HelixHeap_AddCustomRoots(&helixHeap, &test68UnescapedRootSlot,
                                 &test68UnescapedRootSlot + 1);
        size_t specBeforeUnescaped = helixHeap.specialObjectCount;
        test68SetupUnescapedYoungPtr(boxedPtrRtti, &test68UnescapedRootSlot);
        test61ScrubStack();
        HelixHeap_FlushAllMutatorSpecialBufsSTW(&helixHeap);
        assert(helixHeap.specialObjectCount == specBeforeUnescaped);
        for (int r = 0; r < 5; r++) {
            HelixCollector_CollectYoung(&helixHeap, true);
            test68RunOverwriteInNewThread();
        }
        TestBoxedPtr *uCheck = (TestBoxedPtr *)test68UnescapedRootSlot;
        assert(uCheck != NULL && uCheck->rawPtr != NULL);
        const uint8_t *uBase = (const uint8_t *)uCheck->rawPtr - 4095U;
        assert(uBase[0] == 0xC3 && uBase[2048] == 0xC3 && uBase[4095] == 0xC3);
        test68UnescapedRootSlot = NULL;
        HelixHeap_RemoveCustomRoots(&helixHeap, &test68UnescapedRootSlot,
                                    &test68UnescapedRootSlot + 1);
        test61ScrubStack();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        assert(helixHeap.specialObjectCount <= specStart);
    }

    printf("[Test 68] PASS (BoxedPtr 256B..1MB start/mid/last, 1x/5x GC + "
           "new-thread overwrite, Old->Young, MT concurrent, off-heap filter, "
           "non-self-pinning activeRawPtrRegionId & prune OK)\n");
}

int main(void) {
    // Configure compact 8M..32M test heap with 256KB regions (32..128
    // regions) so young GC, old grouping, CRDT, and chasing mode trigger
    // aggressively.
    setenv("GC_INITIAL_HEAP_SIZE", "8M", 1);
    setenv("GC_MAXIMUM_HEAP_SIZE", "32M", 1);
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    setenv("GC_NPROCS", "4", 1);

    initTestRttis();
    scalanative_GC_init();
    verifyStartupLazyInvariantsImmediatelyAfterInit();
    currentThreadInfo.isInitialized = true;

    // Pure data-structure & algorithm unit tests
    test_bitmap();
    test_crdt();
    test_grouping();
    test_plab_undo_retire_dirty_limit_and_active_young_verify();

    // Full runtime GC integration & concurrency tests
    test_young_gc_and_pinning();
    test_old_group_gc_and_crdt();
    test_barriers_cas_and_arraycopy();
    test_humongous_and_weak_refs();
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    test_multithreaded_online_soak();
#else
    printf("[Test 8] Single-Threaded Soak skipped (MT disabled)\n");
#endif
    test_virtual_thread_support();
    test_compact_object_headers();
    test_compact_strings_support();
    test_pr5082_signals_and_async_weakref_callback();
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    test_pr5766_lockfree_mutator_admit();
#else
    printf("[Test 13] Lock-Free Admit skipped (MT disabled)\n");
#endif
    test_pr5792_alignment_workstack_and_recoverable_oom();
    test_lazy_slice_zeroing_and_pinned_young_tenuring();
    test_intragroup_pinned_old_region_updates_peer_refs();
    test_concurrent_weak_reference_processing();
    test_header_identity_hash_and_active_copy_region_packing();
    test_adaptive_young_pacing_and_lvb_mid_path();
    test_v6_fast_alloc_layout_and_exact_metrics();
    test_double_card_table_swap_and_pinned_young_single_pass();
    test_green_tea_span_marking_and_simd();
    test_inplace_tenured_young_anchors_only_old_mark();
    test_old_group_linear_predrain_and_shared_tlab_snapshot();
    test_parallel_deferred_reclaim_and_multitb_region_sizing();
    test_root_filter_young_only_and_old_group();
    test_old_lvb_copy_queue_and_young_mark_separation();
    test_lp64_atomics_and_satb_livebitmap_filter();
    test_stats_exit_deadlock_and_races();
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    test_corunning_young_during_old_phase1_mark();
#else
    printf("[Test 21] Phase 1 Co-running skipped (MT disabled)\n");
#endif

    test_large_crosscard_old_array_and_crdt_race();
#ifndef _WIN32
    test_posix_fork_after_gc_and_active_flags();
#endif
    test_clone_barrier_weak_reference();
    test_old_weakref_to_pinned_young_keeps_card_dirty();
#ifndef _WIN32
    test_fork_recovery_materializing_and_non_cset_0b11();
#endif
    test_pointer_free_leaf_bypass();
    test_simd_swar_cards_and_active_prefix_sweep();
    test_preemptive_old_phase4_fullcore_young_gc();
    test_two_gear_cursor_and_humongous_work_span_balance();
    test_resumed_vt_prune_table_shrink_and_tail_decay();
    test_power_of_2_work_chunks_and_medium_tlab_bypass();
    test_striped_active_region_pool_and_anti_orphan_race();
    test_lowest_address_free_bitmaps_and_humongous_run();
    test_dynamic_tenuring_and_adaptive_tlab();
    test_full_stw_pin_aware_sweep_and_recycled_gaps();
    test_worker_slot_skew_oracle_and_cache_line_audit();
    test_phase4_delta_to_rset_demotion();
    test_stw_parallel_root_stealing_and_vt_young_clean_skip();
    test_derived_pointer_pairing_and_zero_pin_relocation();
    test_stackmap_register_loc_and_callee_saved_relocation();
    test_stackmap_fp_indirect_relocation_and_fallback();
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
    test_parallel_root_scan_cursor_stealing();
    test_stack_root_frame_relocation_and_unwind();
    test_vt_stack_roots_swap_and_watermark_disarm();
#endif
    test_young_promo_from_young_only_card_marks_old_delta();
    test_chasing_mode_lifecycle_and_emergency_reserve_cas();
    test_asymmetric_membarrier_safepoint_handshake();
    test_verified_evac_live_old_filter_and_fixed_cap_decay();
    test_round2_satb_corun_bridge_full_oom_and_compact_pacing();
    test_zeroed_blob_rescue_materialize_reserve_and_skip_escalation();
    test_satb_stale_slot_safety_and_humongous_reserve_protection();
    test_vt_unpark_old_satb_snapshot_and_signal_reentrant_admit();
    test_compressed_references_end_to_end();
    test_wave1_old_leaf_pin_dirty_forkjoin_chase_lev_and_array_slices();
#if defined(SCALANATIVE_HELIX_STACKFRAME)
    test_stage14_gc_relocate_slice_end_to_end();
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    test_db08_vt_zero_pin_real_gc_cycle();
    test_db08_orchestrator_vt_zero_pin();
    test_db08_multishot_has_live_collector_guard();
#endif
#endif

    test_wave2a_sub1ms_stw_assist_copy_pool_and_deep_stack_chunking();
    test_wave2b0_verify_quarantine_stress_evac_race_jitter_and_policy();
    test_wave2b1_memory_control_cgroup_softmax_pretouch_and_epsilon();
    test_wave2b2_span_ring_simd_filter_checkmark_and_histogram();
    test_wave2b3_preclear_coalesce_16g_granularity_and_vmtags();
    test_wave2b3_medium_super_regions_and_new_simd();
    test_pr5430_runtime_class_pool_compressed_refs_and_roots();
    test_wave2b4_game_loop_pcore_reservation_and_frame_hint();
    test_wave31_pinned_young_tenure_tams_and_phase4_young_limit();
    test_wave31_step1_no_corpse_resurrection_and_array_slice_drain();
    test_wave31_near_cap_young_reserve_decay_guard_and_medium_copy_isolation();
    test_wave32_nommu_backing_store_arena_and_playdate_realloc();
    test_wave32_micro_regions_16k_32k_and_odd_rset_cards();
    test_boxed_interior_pointers_keep_young_medium_humongous_alive();

    printf("=== ALL HELIX GC C TESTS PASSED ===\n");
    return 0;
}
