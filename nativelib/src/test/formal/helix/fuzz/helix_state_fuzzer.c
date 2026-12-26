// =============================================================================
// Helix GC Whitebox Coverage-Guided State Machine Fuzzer (`libFuzzer`)
// =============================================================================
// Links directly against the real Helix GC C runtime (`gc/helix/*.c`) under
// `-fsanitize=fuzzer,address,undefined -DGC_ASSERTIONS` and interprets fuzzer
// bytes as randomized allocation, barrier, pinning, leaf, humongous, and
// multi-phase Young/Old/Full GC state transitions while asserting end-to-end
// heap & object-graph integrity on every step.
// =============================================================================

#define _GNU_SOURCE
#ifdef NDEBUG
#undef NDEBUG
#endif
#include <assert.h>
#include <pthread.h>
#include <setjmp.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "objectHeader.h"
#include "nativeThreadTLS.h"
#include "stackOverflowGuards.h"
#include "gc/shared/GCConfig.h"
#include "gc/shared/ScalaNativeGC.h"
#include "gc/shared/GCHooks.h"
#include "gc/helix/HelixConstants.h"
#include "gc/helix/HelixObject.h"
#include "gc/helix/HelixHeap.h"
#include "gc/helix/HelixBarrier.h"
#include "gc/helix/HelixMutator.h"
#include "gc/helix/HelixCollector.h"
#include "gc/helix/HelixCollectorInternal.h"

// Minimal standalone runtime stubs (matching helix/helix_test_common.c)
SN_ThreadLocal ThreadInfo currentThreadInfo = {0};
#ifdef USES_COMPACT_CLASS_REF
char __scalanative_class_base[8192] __attribute__((aligned(64)));
#endif

void scalanative_StackOverflowGuards_close(void) {}
void StackTrace_PrintStackTrace(void) {}
size_t scalanative_page_size(void) { return 16384; }

static Rtti *fuzzNodeRtti = NULL;
static Rtti *fuzzByteArrRtti = NULL;
static Rtti *fuzzObjArrRtti = NULL;
static SN_ThreadLocal void *mockTls[3] = {NULL, NULL, NULL};

void scalanative_tls_gc_slots(void **outSlots[3]) {
    outSlots[0] = &mockTls[0];
    outSlots[1] = &mockTls[1];
    outSlots[2] = &mockTls[2];
}

bool scalanative_detectExternalThreadStack(ThreadInfo *info) {
    uintptr_t sp = (uintptr_t)__builtin_frame_address(0);
    info->stackTop = (void *)sp;
#if defined(__APPLE__)
    info->stackBottom = pthread_get_stackaddr_np(pthread_self());
#elif defined(__linux__)
    pthread_attr_t attr;
    if (pthread_getattr_np(pthread_self(), &attr) == 0) {
        void *addr = NULL;
        size_t sz = 0U;
        if (pthread_attr_getstack(&attr, &addr, &sz) == 0 && addr != NULL &&
            sz > 0U) {
            info->stackBottom = (void *)((uintptr_t)addr + sz);
            pthread_attr_destroy(&attr);
            return true;
        }
        pthread_attr_destroy(&attr);
    }
    info->stackBottom = (void *)((sp + 65536U) & ~(uintptr_t)4095U);
#else
    info->stackBottom = (void *)((sp + 65536U) & ~(uintptr_t)4095U);
#endif
    return true;
}

typedef struct FuzzNode {
    ObjectHeader header;
    HelixRef_t next;
    HelixRef_t leaf;
    uint64_t magic;
    uint32_t tag;
    uint32_t pad;
} FuzzNode;

typedef struct FuzzByteArray {
    ArrayHeader header;
    uint8_t data[1];
} FuzzByteArray;

typedef struct FuzzObjArray {
    ArrayHeader header;
    HelixRef_t data[1];
} FuzzObjArray;

static SN_ThreadLocal jmp_buf *fuzzOomJmp = NULL;
void *scalanative_createOutOfMemoryError(void) {
    return scalanative_GC_alloc_small(fuzzNodeRtti, sizeof(FuzzNode));
}
__attribute__((noreturn)) void scalanative_throw(void *obj) {
    (void)obj;
    if (fuzzOomJmp != NULL) {
        longjmp(*fuzzOomJmp, 1);
    }
    abort();
}
__attribute__((noreturn)) void scalanative_throwOutOfMemoryErrorFallback(void) {
    scalanative_throw(NULL);
}

#define FUZZ_ROOT_SLOTS 16U
#define FUZZ_NODE_MAGIC 0xF022123400000000ULL

static _Atomic(uintptr_t) fuzzRoots[FUZZ_ROOT_SLOTS];
static uint32_t fuzzRootTags[FUZZ_ROOT_SLOTS];
static _Atomic(uintptr_t) fuzzWeakSlots[2];
static bool fuzzInitialized = false;
static uint32_t fuzzNextTag = 1U;

static inline void *loadRootLvb(uint32_t idx) {
    void *raw =
        (void *)atomic_load_explicit(&fuzzRoots[idx], memory_order_acquire);
    if (raw == NULL) {
        return NULL;
    }
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            memory_order_acquire) != 0U) {
        return scalanative_GC_helix_load_barrier_wide(raw,
                                                      (void *)&fuzzRoots[idx]);
    }
    return raw;
}

static inline void storeRoot(uint32_t idx, void *obj) {
    scalanative_GC_helix_satb_wide_fast((void *)&fuzzRoots[idx]);
    atomic_store_explicit(&fuzzRoots[idx], (uintptr_t)obj,
                          memory_order_release);
}

static void fuzzShutdownAtExit(void) {
    if (!fuzzInitialized) {
        return;
    }
    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    HelixHeap_Shutdown(&helixHeap);
    fuzzInitialized = false;
}

static void initFuzzRuntimeOnce(void) {
    if (fuzzInitialized) {
        return;
    }
    setenv("GC_INITIAL_HEAP_SIZE", "8M", 1);
    setenv("GC_MAXIMUM_HEAP_SIZE", "32M", 1);
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    setenv("GC_NPROCS", "2", 1);

#ifdef USES_COMPACT_CLASS_REF
    memset(__scalanative_class_base, 0, sizeof(__scalanative_class_base));
    fuzzNodeRtti = (Rtti *)(__scalanative_class_base + 64);
    fuzzByteArrRtti = (Rtti *)(__scalanative_class_base + 576);
    fuzzObjArrRtti = (Rtti *)(__scalanative_class_base + 1088);
#else
    static Rtti sNode, sByteArr, sObjArr;
    memset(&sNode, 0, sizeof(Rtti));
    memset(&sByteArr, 0, sizeof(Rtti));
    memset(&sObjArr, 0, sizeof(Rtti));
    fuzzNodeRtti = &sNode;
    fuzzByteArrRtti = &sByteArr;
    fuzzObjArrRtti = &sObjArr;
#endif
    static int32_t nodeOffsets[4] = {
        (int32_t)offsetof(FuzzNode, next),
        (int32_t)offsetof(FuzzNode, leaf),
        LAST_FIELD_OFFSET,
        LAST_FIELD_OFFSET,
    };
    fuzzNodeRtti->size = (int32_t)sizeof(FuzzNode);
    fuzzNodeRtti->refFieldOffsets = nodeOffsets;

    fuzzByteArrRtti->size = (int32_t)sizeof(ArrayHeader);
    fuzzByteArrRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_NONE;

    fuzzObjArrRtti->size = (int32_t)sizeof(ArrayHeader);
    fuzzObjArrRtti->rt.flags = RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_REFERENCES;

    scalanative_GC_init();
    currentThreadInfo.isInitialized = true;
    for (uint32_t i = 0U; i < FUZZ_ROOT_SLOTS; i++) {
        atomic_init(&fuzzRoots[i], 0U);
        fuzzRootTags[i] = 0U;
    }
    atomic_init(&fuzzWeakSlots[0], 0U);
    atomic_init(&fuzzWeakSlots[1], 0U);
    HelixHeap_AddCustomRoots(
        &helixHeap, (void *)fuzzRoots,
        (void *)((uint8_t *)fuzzRoots + sizeof(fuzzRoots)));
    bool weakOk =
        scalanative_GC_weak_slots_register((void **)fuzzWeakSlots, 2U);
    assert(weakOk);
    HelixMutatorThread_ReturnToHost(currentMutatorThread);
    atexit(fuzzShutdownAtExit);
    fuzzInitialized = true;
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    initFuzzRuntimeOnce();
    // Pre-warm lazily spawned background coordinators, worker threads, and
    // Old metadata BEFORE libFuzzer begins per-input leak tracking so one-time
    // macOS dyld TLV slabs on persistent daemon threads are not misattributed
    // to a single fuzz input; `fuzzShutdownAtExit` still joins all threads at
    // process exit so real leaks fail both per-input and at-exit LSan checks.
    HelixMutatorThread_Admit(currentMutatorThread);
    HelixHeap_EnsureOldMetadata(&helixHeap);
    HelixHeap_EnsureWorkersForTask(&helixHeap, true);
    FuzzNode *seed =
        (FuzzNode *)scalanative_GC_alloc_small(fuzzNodeRtti, sizeof(FuzzNode));
    assert(seed != NULL);
    seed->magic = FUZZ_NODE_MAGIC;
    storeRoot(0U, seed);
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    (void)HelixCollector_CollectYoung(&helixHeap, true);
    scalanative_GC_collect();
    storeRoot(0U, NULL);
    (void)HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixMutatorThread_ReturnToHost(currentMutatorThread);
    return 0;
}

static void verifyAllRoots(void) {
    for (uint32_t w = 0U; w < 2U; w++) {
        void *wp = (void *)atomic_load_explicit(&fuzzWeakSlots[w],
                                                memory_order_acquire);
        if (wp != NULL) {
            wp = (void *)HelixObject_ResolveForwarded((Object *)wp);
            assert(HelixObject_SafeRtti((const Object *)wp) == fuzzNodeRtti);
            FuzzNode *fn = (FuzzNode *)wp;
            assert((fn->magic & 0xFFFFFFFF00000000ULL) == FUZZ_NODE_MAGIC);
        }
    }
    for (uint32_t i = 0U; i < FUZZ_ROOT_SLOTS; i++) {
        void *n = loadRootLvb(i);
        if (n == NULL) {
            continue;
        }
        Rtti *r = HelixObject_SafeRtti((const Object *)n);
        if (r == fuzzNodeRtti) {
            FuzzNode *fn = (FuzzNode *)n;
            assert(fn->magic == (FUZZ_NODE_MAGIC | (uint64_t)fuzzRootTags[i]));
            assert(fn->tag == fuzzRootTags[i]);
            FuzzNode *nxt = (FuzzNode *)scalanative_GC_helix_atomic_load_ref(
                &fn->next, __ATOMIC_ACQUIRE);
            if (nxt != NULL) {
                assert(HelixObject_SafeRtti((const Object *)nxt) ==
                       fuzzNodeRtti);
                assert((nxt->magic & 0xFFFFFFFF00000000ULL) == FUZZ_NODE_MAGIC);
            }
            FuzzByteArray *ba =
                (FuzzByteArray *)scalanative_GC_helix_atomic_load_ref(
                    &fn->leaf, __ATOMIC_ACQUIRE);
            if (ba != NULL) {
                assert(HelixObject_SafeRtti((const Object *)ba) ==
                       fuzzByteArrRtti);
                if (ba->header.length > 0) {
                    assert(ba->data[0] == 0x5AU);
                    assert(ba->data[ba->header.length - 1] == 0xA5U);
                }
            }
        } else if (r == fuzzByteArrRtti) {
            FuzzByteArray *ba = (FuzzByteArray *)n;
            if (ba->header.length > 0) {
                assert(ba->data[0] == 0x5AU);
                assert(ba->data[ba->header.length - 1] == 0xA5U);
            }
        } else if (r == fuzzObjArrRtti) {
            FuzzObjArray *oa = (FuzzObjArray *)n;
            assert(oa->header.length >= 0);
            int32_t checkN = oa->header.length < 8 ? oa->header.length : 8;
            for (int32_t k = 0; k < checkN; k++) {
                FuzzNode *el = (FuzzNode *)scalanative_GC_helix_atomic_load_ref(
                    &oa->data[k], __ATOMIC_ACQUIRE);
                if (el != NULL) {
                    assert(HelixObject_SafeRtti((const Object *)el) ==
                           fuzzNodeRtti);
                    assert((el->magic & 0xFFFFFFFF00000000ULL) ==
                           FUZZ_NODE_MAGIC);
                }
            }
        } else {
            assert(0 && "Corrupted RTTI in fuzz root slot!");
        }
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    initFuzzRuntimeOnce();
    HelixMutatorThread_Admit(currentMutatorThread);

    jmp_buf oomBuf;
    fuzzOomJmp = &oomBuf;
    if (setjmp(oomBuf) == 0) {
        size_t pos = 0U;
        size_t ops = 0U;
        while (pos + 2U <= size && ops < 80U) {
            uint8_t op = data[pos++] % 16U;
            uint8_t a = data[pos++] % FUZZ_ROOT_SLOTS;
            uint8_t b = (pos < size) ? (data[pos++] % FUZZ_ROOT_SLOTS) : 0U;
            ops++;

            switch (op) {
            case 0: { // Alloc normal FuzzNode
                FuzzNode *n = (FuzzNode *)scalanative_GC_alloc_small(
                    fuzzNodeRtti, sizeof(FuzzNode));
                uint32_t tag = fuzzNextTag++;
                n->magic = FUZZ_NODE_MAGIC | (uint64_t)tag;
                n->tag = tag;
                storeRoot(a, n);
                fuzzRootTags[a] = tag;
                break;
            }
            case 1: { // Alloc OLD_LEAF byte[]
                size_t len = 16U + ((size_t)b * 64U);
                FuzzByteArray *ba = (FuzzByteArray *)scalanative_GC_alloc_array(
                    fuzzByteArrRtti, len, 1U);
                ba->data[0] = 0x5AU;
                ba->data[len - 1U] = 0xA5U;
                void *curA = loadRootLvb(a);
                if (curA != NULL && HelixObject_SafeRtti(
                                        (const Object *)curA) == fuzzNodeRtti) {
                    FuzzNode *owner = (FuzzNode *)curA;
                    scalanative_GC_helix_atomic_store_ref(&owner->leaf, ba,
                                                          __ATOMIC_RELEASE);
                } else {
                    storeRoot(a, ba);
                    fuzzRootTags[a] = 0U;
                }
                break;
            }
            case 2: { // Alloc Humongous byte[] (> 128 KiB on 256 KiB regions)
                size_t len = 140000U + ((size_t)b * 1024U);
                FuzzByteArray *ba = (FuzzByteArray *)scalanative_GC_alloc_array(
                    fuzzByteArrRtti, len, 1U);
                ba->data[0] = 0x5AU;
                ba->data[len - 1U] = 0xA5U;
                storeRoot(a, ba);
                fuzzRootTags[a] = 0U;
                break;
            }
            case 3: { // Mutate node->next via real SATB + card write barrier
                void *curA = loadRootLvb(a);
                void *curB = loadRootLvb(b);
                if (curA != NULL && curB != NULL &&
                    HelixObject_SafeRtti((const Object *)curA) ==
                        fuzzNodeRtti &&
                    HelixObject_SafeRtti((const Object *)curB) ==
                        fuzzNodeRtti) {
                    FuzzNode *na = (FuzzNode *)curA;
                    scalanative_GC_helix_atomic_store_ref(&na->next, curB,
                                                          __ATOMIC_RELEASE);
                }
                break;
            }
            case 4: { // Permanently pin root[a] via scalanative_GC_helix_pin
                void *curA = loadRootLvb(a);
                if (curA != NULL) {
                    scalanative_GC_helix_pin(curA);
                }
                break;
            }
            case 5: { // Drop root[a]
                storeRoot(a, NULL);
                fuzzRootTags[a] = 0U;
                break;
            }
            case 6: // Trigger Young GC (disarm OOM longjmp around GC entry)
                fuzzOomJmp = NULL;
                (void)HelixCollector_CollectYoung(&helixHeap, true);
                fuzzOomJmp = &oomBuf;
                break;
            case 7: // Trigger Old GC
                fuzzOomJmp = NULL;
                (void)HelixCollector_CollectOld(&helixHeap, true);
                fuzzOomJmp = &oomBuf;
                break;
            case 8: // Trigger Full STW GC
                fuzzOomJmp = NULL;
                HelixCollector_CollectFullSTW(&helixHeap, true, false);
                fuzzOomJmp = &oomBuf;
                break;
            case 9: // Verify all live roots mid-sequence
                verifyAllRoots();
                break;
            case 10: { // Alloc & populate Object[] reference array
                int32_t len = 2 + (int32_t)(b % 14U);
                FuzzObjArray *oa = (FuzzObjArray *)scalanative_GC_alloc_array(
                    fuzzObjArrRtti, (size_t)len, sizeof(HelixRef_t));
                void *curB = loadRootLvb(b);
                if (curB != NULL && HelixObject_SafeRtti(
                                        (const Object *)curB) == fuzzNodeRtti) {
                    scalanative_GC_helix_atomic_store_ref(&oa->data[0], curB,
                                                          __ATOMIC_RELEASE);
                }
                storeRoot(a, oa);
                fuzzRootTags[a] = 0U;
                break;
            }
            case 11: { // Alloc 4x Medium Super-Region (`(0.5R, 2.0R]`, leaf or
                       // pointer-bearing Object[] exercising >64 KiB LVB queue)
                if ((b & 1U) == 0U) {
                    size_t len = 144000U + ((size_t)(b & 7U) * 40960U);
                    FuzzByteArray *ba =
                        (FuzzByteArray *)scalanative_GC_alloc_array(
                            fuzzByteArrRtti, len, 1U);
                    ba->data[0] = 0x5AU;
                    ba->data[len - 1U] = 0xA5U;
                    storeRoot(a, ba);
                    fuzzRootTags[a] = 0U;
                } else {
                    size_t elems = (144000U + ((size_t)(b & 3U) * 32768U)) /
                                   sizeof(HelixRef_t);
                    FuzzObjArray *oa =
                        (FuzzObjArray *)scalanative_GC_alloc_array(
                            fuzzObjArrRtti, elems, sizeof(HelixRef_t));
                    void *curB = loadRootLvb(b);
                    if (curB != NULL &&
                        HelixObject_SafeRtti((const Object *)curB) ==
                            fuzzNodeRtti) {
                        scalanative_GC_helix_atomic_store_ref(
                            &oa->data[0], curB, __ATOMIC_RELEASE);
                        scalanative_GC_helix_atomic_store_ref(
                            &oa->data[elems - 1U], curB, __ATOMIC_RELEASE);
                    }
                    storeRoot(a, oa);
                    fuzzRootTags[a] = 0U;
                }
                break;
            }
            case 12: { // Populate or clear weak slot pointing to FuzzNode
                uint32_t wIdx = b & 1U;
                void *curA = loadRootLvb(a);
                if (curA != NULL && HelixObject_SafeRtti(
                                        (const Object *)curA) == fuzzNodeRtti) {
                    atomic_store_explicit(&fuzzWeakSlots[wIdx], (uintptr_t)curA,
                                          memory_order_release);
                } else {
                    atomic_store_explicit(&fuzzWeakSlots[wIdx], 0U,
                                          memory_order_release);
                }
                break;
            }
            case 13: { // Advisory frame-boundary VSync-slack hint & assist
                static const uint64_t budgets[6] = {
                    0ULL,    (uint64_t)(int64_t)-1000LL,
                    500ULL,  2000ULL,
                    8000ULL, 1000000ULL};
                fuzzOomJmp = NULL;
                scalanative_GC_frame_hint(budgets[b % 6U]);
                fuzzOomJmp = &oomBuf;
                break;
            }
            case 14: { // Barrier-aware arraycopy_refs (cross-array & overlap)
                void *curA = loadRootLvb(a);
                void *curB = loadRootLvb(b);
                if (curA != NULL && curB != NULL &&
                    HelixObject_SafeRtti((const Object *)curA) ==
                        fuzzObjArrRtti &&
                    HelixObject_SafeRtti((const Object *)curB) ==
                        fuzzObjArrRtti) {
                    FuzzObjArray *dst = (FuzzObjArray *)curA;
                    FuzzObjArray *src = (FuzzObjArray *)curB;
                    int32_t n = dst->header.length < src->header.length
                                    ? dst->header.length
                                    : src->header.length;
                    if (n > 8) {
                        n = 8;
                    }
                    if (n >= 2) {
                        size_t cnt = (size_t)(n - 1);
                        if (dst == src) {
                            scalanative_GC_helix_arraycopy_refs(
                                &dst->data[1], &src->data[0], cnt);
                        } else {
                            scalanative_GC_helix_arraycopy_refs(
                                &dst->data[0], &src->data[0], cnt);
                        }
                    }
                }
                break;
            }
            case 15: { // Coalesced explicit collect + tail shrink
                fuzzOomJmp = NULL;
                scalanative_GC_collect();
                (void)HelixHeap_TryShrinkTail(&helixHeap);
                fuzzOomJmp = &oomBuf;
                break;
            }
            }
        }
        verifyAllRoots();
    }
    fuzzOomJmp = NULL;

    atomic_store_explicit(&fuzzWeakSlots[0], 0U, memory_order_release);
    atomic_store_explicit(&fuzzWeakSlots[1], 0U, memory_order_release);
    for (uint32_t i = 0U; i < FUZZ_ROOT_SLOTS; i++) {
        storeRoot(i, NULL);
        fuzzRootTags[i] = 0U;
    }
    atomic_store_explicit(&helixHeap.frameLoopActiveUntilNs, 0ULL,
                          memory_order_relaxed);
    HelixMutatorThread_ReturnToHost(currentMutatorThread);
    return 0;
}
