#if defined(SCALANATIVE_GC_IMMIX) || defined(SCALANATIVE_GC_COMMIX)

// The entry points of the GC interface (shared/ScalaNativeGC.h) that are the
// same for Immix and Commix. Each keeps its own initialization, small object
// allocation and collection (ImmixGC.c, CommixGC.c).

#include <stdlib.h>
#include <memory.h>
#include <stdatomic.h>
#include <assert.h>
#ifndef _WIN32
#include <pthread.h>
#endif
#include "shared/ScalaNativeGC.h"
#include "shared/GCTypes.h"
#include "shared/Parsing.h"
#include "shared/Log.h"
#include "shared/jmx.h"
#include "immix_commix/CollectorState.h"
#include "immix_commix/Settings.h"
#include "immix_commix/utils/MathUtils.h"
#if defined(SCALANATIVE_GC_IMMIX)
#include "immix/WeakReferences.h"
#elif defined(SCALANATIVE_GC_COMMIX)
#include "commix/WeakReferences.h"
#endif
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#include "immix_commix/Synchronizer.h"
#endif
#include "nativeThreadTLS.h"

void *scalanative_GC_alloc(Rtti *info, size_t size) {
    size = MathUtils_RoundToNextMultiple(size, ALLOCATION_ALIGNMENT);

    assert(size % ALLOCATION_ALIGNMENT == 0);

    Object *alloc;
    if (size >= LARGE_BLOCK_SIZE) {
        alloc = (Object *)LargeAllocator_Alloc(&heap, size);
    } else {
        alloc = (Object *)Allocator_Alloc(&heap, size);
    }
    Object_SetRtti((Object *)alloc, info);
    return (void *)alloc;
}

void *scalanative_GC_alloc_large(Rtti *info, size_t size) {
    size = MathUtils_RoundToNextMultiple(size, ALLOCATION_ALIGNMENT);

    Object *alloc = (Object *)LargeAllocator_Alloc(&heap, size);
    Object_SetRtti((Object *)alloc, info);
    return (void *)alloc;
}

// Too large to copy into every array allocation under LTO
NOINLINE void *scalanative_GC_alloc_array(Rtti *info, size_t length,
                                          size_t stride) {
    size_t size;
    // A size that a size_t cannot hold (on 32-bit platforms) is larger than
    // any heap: the largest aligned size stands for it, which the large-object
    // allocator turns into an OutOfMemoryError
    if (__builtin_mul_overflow(length, stride, &size) ||
        __builtin_add_overflow(size, (size_t)info->size, &size) ||
        size > MAX_ALLOCATION_SIZE)
        size = MAX_ALLOCATION_SIZE;
    ArrayHeader *alloc = (ArrayHeader *)scalanative_GC_alloc(info, size);
    alloc->length = length;
    alloc->stride = stride;
    return (void *)alloc;
}

void scalanative_GC_set_weak_references_collected_callback(
    WeakReferencesCollectedCallback callback) {
    WeakReferences_SetGCFinishedCallback(callback);
}

uint64_t scalanative_GC_wait_weak_refs_collected(uint64_t lastEpoch) {
    (void)lastEpoch;
    return 0ULL;
}

void scalanative_GC_notify_weak_refs_collected(void) {}

size_t scalanative_GC_get_pause_info_count(void) { return 0U; }
bool scalanative_GC_get_explicit_pinned_regions(uint64_t *outPermanentRegions,
                                                uint64_t *outTransientRegions) {
    if (outPermanentRegions != NULL) {
        *outPermanentRegions = 0ULL;
    }
    if (outTransientRegions != NULL) {
        *outTransientRegions = 0ULL;
    }
    return false;
}

bool scalanative_GC_get_alloc_stall_summary(uint64_t *outFields,
                                            size_t fieldCount) {
    if (outFields != NULL) {
        for (size_t i = 0U; i < fieldCount; i++) {
            outFields[i] = 0ULL;
        }
    }
    return false;
}

uint32_t scalanative_GC_get_memory_pressure_permille(void) { return 0U; }

void scalanative_GC_add_memory_pressure(int64_t deltaBytes) {
    (void)deltaBytes;
}

uint64_t scalanative_GC_get_external_memory_bytes(void) { return 0ULL; }

void scalanative_GC_set_alloc_deadline_ns(uint64_t deadlineMonoNs) {
    (void)deadlineMonoNs;
}

uint64_t scalanative_GC_get_alloc_deadline_ns(void) { return 0ULL; }

uint64_t scalanative_GC_set_alloc_timeout_ns(uint64_t timeoutNs) {
    (void)timeoutNs;
    return 0ULL;
}

void scalanative_GC_set_alloc_stall_exempt(bool exempt) { (void)exempt; }

bool scalanative_GC_is_alloc_stall_exempt(void) { return false; }

uint64_t scalanative_GC_swap_alloc_deadline_context(uint64_t packedCtx) {
    (void)packedCtx;
    return 0ULL;
}

void scalanative_GC_set_module_init_active(bool active) { (void)active; }

bool scalanative_GC_get_pause_info(size_t recentIndex, uint64_t *outFields,
                                   size_t fieldCount) {
    (void)recentIndex;
    (void)outFields;
    (void)fieldCount;
    return false;
}

bool scalanative_GC_dump_heap_hprof(const char *path, uint32_t flags) {
    (void)path;
    (void)flags;
    return false;
}

bool scalanative_GC_set_perfetto_trace_enabled(bool enabled) {
    (void)enabled;
    return false;
}

bool scalanative_GC_is_perfetto_trace_enabled(void) { return false; }

bool scalanative_GC_dump_perfetto_trace(const char *path) {
    (void)path;
    return false;
}

bool scalanative_GC_set_alloc_sample_rate(size_t meanBytes) {
    (void)meanBytes;
    return false;
}

size_t scalanative_GC_get_alloc_sample_rate(void) { return 0U; }

bool scalanative_GC_dump_alloc_profile(const char *path) {
    (void)path;
    return false;
}

size_t scalanative_GC_explain_retention(const void *targetAddr,
                                        size_t targetSize, char *outBuf,
                                        size_t outBufSize) {
    (void)targetAddr;
    (void)targetSize;
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    return 0U;
}

size_t scalanative_GC_explain_region_retention(uint32_t regionId, char *outBuf,
                                               size_t outBufSize) {
    (void)regionId;
    if (outBuf != NULL && outBufSize > 0U) {
        outBuf[0] = '\0';
    }
    return 0U;
}

bool scalanative_GC_get_native_memory_summary(int64_t *outFields,
                                              size_t fieldCount) {
    (void)outFields;
    (void)fieldCount;
    return false;
}

size_t scalanative_GC_format_native_memory_summary(char *outBuf,
                                                   size_t outBufLen) {
    if (outBuf != NULL && outBufLen > 0U) {
        outBuf[0] = '\0';
    }
    return 0U;
}

/* Get the minimum heap size */
/* If the user has set a minimum heap size using the GC_INITIAL_HEAP_SIZE
 * environment variable, */
/* then this size will be returned. */
/* Otherwise, the default minimum heap size will be returned.*/
size_t scalanative_GC_get_init_heapsize() { return Settings_MinHeapSize(); }

/* Get the maximum heap size */
/* If the user has set a maximum heap size using the GC_MAXIMUM_HEAP_SIZE
 * environment variable,*/
/* then this size will be returned.*/
/* Otherwise, the total size of the physical memory (guarded) will be returned*/
size_t scalanative_GC_get_max_heapsize() {
    return Parse_Env_Or_Default(
        "GC_MAXIMUM_HEAP_SIZE",
        GC_CONFIG_MAX_HEAP_SIZE_OR(Heap_getMemoryLimit()));
}

size_t scalanative_GC_get_used_heapsize() { return Heap_getMemoryUsed(&heap); }

// The same as the used heap size, which counts the whole heap
size_t scalanative_GC_get_total_heapsize() { return Heap_getMemoryUsed(&heap); }

// Only the free blocks, the free lines of recycled blocks are counted at the
// end of a collection and not when they are allocated into. Commix rebuilds
// the count while it sweeps, so its value is approximate until the next
// collection.
size_t scalanative_GC_get_free_heapsize() {
    size_t total = Heap_getMemoryUsed(&heap);
    uint64_t free64 = (uint64_t)atomic_load(&blockAllocator.freeBlockCount) *
                      (uint64_t)SPACE_USED_PER_BLOCK;
    return free64 < (uint64_t)total ? (size_t)free64 : total;
}

// The lock keeps the heap from growing or shrinking in between
void scalanative_GC_get_heap_usage(size_t *total, size_t *free) {
    BlockAllocator_Acquire(&blockAllocator);
    if (total != NULL) {
        *total = scalanative_GC_get_total_heapsize();
    }
    if (free != NULL) {
        *free = scalanative_GC_get_free_heapsize();
    }
    BlockAllocator_Release(&blockAllocator);
}

size_t scalanative_GC_get_heap_limit() { return heap.maxHeapSize; }

size_t scalanative_GC_stats_collection_total() {
    return jmx_stats_get_collection_total();
}

size_t scalanative_GC_stats_collection_duration_total() {
    return jmx_stats_get_collection_duration_total();
}

void *scalanative_GC_get_current_thread_handle() {
    return GC_METRICS_ENABLED ? currentMutatorThread : NULL;
}

uint64_t scalanative_GC_get_current_thread_allocated_bytes() {
    MutatorThread *self = currentMutatorThread;
    if (!GC_METRICS_ENABLED || self == NULL)
        return 0;
    return Allocator_getAllocatedBytes(&self->allocator);
}

static uint64_t allocatedBytesOf(MutatorThread *thread) {
    if (thread == currentMutatorThread)
        return Allocator_getAllocatedBytes(&thread->allocator);
    return Allocator_getAllocatedBytesRacy(&thread->allocator);
}

// The list lock keeps the thread alive while it is read
int64_t scalanative_GC_get_thread_allocated_bytes(void *handle) {
    int64_t result = -1;
    if (handle == NULL)
        return result;
    MutatorThreads_lockRead();
    MutatorThreads_foreach(mutatorThreads, node) {
        if (node->value == (MutatorThread *)handle) {
            result = (int64_t)allocatedBytesOf(node->value);
            break;
        }
    }
    MutatorThreads_unlockRead();
    return result;
}

uint64_t MutatorThreads_allocatedBytes(void) {
    uint64_t total = atomic_load_explicit(&MutatorThreads_exitedAllocatedBytes,
                                          memory_order_relaxed);
    MutatorThreads_foreach(mutatorThreads, node) {
        total += allocatedBytesOf(node->value);
    }
    return total;
}

uint64_t scalanative_GC_get_total_allocated_bytes() {
    if (!GC_METRICS_ENABLED)
        return 0;
    MutatorThreads_lockRead();
    uint64_t total = MutatorThreads_allocatedBytes();
    MutatorThreads_unlockRead();
    return total;
}

void scalanative_GC_add_roots(void *addr_low, void *addr_high) {
    AddressRange range = {addr_low, addr_high};
    if (!GC_Roots_Add(customRoots, range))
        abort();
}

void scalanative_GC_add_zone_roots(void *addr_low, void *addr_high) {
    scalanative_GC_add_roots(addr_low, addr_high);
}

void scalanative_GC_remove_roots(void *addr_low, void *addr_high) {
    AddressRange range = {addr_low, addr_high};
    GC_Roots_RemoveByRange(customRoots, range);
}

typedef void *RoutineArgs;
typedef struct {
    ThreadStartRoutine fn;
    RoutineArgs args;
} WrappedFunctionCallArgs;

extern void scalanative_StackOverflowGuards_close(void);
#ifdef _WIN32
static INIT_ONCE proxyThreadKeyOnce = INIT_ONCE_STATIC_INIT;
static DWORD proxyThreadKey = FLS_OUT_OF_INDEXES;
typedef BOOLEAN(NTAPI *ShutdownInProgressFn)(void);
static ShutdownInProgressFn shutdownInProgress;
// Also runs when the routine ends with ExitThread, which skips the code after
// the call in ProxyThreadStartRoutine.
static void CALLBACK ProxyThreadCleanup(void *mutator) {
    // Other threads may be gone holding the mutators lock.
    if (mutator == NULL || (shutdownInProgress != NULL && shutdownInProgress()))
        return;
    // Compiler TLS can be released before FLS callbacks run.
    currentMutatorThread = (MutatorThread *)mutator;
    MutatorThread_delete(currentMutatorThread);
}
static BOOL CALLBACK ProxyThreadKey_init(PINIT_ONCE once, PVOID arg,
                                         PVOID *context) {
    (void)once;
    (void)arg;
    (void)context;
    HMODULE ntdll = GetModuleHandleW(L"ntdll.dll");
    FARPROC probe =
        ntdll ? GetProcAddress(ntdll, "RtlDllShutdownInProgress") : NULL;
    shutdownInProgress = (ShutdownInProgressFn)(uintptr_t)probe;
    proxyThreadKey = FlsAlloc(ProxyThreadCleanup);
    return proxyThreadKey != FLS_OUT_OF_INDEXES;
}
#else
// Also runs on pthread_exit, which does not return to the code below.
static void ProxyThreadCleanup(void *unused) {
    (void)unused;
    scalanative_StackOverflowGuards_close();
    if (currentMutatorThread != NULL)
        MutatorThread_delete(currentMutatorThread);
}
#ifdef __GLIBC__
// glibc's pthread_cleanup_push requires __gcc_personality_v0 with -fexceptions
static pthread_once_t proxyThreadKeyOnce = PTHREAD_ONCE_INIT;
static pthread_key_t proxyThreadKey;
static void ProxyThreadKey_init(void) {
    if (pthread_key_create(&proxyThreadKey, ProxyThreadCleanup) != 0)
        abort();
}
#endif
#endif

#ifdef _WIN32
static ThreadRoutineReturnType WINAPI ProxyThreadStartRoutine(void *args) {
#else
static ThreadRoutineReturnType ProxyThreadStartRoutine(void *args) {
#endif
    volatile word_t stackBottom = 0;
    stackBottom = (word_t)&stackBottom;
    WrappedFunctionCallArgs *wrapped = (WrappedFunctionCallArgs *)args;
    ThreadStartRoutine originalFn = wrapped->fn;
    RoutineArgs originalArgs = wrapped->args;

    free(args);
    if (!MutatorThread_init((Field_t *)stackBottom))
        abort();
#ifdef _WIN32
    if (!InitOnceExecuteOnce(&proxyThreadKeyOnce, ProxyThreadKey_init, NULL,
                             NULL) ||
        !FlsSetValue(proxyThreadKey, currentMutatorThread))
        abort();
    originalFn(originalArgs);
    FlsSetValue(proxyThreadKey, NULL);
    scalanative_StackOverflowGuards_close();
    MutatorThread_delete(currentMutatorThread);
#else
#ifdef __GLIBC__
    pthread_once(&proxyThreadKeyOnce, ProxyThreadKey_init);
    // Destructors run only for non-NULL values
    if (pthread_setspecific(proxyThreadKey, &proxyThreadKey) != 0)
        abort();
    originalFn(originalArgs);
    pthread_setspecific(proxyThreadKey, NULL);
    ProxyThreadCleanup(NULL);
#else
    pthread_cleanup_push(ProxyThreadCleanup, NULL);
    originalFn(originalArgs);
    pthread_cleanup_pop(1);
#endif
#endif
    return (ThreadRoutineReturnType)0;
}

#ifdef _WIN32
HANDLE scalanative_GC_CreateThread(LPSECURITY_ATTRIBUTES threadAttributes,
                                   SIZE_T stackSize, ThreadStartRoutine routine,
                                   RoutineArgs args, DWORD creationFlags,
                                   DWORD *threadId) {
    WrappedFunctionCallArgs *proxyArgs =
        (WrappedFunctionCallArgs *)malloc(sizeof(WrappedFunctionCallArgs));
    proxyArgs->fn = routine;
    proxyArgs->args = args;
    return CreateThread(threadAttributes, stackSize,
                        (ThreadStartRoutine)&ProxyThreadStartRoutine,
                        (RoutineArgs)proxyArgs, creationFlags, threadId);
}
#else
int scalanative_GC_pthread_create(pthread_t *thread, pthread_attr_t *attr,
                                  ThreadStartRoutine routine,
                                  RoutineArgs args) {
    WrappedFunctionCallArgs *proxyArgs =
        (WrappedFunctionCallArgs *)malloc(sizeof(WrappedFunctionCallArgs));
    proxyArgs->fn = routine;
    proxyArgs->args = args;
    return pthread_create(thread, attr,
                          (ThreadStartRoutine)&ProxyThreadStartRoutine,
                          (RoutineArgs)proxyArgs);
}
#endif

void scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState state) {
    if (state == GC_MutatorThreadState_Managed) {
        MutatorThread_admit(currentMutatorThread);
        return;
    }
    // Capture the caller's callee-saved registers before this function needs
    // any of them: nothing here is live across the capture.
    RegistersCapture(MutatorThread_current()->registersBuffer);
    MutatorThread_enterUnmanaged(MutatorThread_current());
}

void scalanative_GC_yield() {
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (atomic_load_explicit(&Synchronizer_stopThreads, memory_order_relaxed))
        Synchronizer_yield();
#endif
}

#endif // SCALANATIVE_GC_IMMIX || SCALANATIVE_GC_COMMIX
