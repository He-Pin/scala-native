#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixFootprint.h"
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include "nativeMemory.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef PSAPI_VERSION
#define PSAPI_VERSION 2
#endif
#include <malloc.h>
#include <windows.h>
#include <psapi.h>
#else
#include <errno.h>
#include <fcntl.h>
#include <sys/resource.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach/mach_init.h>
#include <mach/task.h>
#include <mach/task_info.h>
#include <sys/sysctl.h>
#elif defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__) ||   \
    defined(__DragonFly__)
#include <sys/sysctl.h>
#endif
#endif
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

_Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint64_t)
    g_helixFootprintCur[HELIX_FOOTPRINT_BUCKET_COUNT] = {0};
_Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint64_t)
    g_helixFootprintPeak[HELIX_FOOTPRINT_BUCKET_COUNT] = {0};
_Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint64_t)
    g_helixFootprintRuntimeCombinedPeak = 0ULL;
_Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint64_t)
    g_helixFootprintThreadStackBytes = 0ULL;
_Alignas(HELIX_CACHE_LINE_SIZE) _Atomic(uint32_t)
    g_helixFootprintActiveHeaps = 0U;
_Alignas(HELIX_CACHE_LINE_SIZE) static _Atomic(size_t)
    g_helixRuntimeCacheLineSize = 0U;

static _Atomic(bool) g_helixFootprintOomPrinted = false;
static _Atomic(bool) g_helixFootprintExitPrinted = false;
static _Atomic(bool) g_helixFootprintForkDisabled = false;

HELIX_INTERNAL void HelixFootprint_OnHeapInit(void) {
    atomic_fetch_add_explicit(&g_helixFootprintActiveHeaps, 1U,
                              memory_order_acq_rel);
}

HELIX_INTERNAL uint32_t HelixFootprint_OnHeapShutdown(void) {
    uint32_t cur = atomic_load_explicit(&g_helixFootprintActiveHeaps,
                                        memory_order_acquire);
    while (cur > 0U) {
        if (atomic_compare_exchange_weak_explicit(
                &g_helixFootprintActiveHeaps, &cur, cur - 1U,
                memory_order_acq_rel, memory_order_acquire)) {
            return cur - 1U;
        }
    }
    return 0U;
}

HELIX_INTERNAL void
HelixFootprint_AfterForkChild(uint64_t survivingRuntimeBytes,
                              uint64_t survivingDiagBytes) {
    // Multi-threaded `fork()` children abandon transient parent-allocated
    // work/overflow/trace chunks without calling `free()`
    // (async-signal-safety), while retaining persistent heap-owned tables that
    // `HelixHeap_Shutdown` will free later. Reset counters to the exact
    // surviving byte totals so child shutdown leak & underflow checks remain
    // exact. Combined runtime bytes are derived directly from
    // `Cur[RUNTIME_BUFFERS] + Cur[MUTATOR_NODES]`, removing any call-order
    // coupling against `HelixMutatorThreads_AfterForkChild`.
    atomic_store_explicit(&g_helixFootprintCur[HELIX_FOOTPRINT_RUNTIME_BUFFERS],
                          survivingRuntimeBytes, memory_order_release);
    atomic_store_explicit(
        &g_helixFootprintCur[HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS],
        survivingDiagBytes, memory_order_release);
    atomic_store_explicit(&g_helixFootprintOomPrinted, false,
                          memory_order_relaxed);
    atomic_store_explicit(&g_helixFootprintForkDisabled, true,
                          memory_order_release);
}

HELIX_INTERNAL void HelixFootprint_ResetOomPrintLatch(void) {
    atomic_store_explicit(&g_helixFootprintOomPrinted, false,
                          memory_order_release);
}

HELIX_INTERNAL void HelixFootprint_ResetExitPrintLatch(void) {
    atomic_store_explicit(&g_helixFootprintExitPrinted, false,
                          memory_order_release);
}

static inline int64_t helixClampU64ToI64(uint64_t v) {
    return (v > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)v;
}

static inline uint64_t helixSatAddU64(uint64_t a, uint64_t b) {
    return (b > (UINT64_MAX - a)) ? UINT64_MAX : (a + b);
}

#if defined(_MSC_VER)
#define HELIX_FP_NOINLINE __declspec(noinline)
#elif defined(__GNUC__) || defined(__clang__)
#define HELIX_FP_NOINLINE __attribute__((noinline))
#else
#define HELIX_FP_NOINLINE
#endif

static inline bool helixIsValidCacheLine(size_t v) {
    return v >= 32U && v <= 256U && (v & (v - 1U)) == 0U;
}

static size_t helixSanitizeAllocAlignment(size_t alignment) {
    if (alignment > 4096U) {
        return 0U;
    }
    size_t minAlign = sizeof(void *);
    if (minAlign < (size_t)HELIX_CACHE_LINE_SIZE) {
        minAlign = (size_t)HELIX_CACHE_LINE_SIZE;
    }
    size_t align = minAlign;
    while (align < alignment) {
        align <<= 1;
    }
    return (align <= 4096U) ? align : 0U;
}

static HELIX_FP_NOINLINE size_t helixProbeHostCacheLineSizeOnce(void) {
    size_t probed = 0U;
#if defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(TARGET_PLAYDATE) ||        \
    defined(__wasm__)
    probed = (size_t)HELIX_CACHE_LINE_SIZE;
#elif defined(_WIN32)
    DWORD savedErr = GetLastError();
    SYSTEM_LOGICAL_PROCESSOR_INFORMATION stackBuf[64];
    SYSTEM_LOGICAL_PROCESSOR_INFORMATION *buf = stackBuf;
    DWORD bufBytes = (DWORD)sizeof(stackBuf);
    bool heapAlloc = false;
    BOOL ok = GetLogicalProcessorInformation(buf, &bufBytes);
    if (!ok && GetLastError() == ERROR_INSUFFICIENT_BUFFER &&
        bufBytes > (DWORD)sizeof(stackBuf) && bufBytes <= (DWORD)(1U << 20)) {
        buf = (SYSTEM_LOGICAL_PROCESSOR_INFORMATION *)malloc((size_t)bufBytes);
        if (buf != NULL) {
            heapAlloc = true;
            ok = GetLogicalProcessorInformation(buf, &bufBytes);
        }
    }
    if (ok && buf != NULL) {
        DWORD count = bufBytes / (DWORD)sizeof(buf[0]);
        for (DWORD i = 0U; i < count; i++) {
            if (buf[i].Relationship == RelationCache &&
                buf[i].Cache.Level == 1 &&
                (buf[i].Cache.Type == CacheData ||
                 buf[i].Cache.Type == CacheUnified)) {
                size_t line = (size_t)buf[i].Cache.LineSize;
                if (helixIsValidCacheLine(line) && line > probed) {
                    probed = line;
                }
            }
        }
    }
    if (heapAlloc) {
        free(buf);
    }
    SetLastError(savedErr);
#else
    int savedErrno = errno;
#if defined(__APPLE__)
    uint64_t val64 = 0ULL;
    size_t len = sizeof(val64);
    if (sysctlbyname("hw.cachelinesize", &val64, &len, NULL, 0) == 0 &&
        len == sizeof(val64) && val64 <= 256ULL &&
        helixIsValidCacheLine((size_t)val64)) {
        probed = (size_t)val64;
    } else {
        int val32 = 0;
        len = sizeof(val32);
        if (sysctlbyname("hw.cachelinesize", &val32, &len, NULL, 0) == 0 &&
            len == sizeof(val32) && val32 > 0 &&
            helixIsValidCacheLine((size_t)val32)) {
            probed = (size_t)val32;
        }
    }
#elif defined(__linux__)
#ifdef _SC_LEVEL1_DCACHE_LINESIZE
    long sc = sysconf(_SC_LEVEL1_DCACHE_LINESIZE);
    if (sc > 0L && sc <= 256L && helixIsValidCacheLine((size_t)sc)) {
        probed = (size_t)sc;
    }
#endif
    if (probed == 0U) {
        int fd = open(
            "/sys/devices/system/cpu/cpu0/cache/index0/coherency_line_size",
            O_RDONLY | O_CLOEXEC);
        if (fd >= 0) {
            char buf[32];
            ssize_t n;
            do {
                n = read(fd, buf, sizeof(buf) - 1U);
            } while (n < 0 && errno == EINTR);
            (void)close(fd);
            if (n > 0) {
                buf[(size_t)n] = '\0';
                size_t val = 0U;
                bool any = false;
                for (const char *p = buf; *p >= '0' && *p <= '9'; p++) {
                    any = true;
                    val = val * 10U + (size_t)(*p - '0');
                    if (val > 256U) {
                        val = 0U;
                        break;
                    }
                }
                if (any && helixIsValidCacheLine(val)) {
                    probed = val;
                }
            }
        }
    }
#if defined(__aarch64__)
    if (probed == 0U) {
        uint64_t ctr = 0ULL;
        __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
        unsigned dminShift = (unsigned)((ctr >> 16) & 0xFU);
        unsigned cwgShift = (unsigned)((ctr >> 24) & 0xFU);
        size_t dminLine = (dminShift >= 3U && dminShift <= 6U)
                              ? ((size_t)4U << dminShift)
                              : 0U;
        size_t cwgLine =
            (cwgShift >= 3U && cwgShift <= 6U) ? ((size_t)4U << cwgShift) : 0U;
        size_t armLine = (cwgLine > dminLine) ? cwgLine : dminLine;
        if (helixIsValidCacheLine(armLine)) {
            probed = armLine;
        }
    }
#endif
#elif defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__) ||   \
    defined(__DragonFly__)
#ifdef _SC_LEVEL1_DCACHE_LINESIZE
    long sc = sysconf(_SC_LEVEL1_DCACHE_LINESIZE);
    if (sc > 0L && sc <= 256L && helixIsValidCacheLine((size_t)sc)) {
        probed = (size_t)sc;
    }
#endif
#if defined(CTL_HW) && defined(HW_CACHELINESIZE)
    if (probed == 0U) {
        int mib[2] = {CTL_HW, HW_CACHELINESIZE};
        int val = 0;
        size_t len = sizeof(val);
        if (sysctl(mib, 2U, &val, &len, NULL, 0) == 0 && len == sizeof(val) &&
            val > 0 && helixIsValidCacheLine((size_t)val)) {
            probed = (size_t)val;
        }
    }
#endif
#endif
    errno = savedErrno;
#endif
    size_t result = (size_t)HELIX_CACHE_LINE_SIZE;
    if (helixIsValidCacheLine(probed) && probed >= result) {
        result = probed;
    }
    return result;
}

HELIX_INTERNAL size_t HelixFootprint_RuntimeCacheLineSize(void) {
    // 3-state single-publication CAS latch:
    //   0 = uninitialized, 1 = probe in progress, >= 32 = published pow2 size.
    size_t cached = atomic_load_explicit(&g_helixRuntimeCacheLineSize,
                                         memory_order_relaxed);
    if (cached >= 32U) {
        return cached;
    }
    for (;;) {
        size_t expected = 0U;
        if (atomic_compare_exchange_strong_explicit(
                &g_helixRuntimeCacheLineSize, &expected, 1U,
                memory_order_acq_rel, memory_order_acquire)) {
            size_t detected = helixProbeHostCacheLineSizeOnce();
            atomic_store_explicit(&g_helixRuntimeCacheLineSize, detected,
                                  memory_order_release);
            return detected;
        }
        if (expected >= 32U) {
            return expected;
        }
        // Another thread is executing the one-time OS probe; spin briefly
        // until it publishes the single deterministic value.
        do {
            cached = atomic_load_explicit(&g_helixRuntimeCacheLineSize,
                                          memory_order_acquire);
        } while (cached == 1U);
        if (cached >= 32U) {
            return cached;
        }
    }
}

HELIX_INTERNAL void *HelixFootprint_AlignedCalloc(HelixFootprintBucket bucket,
                                                  size_t alignment,
                                                  size_t size) {
    if (size == 0U) {
        return NULL;
    }
    size_t align = helixSanitizeAllocAlignment(alignment);
    if (align == 0U) {
        return NULL;
    }
    void *p = NULL;
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    size_t extra = (align - 1U) + sizeof(void *);
    if (size > (SIZE_MAX - extra)) {
        return NULL;
    }
    void *raw = calloc(1U, size + extra);
    if (raw == NULL) {
        return NULL;
    }
    uintptr_t base = (uintptr_t)raw + sizeof(void *);
    uintptr_t aligned =
        (base + (uintptr_t)(align - 1U)) & ~((uintptr_t)(align - 1U));
    ((void **)aligned)[-1] = raw;
    p = (void *)aligned;
#elif defined(_WIN32)
    p = _aligned_malloc(size, align);
    if (p == NULL) {
        return NULL;
    }
    memset(p, 0, size);
#else
    if (posix_memalign(&p, align, size) != 0) {
        return NULL;
    }
    memset(p, 0, size);
#endif
    HelixFootprint_Add(bucket, size);
    return p;
}

HELIX_INTERNAL void HelixFootprint_AlignedFree(HelixFootprintBucket bucket,
                                               void *ptr, size_t size) {
    if (ptr == NULL) {
        return;
    }
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    void *raw = ((void **)ptr)[-1];
    free(raw);
#elif defined(_WIN32)
    _aligned_free(ptr);
#else
    free(ptr);
#endif
    HelixFootprint_Sub(bucket, size);
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
// =============================================================================
// Portable OS Process RSS & Peak RSS Probing (Zero Heap Allocation)
// =============================================================================
static void helixProbeProcessRss(int64_t *outCurrentRss, int64_t *outPeakRss) {
    int64_t curRss = -1LL;
    int64_t peakRss = -1LL;

#if defined(__APPLE__)
    struct mach_task_basic_info info;
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&info,
                  &count) == KERN_SUCCESS) {
        curRss = helixClampU64ToI64((uint64_t)info.resident_size);
        if (info.resident_size_max > 0U) {
            peakRss = helixClampU64ToI64((uint64_t)info.resident_size_max);
        }
    }
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0 && ru.ru_maxrss > 0L) {
        // On Apple platforms `ru_maxrss` is reported directly in bytes.
        int64_t ruPeak = (int64_t)ru.ru_maxrss;
        if (ruPeak > peakRss) {
            peakRss = ruPeak;
        }
    }
    if (curRss >= 0LL && peakRss < curRss) {
        peakRss = curRss;
    }
#elif defined(__linux__)
    int fd = open("/proc/self/statm", O_RDONLY | O_CLOEXEC);
    if (fd >= 0) {
        char buf[128];
        ssize_t n;
        do {
            n = read(fd, buf, sizeof(buf) - 1U);
        } while (n < 0 && errno == EINTR);
        (void)close(fd);
        if (n > 0) {
            buf[(size_t)n] = '\0';
            // /proc/self/statm: "<size> <resident> <shared> ..." in pages.
            const char *p = buf;
            while (*p == ' ' || *p == '\t') {
                p++;
            }
            while (*p >= '0' && *p <= '9') {
                p++;
            }
            while (*p == ' ' || *p == '\t') {
                p++;
            }
            uint64_t residentPages = 0ULL;
            bool parsed = false;
            while (*p >= '0' && *p <= '9') {
                parsed = true;
                uint64_t digit = (uint64_t)(*p - '0');
                if (residentPages > ((UINT64_MAX - digit) / 10ULL)) {
                    residentPages = UINT64_MAX;
                } else {
                    residentPages = residentPages * 10ULL + digit;
                }
                p++;
            }
            long pageSize = sysconf(_SC_PAGESIZE);
            if (parsed && pageSize > 0L) {
                uint64_t ps = (uint64_t)pageSize;
                uint64_t bytes = (residentPages > (UINT64_MAX / ps))
                                     ? UINT64_MAX
                                     : (residentPages * ps);
                curRss = helixClampU64ToI64(bytes);
            }
        }
    }
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0 && ru.ru_maxrss > 0L) {
        // On Linux `ru_maxrss` is reported in KiB.
        uint64_t kb = (uint64_t)ru.ru_maxrss;
        uint64_t bytes =
            (kb > (UINT64_MAX / 1024ULL)) ? UINT64_MAX : (kb * 1024ULL);
        peakRss = helixClampU64ToI64(bytes);
    }
    if (curRss >= 0LL && peakRss < curRss) {
        peakRss = curRss;
    }
#elif defined(_WIN32)
    PROCESS_MEMORY_COUNTERS pmc;
    memset(&pmc, 0, sizeof(pmc));
    pmc.cb = sizeof(pmc);
    if (GetProcessMemoryInfo(GetCurrentProcess(), &pmc, sizeof(pmc))) {
        curRss = helixClampU64ToI64((uint64_t)pmc.WorkingSetSize);
        peakRss = helixClampU64ToI64((uint64_t)pmc.PeakWorkingSetSize);
        if (peakRss < curRss) {
            peakRss = curRss;
        }
    }
#endif

    *outCurrentRss = curRss;
    *outPeakRss = peakRss;
}
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

// =============================================================================
// Snapshot Collector (O(1) Zero-Allocation Fixed-Slot ABI)
// =============================================================================
HELIX_INTERNAL bool HelixFootprint_GetSummary(int64_t *outFields,
                                              size_t fieldCount,
                                              bool includeExternalProbes) {
    if (outFields == NULL || fieldCount == 0U) {
        return false;
    }
    HelixHeapFootprintCore core;
    HelixHeap_ReadGlobalFootprintCore(&core);
    if (!core.initialized) {
        return false;
    }

    int64_t fields[HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT];
    for (size_t i = 0U; i < HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT; i++) {
        fields[i] = -1LL;
    }

    fields[HELIX_MEM_HEAP_RESERVED] =
        helixClampU64ToI64(core.heapReservedBytes);
    fields[HELIX_MEM_HEAP_COMMITTED] =
        helixClampU64ToI64(core.heapCommittedBytes);
    fields[HELIX_MEM_HEAP_USED] = helixClampU64ToI64(core.heapUsedBytes);
    fields[HELIX_MEM_HEAP_FREE_DIRTY] =
        helixClampU64ToI64(core.heapFreeDirtyBytes);
    fields[HELIX_MEM_HEAP_FREE_MUZZY] =
        helixClampU64ToI64(core.heapFreeMuzzyBytes);
    fields[HELIX_MEM_HEAP_FREE_CLEAN] =
        helixClampU64ToI64(core.heapFreeCleanBytes);

    fields[HELIX_MEM_META_REGION_TABLE] =
        helixClampU64ToI64(core.metaBytes[HELIX_BACKING_CAT_REGION_TABLE]);
    fields[HELIX_MEM_META_CARD_TABLES] =
        helixClampU64ToI64(core.metaBytes[HELIX_BACKING_CAT_CARD_TABLES]);
    fields[HELIX_MEM_META_BITMAPS] = helixClampU64ToI64(
        core.metaBytes[HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS]);
    fields[HELIX_MEM_META_RSETS] =
        helixClampU64ToI64(core.metaBytes[HELIX_BACKING_CAT_REMEMBERED_SETS]);
    fields[HELIX_MEM_META_OTHER] =
        helixClampU64ToI64(core.metaBytes[HELIX_BACKING_CAT_OTHER_METADATA]);

    uint64_t rtCur = HelixFootprint_RuntimeCombinedCurrentBytes();
    uint64_t rtPeak = HelixFootprint_RuntimeCombinedPeakBytes();
    if (rtPeak < rtCur) {
        rtPeak = rtCur;
    }
    uint64_t diagCur =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS);
    uint64_t diagPeak =
        HelixFootprint_BucketPeakBytes(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS);
    if (diagPeak < diagCur) {
        diagPeak = diagCur;
    }
    fields[HELIX_MEM_RUNTIME_BUFFERS_CURRENT] = helixClampU64ToI64(rtCur);
    fields[HELIX_MEM_RUNTIME_BUFFERS_PEAK] = helixClampU64ToI64(rtPeak);
    fields[HELIX_MEM_DIAGNOSTICS_CURRENT] = helixClampU64ToI64(diagCur);
    fields[HELIX_MEM_DIAGNOSTICS_PEAK] = helixClampU64ToI64(diagPeak);

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // Pure relaxed atomic loads: safe even on OOM / slow-path diagnostics.
    int64_t zStats[3] = {0LL, 0LL, 0LL};
    scalanative_zone_stats(zStats);
    fields[HELIX_MEM_ZONE_COUNT] = zStats[0] >= 0LL ? zStats[0] : 0LL;
    fields[HELIX_MEM_ZONE_CLAIMED] = zStats[1] >= 0LL ? zStats[1] : 0LL;
    fields[HELIX_MEM_ZONE_RESERVED] = zStats[2] >= 0LL ? zStats[2] : 0LL;

    if (includeExternalProbes) {
        int64_t libcUsed = -1LL;
        int64_t libcCommitted = -1LL;
        if (scalanative_native_heap_usage(&libcUsed, &libcCommitted)) {
            fields[HELIX_MEM_LIBC_MALLOC_USED] = libcUsed;
            fields[HELIX_MEM_LIBC_MALLOC_COMMITTED] = libcCommitted;
        }
        int64_t curRss = -1LL;
        int64_t peakRss = -1LL;
        helixProbeProcessRss(&curRss, &peakRss);
        fields[HELIX_MEM_PROCESS_RSS_CURRENT] = curRss;
        fields[HELIX_MEM_PROCESS_RSS_PEAK] = peakRss;
    }
#else
    (void)includeExternalProbes;
#endif

    fields[HELIX_MEM_THREAD_STACKS] = HelixFootprint_ThreadStackBytes();

    // Derive residual process RSS not directly covered by resident heap pages
    // (used + freeDirty + freeMuzzy; freeClean pages are released) and the C
    // heap (`libcMallocCommittedBytes`, which already encompasses malloc-backed
    // runtime buffers, diagnostics, and zones). Virtual reservations for
    // demand-paged GC metadata and thread stacks are intentionally NOT
    // subtracted here (to avoid over-subtracting untouched pages), so resident
    // metadata pages, touched thread-stack pages, executables/shared libraries,
    // and direct native `mmap` regions appear in `otherNativeBytes`.
    if (fields[HELIX_MEM_PROCESS_RSS_CURRENT] >= 0LL) {
        uint64_t rss = (uint64_t)fields[HELIX_MEM_PROCESS_RSS_CURRENT];
        uint64_t heapResidentEst = helixSatAddU64(
            helixSatAddU64(core.heapUsedBytes, core.heapFreeDirtyBytes),
            core.heapFreeMuzzyBytes);
        uint64_t mallocBackedMin = helixSatAddU64(rtCur, diagCur);
        if (fields[HELIX_MEM_ZONE_RESERVED] > 0LL) {
            mallocBackedMin = helixSatAddU64(
                mallocBackedMin, (uint64_t)fields[HELIX_MEM_ZONE_RESERVED]);
        }
        uint64_t cAllocEst = mallocBackedMin;
        if (fields[HELIX_MEM_LIBC_MALLOC_COMMITTED] > 0LL &&
            (uint64_t)fields[HELIX_MEM_LIBC_MALLOC_COMMITTED] > cAllocEst) {
            cAllocEst = (uint64_t)fields[HELIX_MEM_LIBC_MALLOC_COMMITTED];
        }
        uint64_t accounted = helixSatAddU64(heapResidentEst, cAllocEst);
        uint64_t other = (rss > accounted) ? (rss - accounted) : 0ULL;
        fields[HELIX_MEM_OTHER_NATIVE] = helixClampU64ToI64(other);
    }

    size_t nCopy = fieldCount < (size_t)HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT
                       ? fieldCount
                       : (size_t)HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT;
    for (size_t i = 0U; i < nCopy; i++) {
        outFields[i] = fields[i];
    }
    return true;
}

// =============================================================================
// Pure Stack Zero-Allocation Text Report Formatter (No snprintf / No malloc)
// =============================================================================
typedef struct HelixFmtBuf {
    char *dst;
    size_t cap;
    size_t pos;
    size_t total;
} HelixFmtBuf;

static void helixFmtChar(HelixFmtBuf *b, char c) {
    if (b->dst != NULL && b->cap > 0U && (b->pos + 1U) < b->cap) {
        b->dst[b->pos++] = c;
    }
    b->total++;
}

static void helixFmtStr(HelixFmtBuf *b, const char *s) {
    if (s == NULL) {
        return;
    }
    while (*s != '\0') {
        helixFmtChar(b, *s++);
    }
}

static void helixFmtU64(HelixFmtBuf *b, uint64_t v) {
    char tmp[24];
    size_t n = 0U;
    if (v == 0ULL) {
        tmp[n++] = '0';
    } else {
        while (v > 0ULL && n < sizeof(tmp)) {
            tmp[n++] = (char)('0' + (v % 10ULL));
            v /= 10ULL;
        }
    }
    while (n > 0U) {
        helixFmtChar(b, tmp[--n]);
    }
}

static void helixFmtBytes(HelixFmtBuf *b, int64_t v) {
    if (v < 0LL) {
        helixFmtStr(b, "n/a");
        return;
    }
    uint64_t u = (uint64_t)v;
    helixFmtU64(b, u);
    helixFmtStr(b, " B");
    if (u >= (1024ULL * 1024ULL)) {
        uint64_t whole = u / (1024ULL * 1024ULL);
        uint64_t rem = u % (1024ULL * 1024ULL);
        uint64_t tenth = (rem * 10ULL) / (1024ULL * 1024ULL);
        helixFmtStr(b, " (");
        helixFmtU64(b, whole);
        helixFmtChar(b, '.');
        helixFmtU64(b, tenth);
        helixFmtStr(b, " MiB)");
    } else if (u >= 1024ULL) {
        uint64_t whole = u / 1024ULL;
        uint64_t rem = u % 1024ULL;
        uint64_t tenth = (rem * 10ULL) / 1024ULL;
        helixFmtStr(b, " (");
        helixFmtU64(b, whole);
        helixFmtChar(b, '.');
        helixFmtU64(b, tenth);
        helixFmtStr(b, " KiB)");
    }
}

HELIX_INTERNAL size_t HelixFootprint_FormatSummary(char *outBuf,
                                                   size_t outBufLen,
                                                   bool includeExternalProbes) {
    if (outBuf != NULL && outBufLen > 0U) {
        outBuf[0] = '\0';
    }
    int64_t f[HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT];
    if (!HelixFootprint_GetSummary(f, HELIX_NATIVE_MEMORY_SUMMARY_FIELD_COUNT,
                                   includeExternalProbes)) {
        return 0U;
    }

    uint64_t metaTotalU64 = 0ULL;
    for (int idx = HELIX_MEM_META_REGION_TABLE; idx <= HELIX_MEM_META_OTHER;
         idx++) {
        if (f[idx] > 0LL) {
            metaTotalU64 = helixSatAddU64(metaTotalU64, (uint64_t)f[idx]);
        }
    }
    int64_t metaTotal = helixClampU64ToI64(metaTotalU64);

    HelixFmtBuf b = {outBuf, outBufLen, 0U, 0U};
    helixFmtStr(&b, "[Helix Memory Footprint]\n");

    helixFmtStr(&b, "  Heap       : reserved=");
    helixFmtBytes(&b, f[HELIX_MEM_HEAP_RESERVED]);
    helixFmtStr(&b, " committed=");
    helixFmtBytes(&b, f[HELIX_MEM_HEAP_COMMITTED]);
    helixFmtStr(&b, " used=");
    helixFmtBytes(&b, f[HELIX_MEM_HEAP_USED]);
    helixFmtChar(&b, '\n');

    helixFmtStr(&b, "  Heap Free  : dirty=");
    helixFmtBytes(&b, f[HELIX_MEM_HEAP_FREE_DIRTY]);
    helixFmtStr(&b, " muzzy=");
    helixFmtBytes(&b, f[HELIX_MEM_HEAP_FREE_MUZZY]);
    helixFmtStr(&b, " clean=");
    helixFmtBytes(&b, f[HELIX_MEM_HEAP_FREE_CLEAN]);
    helixFmtChar(&b, '\n');

    helixFmtStr(&b, "  Metadata   : total=");
    helixFmtBytes(&b, metaTotal);
    helixFmtStr(&b, " regions=");
    helixFmtBytes(&b, f[HELIX_MEM_META_REGION_TABLE]);
    helixFmtStr(&b, " cards=");
    helixFmtBytes(&b, f[HELIX_MEM_META_CARD_TABLES]);
    helixFmtStr(&b, " bitmaps=");
    helixFmtBytes(&b, f[HELIX_MEM_META_BITMAPS]);
    helixFmtStr(&b, " rsets=");
    helixFmtBytes(&b, f[HELIX_MEM_META_RSETS]);
    helixFmtStr(&b, " other=");
    helixFmtBytes(&b, f[HELIX_MEM_META_OTHER]);
    helixFmtChar(&b, '\n');

    helixFmtStr(&b, "  GC Buffers : runtime=");
    helixFmtBytes(&b, f[HELIX_MEM_RUNTIME_BUFFERS_CURRENT]);
    helixFmtStr(&b, " (peak=");
    helixFmtBytes(&b, f[HELIX_MEM_RUNTIME_BUFFERS_PEAK]);
    helixFmtStr(&b, ") diagnostics=");
    helixFmtBytes(&b, f[HELIX_MEM_DIAGNOSTICS_CURRENT]);
    helixFmtStr(&b, " (peak=");
    helixFmtBytes(&b, f[HELIX_MEM_DIAGNOSTICS_PEAK]);
    helixFmtStr(&b, ")\n");

    helixFmtStr(&b, "  Zones/Libc : zones=");
    if (f[HELIX_MEM_ZONE_COUNT] < 0LL) {
        helixFmtStr(&b, "n/a");
    } else {
        helixFmtU64(&b, (uint64_t)f[HELIX_MEM_ZONE_COUNT]);
    }
    helixFmtStr(&b, " claimed=");
    helixFmtBytes(&b, f[HELIX_MEM_ZONE_CLAIMED]);
    helixFmtStr(&b, " reserved=");
    helixFmtBytes(&b, f[HELIX_MEM_ZONE_RESERVED]);
    helixFmtStr(&b, " libcUsed=");
    helixFmtBytes(&b, f[HELIX_MEM_LIBC_MALLOC_USED]);
    helixFmtStr(&b, " libcCommitted=");
    helixFmtBytes(&b, f[HELIX_MEM_LIBC_MALLOC_COMMITTED]);
    helixFmtChar(&b, '\n');

    helixFmtStr(&b, "  Process OS : rss=");
    helixFmtBytes(&b, f[HELIX_MEM_PROCESS_RSS_CURRENT]);
    helixFmtStr(&b, " peakRss=");
    helixFmtBytes(&b, f[HELIX_MEM_PROCESS_RSS_PEAK]);
    helixFmtStr(&b, " threadStacks=");
    helixFmtBytes(&b, f[HELIX_MEM_THREAD_STACKS]);
    helixFmtStr(&b, " otherNative=");
    helixFmtBytes(&b, f[HELIX_MEM_OTHER_NATIVE]);
    helixFmtChar(&b, '\n');

    if (b.dst != NULL && b.cap > 0U) {
        b.dst[b.pos] = '\0';
        return b.pos;
    }
    return b.total;
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static bool helixFootprintEnvEnabled(const char *name) {
    const char *env = getenv(name);
    return env != NULL && (strcmp(env, "1") == 0 || strcmp(env, "true") == 0 ||
                           strcmp(env, "TRUE") == 0 || strcmp(env, "yes") == 0);
}

static void helixFootprintWriteStderr(const char *buf, size_t len) {
    if (buf == NULL || len == 0U) {
        return;
    }
#if defined(_WIN32)
    HANDLE h = GetStdHandle(STD_ERROR_HANDLE);
    if (h != INVALID_HANDLE_VALUE && h != NULL) {
        DWORD written = 0U;
        (void)WriteFile(h, buf, (DWORD)len, &written, NULL);
    }
#else
    size_t off = 0U;
    while (off < len) {
        ssize_t rc = write(STDERR_FILENO, buf + off, len - off);
        if (rc < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        if (rc == 0) {
            break;
        }
        off += (size_t)rc;
    }
#endif
}
#endif

HELIX_INTERNAL bool HelixFootprint_HasPendingExitPrint(void) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (atomic_load_explicit(&g_helixFootprintForkDisabled,
                             memory_order_acquire) ||
        atomic_load_explicit(&g_helixFootprintExitPrinted,
                             memory_order_acquire)) {
        return false;
    }
    return helixFootprintEnvEnabled("GC_HELIX_MEMORY_SUMMARY_ON_EXIT");
#else
    return false;
#endif
}

HELIX_INTERNAL void HelixFootprint_MaybePrintOnExit(void) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (atomic_load_explicit(&g_helixFootprintForkDisabled,
                             memory_order_acquire)) {
        return;
    }
    if (!helixFootprintEnvEnabled("GC_HELIX_MEMORY_SUMMARY_ON_EXIT")) {
        return;
    }
    bool expected = false;
    if (!atomic_compare_exchange_strong_explicit(
            &g_helixFootprintExitPrinted, &expected, true, memory_order_acq_rel,
            memory_order_relaxed)) {
        return;
    }
    char buf[1536];
    size_t len = HelixFootprint_FormatSummary(buf, sizeof(buf), true);
    if (len == 0U) {
        atomic_store_explicit(&g_helixFootprintExitPrinted, false,
                              memory_order_release);
        return;
    }
    helixFootprintWriteStderr(buf, len);
#endif
}

HELIX_INTERNAL void HelixFootprint_MaybePrintOnOom(void) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (!helixFootprintEnvEnabled("GC_HELIX_MEMORY_SUMMARY_ON_OOM")) {
        return;
    }
    bool expected = false;
    if (!atomic_compare_exchange_strong_explicit(
            &g_helixFootprintOomPrinted, &expected, true, memory_order_acq_rel,
            memory_order_relaxed)) {
        return;
    }
    // Use core lock-free snapshot (no libc malloc-zone locks or dlsym during
    // OOM) + pure stack buffer + raw stderr write.
    char buf[1536];
    size_t len = HelixFootprint_FormatSummary(buf, sizeof(buf), false);
    if (len == 0U) {
        atomic_store_explicit(&g_helixFootprintOomPrinted, false,
                              memory_order_release);
        return;
    }
    helixFootprintWriteStderr(buf, len);
#endif
}

#endif // defined(SCALANATIVE_GC_HELIX)
