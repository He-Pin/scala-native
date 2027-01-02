#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixDeferredRoots.h"
#include "HelixHeapInternal.h"
#include "HelixAllocProfile.h"
#include "HelixTrace.h"
#include "HelixVerify.h"
#include "HelixBarrier.h"
#include "HelixCollector.h"
#include "HelixObject.h"
#include "HelixSynchronizer.h"
#include "staticRoots.h"
#include "staticSections.h"
#include "shared/GCConfig.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/MemoryMap.h"
#include "shared/MemoryPools.h"
#include "shared/Parsing.h"
#include "shared/Settings.h"
#include "shared/Time.h"
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#ifdef _WIN32
#include <malloc.h>
#else
#include <signal.h>
#include <sys/mman.h>
#include <unistd.h>
#endif
#ifdef __APPLE__
#include <TargetConditionals.h>
#endif
#ifdef __linux__
#include <fcntl.h>
#include <sched.h>
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#include <sys/syscall.h>
#endif
#elif defined(__FreeBSD__)
#include <sys/param.h>
#if defined(__FreeBSD_version) && (__FreeBSD_version >= 1301000)
#include <sched.h>
#define HELIX_FREEBSD_HAS_SCHED_GETCPU 1
#endif
#endif
#else
#ifdef _WIN32
#include <malloc.h>
#endif
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

HelixHeap helixHeap;

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static _Atomic(bool) helixDiagAtExitRegistered = false;
static _Atomic(bool) helixGlobalHeapExitReady = false;
#if !defined(_WIN32)
static _Atomic(pid_t) helixDiagOwnerPid = 0;
#endif
#endif

static size_t getMemoryLimit(void) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // Default bare-metal / Playdate-class physical SRAM ceiling (12 MiB) when
    // no explicit arena budget or GC_MAXIMUM_HEAP_SIZE is supplied.
    return (size_t)12U << 20;
#else
    size_t mem = getMemorySize();
#if UINTPTR_MAX == UINT32_MAX
#ifdef _WIN32
    // 32-bit Windows defaults to a 2 GiB user VA space without
    // /LARGEADDRESSAWARE; cap default auto-limit to 1 GiB so heap + metadata +
    // runtime DLLs fit comfortably.
    const size_t vaCap = (size_t)1024U << 20;
#else
    const size_t vaCap = (size_t)1536U << 20;
#endif
    if (mem == 0U || mem > vaCap) {
        return vaCap;
    }
    return mem;
#else
    if (mem == 0U) {
        return (size_t)2ULL * 1024 * 1024 * 1024;
    }
    return mem;
#endif
#endif
}

uint32_t HelixHeap_ChooseRegionShift(size_t minHeapBytes, size_t maxHeapBytes,
                                     size_t configuredRegionSize) {
    return HelixPolicy_ChooseRegionShift(minHeapBytes, maxHeapBytes,
                                         configuredRegionSize);
}

HelixPowerMode HelixHeap_ResolvePowerMode(const char *envVal,
                                          int compileDefault) {
    return HelixPlatform_ResolvePowerModeFor(HelixPlatform_CurrentStrategy(),
                                             envVal, compileDefault);
}

bool HelixHeap_ShouldEnableThp(size_t maxHeapSize, size_t regionSize,
                               long thpEnvValue) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    return maxHeapSize >= ((size_t)64U << 20) &&
           regionSize >= HELIX_THP_PAGE_SIZE && thpEnvValue != 0L;
#else
    (void)maxHeapSize;
    (void)regionSize;
    (void)thpEnvValue;
    return false;
#endif
}

bool HelixHeap_ShouldEnableSubRegionThpCoalesce(size_t maxHeapSize,
                                                size_t regionSize,
                                                long thpEnvValue) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    return maxHeapSize >= ((size_t)256U << 20) && regionSize > 0U &&
           regionSize < HELIX_THP_PAGE_SIZE &&
           (HELIX_THP_PAGE_SIZE % regionSize) == 0U && thpEnvValue != 0L;
#else
    (void)maxHeapSize;
    (void)regionSize;
    (void)thpEnvValue;
    return false;
#endif
}

bool HelixHeap_LinuxThpDefragIsSync(const char *buf, size_t len) {
    if (buf == NULL || len == 0U) {
        return false;
    }
    size_t i = 0U;
    while (i < len && buf[i] != '[') {
        i++;
    }
    if (i >= len) {
        return false;
    }
    size_t start = i + 1U;
    size_t end = start;
    while (end < len && buf[end] != ']') {
        end++;
    }
    if (end >= len || end <= start) {
        return false;
    }
    size_t tokLen = end - start;
    const char *tok = buf + start;
    return (tokLen == 7U && memcmp(tok, "madvise", 7U) == 0) ||
           (tokLen == 6U && memcmp(tok, "always", 6U) == 0) ||
           (tokLen == 13U && memcmp(tok, "defer+madvise", 13U) == 0);
}

#if defined(__linux__) && defined(MADV_HUGEPAGE) &&                            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static bool helixProbeLinuxThpDefragIsSync(void) {
    int fd;
    do {
        fd = open("/sys/kernel/mm/transparent_hugepage/defrag",
                  O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return false;
    }
    char buf[128];
    ssize_t n;
    do {
        n = read(fd, buf, sizeof(buf));
    } while (n < 0 && errno == EINTR);
    close(fd);
    if (n <= 0) {
        return false;
    }
    return HelixHeap_LinuxThpDefragIsSync(buf, (size_t)n);
}
#endif

#if (defined(__linux__) || defined(HELIX_FREEBSD_HAS_SCHED_GETCPU)) &&         \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
// 0 = unprobed, 1 = sched_getcpu() available (vDSO fast path on modern Linux
// and FreeBSD 13.1+), -1 = unavailable.
static _Atomic(int) helixSchedGetcpuState = 0;
#endif

int HelixHeap_CurrentCpuId(void) {
#if (defined(__linux__) || defined(HELIX_FREEBSD_HAS_SCHED_GETCPU)) &&         \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    int st = atomic_load_explicit(&helixSchedGetcpuState, memory_order_relaxed);
    if (UNLIKELY(st < 0)) {
        return -1;
    }
    int savedErrno = errno;
    int cpu = sched_getcpu();
    if (UNLIKELY(cpu < 0)) {
        errno = savedErrno;
        atomic_store_explicit(&helixSchedGetcpuState, -1, memory_order_relaxed);
        return -1;
    }
    if (UNLIKELY(st == 0)) {
        atomic_store_explicit(&helixSchedGetcpuState, 1, memory_order_relaxed);
    }
    return cpu;
#elif defined(_WIN32) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&        \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#if defined(_WIN32_WINNT) && (_WIN32_WINNT >= 0x0601)
    PROCESSOR_NUMBER pn;
    GetCurrentProcessorNumberEx(&pn);
    return (int)(((uint32_t)pn.Group << 6U) | (uint32_t)pn.Number);
#else
    return (int)GetCurrentProcessorNumber();
#endif
#else
    return -1;
#endif
}

// =============================================================================
// Clean-Room Zero-LGPL Multi-Socket NUMA Discovery & Raw Linux UAPI SYS_mbind
// =============================================================================
// Uses Linux kernel UAPI syscall ABI (`GPL-2.0 WITH Linux-syscall-note`)
// directly via raw Linux UAPI syscalls without external userspace libraries,
// respecting container/cgroup `Mems_allowed_list` and degrading cleanly on
// seccomp `EPERM` or non-Linux OS.
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&       \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#ifndef HELIX_LINUX_MPOL_DEFAULT
#define HELIX_LINUX_MPOL_DEFAULT 0
#define HELIX_LINUX_MPOL_PREFERRED 1
#define HELIX_LINUX_MPOL_INTERLEAVE 3
#endif

#if !defined(SYS_mbind)
#if defined(__NR_mbind)
#define SYS_mbind __NR_mbind
#elif defined(__x86_64__)
#define SYS_mbind 237
#elif defined(__aarch64__) || defined(__riscv)
#define SYS_mbind 235
#elif defined(__i386__)
#define SYS_mbind 274
#endif
#endif

static bool helixReadSmallTextFile(const char *path, char *buf, size_t cap) {
    if (buf == NULL || cap < 2U) {
        return false;
    }
    buf[0] = '\0';
    FILE *fp = fopen(path, "r");
    if (fp == NULL) {
        return false;
    }
    size_t n = fread(buf, 1U, cap - 1U, fp);
    fclose(fp);
    buf[n] = '\0';
    return n > 0U;
}

static uint32_t helixDiscoverLinuxAllowedNodes(uint16_t *outNodes,
                                               uint32_t maxNodes) {
    char buf[4096];
    FILE *fp = fopen("/proc/self/status", "r");
    if (fp != NULL) {
        while (fgets(buf, (int)sizeof(buf), fp) != NULL) {
            if (strncmp(buf, "Mems_allowed_list:", 18U) == 0) {
                fclose(fp);
                return HelixPolicy_ParseLinuxRangeList(buf + 18U, 64U, outNodes,
                                                       maxNodes);
            }
        }
        fclose(fp);
    }
    if (helixReadSmallTextFile("/sys/devices/system/node/online", buf,
                               sizeof(buf))) {
        return HelixPolicy_ParseLinuxRangeList(buf, 64U, outNodes, maxNodes);
    }
    return 0U;
}

static bool helixRawLinuxMbind(HelixHeap *heap, void *addr, size_t len,
                               int mode, unsigned long nodemask) {
#if defined(SYS_mbind)
    if (!atomic_load_explicit(&heap->numaMbindSupported,
                              memory_order_relaxed) ||
        addr == NULL || len == 0U) {
        return false;
    }
    size_t pageSize = (size_t)getPageSize();
    if (pageSize < 4096U) {
        pageSize = 4096U;
    }
    uintptr_t start = Helix_AlignUp((uintptr_t)addr, pageSize);
    uintptr_t rawEnd = (uintptr_t)addr + len;
    if (rawEnd <= start) {
        return false;
    }
    uintptr_t end = rawEnd & ~(uintptr_t)(pageSize - 1U);
    if (end <= start) {
        return false;
    }
    // Linux kernel `mm/mempolicy.c:get_nodes()` decrements `--maxnode` BEFORE
    // checking `maxnode == 0` and computing `BITS_TO_LONGS(maxnode)`. Passing
    // `sizeof(unsigned long) * 8` (`64` on LP64, `32` on ILP32) yields
    // `--maxnode = 63` (or `31`), copying exactly 1 `unsigned long` word from
    // `&nodemask` with zero `-EINVAL` and zero stack overread.
    const unsigned long *maskPtr =
        (mode == HELIX_LINUX_MPOL_DEFAULT) ? NULL : &nodemask;
    const unsigned long maxNodeArg =
        (mode == HELIX_LINUX_MPOL_DEFAULT)
            ? 0UL
            : (unsigned long)(sizeof(unsigned long) * 8U);
    int savedErrno = errno;
    long rc = syscall(SYS_mbind, (void *)start, (unsigned long)(end - start),
                      mode, maskPtr, maxNodeArg, 0U);
    int err = errno;
    errno = savedErrno;
    if (rc == 0L) {
        atomic_fetch_add_explicit(&heap->numaMbindCalls, 1ULL,
                                  memory_order_relaxed);
        return true;
    }
    if (err == EPERM || err == ENOSYS || err == ENOTSUP || err == ENOMEM ||
        err == EINVAL) {
        atomic_store_explicit(&heap->numaMbindSupported, false,
                              memory_order_relaxed);
    }
    return false;
#else
    (void)heap;
    (void)addr;
    (void)len;
    (void)mode;
    (void)nodemask;
    return false;
#endif
}
static unsigned long helixNumaAllNodesMask(const HelixHeap *heap) {
    unsigned long mask = 0UL;
    const uint32_t maxBit = (uint32_t)(sizeof(unsigned long) * 8U - 1U);
    for (uint32_t s = 0U; s < heap->numaNodeCount; s++) {
        uint16_t phys = heap->numaPhysNodeIds[s];
        if (phys < maxBit) {
            mask |= (1UL << phys);
        }
    }
    return mask;
}
#endif // __linux__ && MT && !NO_MMU

static bool helixNumaBindRangeInterleaved(HelixHeap *heap, void *addr,
                                          size_t len) {
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&       \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (heap == NULL || heap->numaNodeCount <= 1U ||
        !atomic_load_explicit(&heap->numaMbindSupported,
                              memory_order_relaxed)) {
        return false;
    }
    unsigned long mask = helixNumaAllNodesMask(heap);
    if (mask == 0UL) {
        return false;
    }
    return helixRawLinuxMbind(heap, addr, len, HELIX_LINUX_MPOL_INTERLEAVE,
                              mask);
#else
    (void)heap;
    (void)addr;
    (void)len;
    return false;
#endif
}

static void helixNumaBindRegionSpan(HelixHeap *heap, uint32_t startRegion,
                                    uint32_t regionCount) {
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED) &&       \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (heap == NULL || regionCount == 0U || heap->numaNodeCount <= 1U ||
        !atomic_load_explicit(&heap->numaMbindSupported,
                              memory_order_relaxed)) {
        return;
    }
    if (heap->numaPolicyMode == HELIX_NUMA_MODE_INTERLEAVE) {
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, startRegion);
        (void)helixNumaBindRangeInterleaved(
            heap, (void *)base, (size_t)regionCount * heap->regionSize);
        return;
    }
    if (heap->numaPolicyMode != HELIX_NUMA_MODE_PREFERRED) {
        return;
    }
    const uint32_t maxBit = (uint32_t)(sizeof(unsigned long) * 8U - 1U);
    uint32_t endRegion = startRegion + regionCount;
    uint32_t cur = startRegion;
    while (cur < endRegion) {
        uint32_t slot = HelixPolicy_NumaSlotForRegion(cur, heap->numaBlockShift,
                                                      heap->numaNodeCount);
        uint32_t runEnd = cur + 1U;
        while (runEnd < endRegion &&
               HelixPolicy_NumaSlotForRegion(runEnd, heap->numaBlockShift,
                                             heap->numaNodeCount) == slot) {
            runEnd++;
        }
        uint16_t phys = heap->numaPhysNodeIds[slot];
        if (phys < maxBit) {
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, cur);
            size_t bytes = (size_t)(runEnd - cur) * heap->regionSize;
            if (!helixRawLinuxMbind(heap, (void *)base, bytes,
                                    HELIX_LINUX_MPOL_PREFERRED,
                                    (1UL << phys))) {
                if (!atomic_load_explicit(&heap->numaMbindSupported,
                                          memory_order_relaxed)) {
                    break;
                }
            }
        }
        cur = runEnd;
    }
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

static void helixNumaRestoreRegionPreferred(HelixHeap *heap,
                                            uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    if (!HelixRegion_HasFlagRelaxed(r, HELIX_REGION_FLAG_NUMA_INTERLEAVED)) {
        return;
    }
    helixNumaBindRegionSpan(heap, regionId, 1U);
    HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_NUMA_INTERLEAVED);
}

void HelixHeap_ConfigureSyntheticNumaForTestEx(HelixHeap *heap,
                                               uint32_t nodeCount,
                                               uint32_t cpusPerSocketBlock,
                                               uint8_t configMode) {
    if (heap == NULL) {
        return;
    }
    if (configMode > (uint8_t)HELIX_NUMA_CONFIG_OFF) {
        configMode = (uint8_t)HELIX_NUMA_CONFIG_AUTO;
    }
    memset(heap->numaCpuToSlot, -1, sizeof(heap->numaCpuToSlot));
    memset(heap->numaCpuLocalRank, 0, sizeof(heap->numaCpuLocalRank));
    memset(heap->numaPhysNodeIds, 0, sizeof(heap->numaPhysNodeIds));
    if (nodeCount <= 1U || configMode == (uint8_t)HELIX_NUMA_CONFIG_OFF) {
        heap->numaNodeCount = 1U;
        heap->numaPolicyMode = HELIX_NUMA_MODE_OFF;
        heap->numaConfigMode = configMode;
        heap->numaHumongousInterleave = 0U;
        atomic_store_explicit(&heap->numaMbindSupported, false,
                              memory_order_relaxed);
        heap->numaBlockShift = HelixPolicy_ChooseNumaBlockShiftForHeap(
            heap->regionSize, heap->maxRegions);
        HelixPolicy_BuildNumaWordMasks(1U, heap->numaBlockShift,
                                       heap->numaWordMasks);
        return;
    }
    if (nodeCount > HELIX_NUMA_MAX_NODES) {
        nodeCount = HELIX_NUMA_MAX_NODES;
    }
    if (cpusPerSocketBlock == 0U) {
        cpusPerSocketBlock = 8U;
    }
    heap->numaNodeCount = nodeCount;
    heap->numaPolicyMode = HELIX_NUMA_MODE_SIMULATED;
    heap->numaConfigMode = configMode;
    heap->numaHumongousInterleave =
        (configMode == (uint8_t)HELIX_NUMA_CONFIG_AUTO) ? 1U : 0U;
    atomic_store_explicit(&heap->numaMbindSupported, false,
                          memory_order_relaxed);
    heap->numaBlockShift = HelixPolicy_ChooseNumaBlockShiftForHeap(
        heap->regionSize, heap->maxRegions);
    for (uint32_t s = 0U; s < nodeCount; s++) {
        heap->numaPhysNodeIds[s] = (uint16_t)s;
    }
    uint8_t rankPerSlot[HELIX_NUMA_MAX_NODES];
    memset(rankPerSlot, 0, sizeof(rankPerSlot));
    for (uint32_t c = 0U; c < HELIX_NUMA_MAX_CPUS; c++) {
        uint32_t slot = (c / cpusPerSocketBlock) % nodeCount;
        heap->numaCpuToSlot[c] = (int8_t)slot;
        heap->numaCpuLocalRank[c] = rankPerSlot[slot];
        if (rankPerSlot[slot] < 255U) {
            rankPerSlot[slot]++;
        }
    }
    HelixPolicy_BuildNumaWordMasks(nodeCount, heap->numaBlockShift,
                                   heap->numaWordMasks);
}

void HelixHeap_ConfigureSyntheticNumaForTest(HelixHeap *heap,
                                             uint32_t nodeCount,
                                             uint32_t cpusPerSocketBlock) {
    HelixHeap_ConfigureSyntheticNumaForTestEx(
        heap, nodeCount, cpusPerSocketBlock, (uint8_t)HELIX_NUMA_CONFIG_AUTO);
}

static void helixInitNumaTopology(HelixHeap *heap,
                                  const HelixBackingStore *store,
                                  size_t regionSize) {
#ifdef SCALANATIVE_GC_CONFIG_NUMA_MODE
    int compileNumaMode = SCALANATIVE_GC_CONFIG_NUMA_MODE;
#else
    int compileNumaMode = (int)HELIX_NUMA_CONFIG_AUTO;
#endif
    heap->numaNodeCount = 1U;
    heap->numaBlockShift =
        HelixPolicy_ChooseNumaBlockShiftForHeap(regionSize, heap->maxRegions);
    heap->numaPolicyMode = HELIX_NUMA_MODE_OFF;
    heap->numaConfigMode = (compileNumaMode >= (int)HELIX_NUMA_CONFIG_AUTO &&
                            compileNumaMode <= (int)HELIX_NUMA_CONFIG_OFF)
                               ? (uint8_t)compileNumaMode
                               : (uint8_t)HELIX_NUMA_CONFIG_AUTO;
    heap->numaHumongousInterleave = 0U;
    atomic_init(&heap->numaMbindSupported, false);
    memset(heap->numaPhysNodeIds, 0, sizeof(heap->numaPhysNodeIds));
    memset(heap->numaCpuToSlot, -1, sizeof(heap->numaCpuToSlot));
    memset(heap->numaCpuLocalRank, 0, sizeof(heap->numaCpuLocalRank));
    HelixPolicy_BuildNumaWordMasks(1U, heap->numaBlockShift,
                                   heap->numaWordMasks);

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (store == NULL || !store->supportsVirtualOvercommit) {
        return;
    }
    const char *numaEnv = getenv("GC_HELIX_NUMA");
    HelixNumaResolvedConfig cfg =
        HelixPolicy_ResolveNumaConfig(numaEnv, compileNumaMode);
    heap->numaConfigMode = cfg.mode;
    if (cfg.envValid == 0U && numaEnv != NULL) {
        GC_LOG_WARN("Helix GC: ignoring unrecognized GC_HELIX_NUMA='%s', "
                    "using default mode (%u)",
                    numaEnv, (unsigned)cfg.mode);
    }
    if (cfg.mode == (uint8_t)HELIX_NUMA_CONFIG_OFF) {
        return;
    }
    if (cfg.simNodes >= 2U) {
        uint32_t clampedN = cfg.simNodes;
        int curProcs = HelixHeap_LiveResolvedNprocs(heap);
        uint32_t nprocs = (curProcs > 1) ? (uint32_t)curProcs : (clampedN * 4U);
        uint32_t blockCpus = nprocs / clampedN;
        if (blockCpus < 1U) {
            blockCpus = 1U;
        }
        HelixHeap_ConfigureSyntheticNumaForTestEx(heap, clampedN, blockCpus,
                                                  cfg.mode);
        return;
    }
#if defined(__linux__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    uint16_t rawNodes[HELIX_NUMA_MAX_NODES];
    uint32_t rawCount =
        helixDiscoverLinuxAllowedNodes(rawNodes, HELIX_NUMA_MAX_NODES);
    cpu_set_t affSet;
    CPU_ZERO(&affSet);
    bool hasAff = (sched_getaffinity(0, sizeof(affSet), &affSet) == 0);
    uint32_t maxSlots = HELIX_NUMA_MAX_NODES;
    if (cfg.maxNodesCap >= 2U && (uint32_t)cfg.maxNodesCap < maxSlots) {
        maxSlots = (uint32_t)cfg.maxNodesCap;
    }
    if (rawCount <= 1U) {
        // Single physical NUMA node: check for multi-CCD / multi-cluster L3
        // cache domains (e.g. single-socket AMD EPYC or ARM64 cloud instances).
        // PITFALL: Keep `numaMbindSupported = false` and
        // `numaHumongousInterleave = 0` — LLC domains share one physical NUMA
        // node, so calling `SYS_mbind` would only fragment kernel VMAs.
        if (cfg.mode != (uint8_t)HELIX_NUMA_CONFIG_AUTO &&
            cfg.mode != (uint8_t)HELIX_NUMA_CONFIG_PREFERRED) {
            return;
        }
        uint32_t cpuCap = HELIX_NUMA_MAX_CPUS;
        if (hasAff && (uint32_t)CPU_SETSIZE < cpuCap) {
            cpuCap = (uint32_t)CPU_SETSIZE;
        }
        uint16_t cpuLlcRep[HELIX_NUMA_MAX_CPUS];
        uint8_t cpuAllowed[HELIX_NUMA_MAX_CPUS];
        for (uint32_t c = 0U; c < HELIX_NUMA_MAX_CPUS; c++) {
            cpuLlcRep[c] = UINT16_MAX;
            cpuAllowed[c] =
                (c < cpuCap && (!hasAff || CPU_ISSET((int)c, &affSet))) ? 1U
                                                                        : 0U;
        }
        uint16_t peerCpus[HELIX_NUMA_MAX_CPUS];
        for (uint32_t c = 0U; c < cpuCap; c++) {
            if (cpuAllowed[c] == 0U || cpuLlcRep[c] != UINT16_MAX) {
                continue;
            }
            char lvlPath[128];
            char lvlBuf[32];
            snprintf(lvlPath, sizeof(lvlPath),
                     "/sys/devices/system/cpu/cpu%u/cache/index3/level",
                     (unsigned)c);
            if (!helixReadSmallTextFile(lvlPath, lvlBuf, sizeof(lvlBuf)) ||
                lvlBuf[0] != '3') {
                continue;
            }
            char listPath[128];
            char listBuf[2048];
            snprintf(
                listPath, sizeof(listPath),
                "/sys/devices/system/cpu/cpu%u/cache/index3/shared_cpu_list",
                (unsigned)c);
            if (!helixReadSmallTextFile(listPath, listBuf, sizeof(listBuf))) {
                continue;
            }
            uint32_t nPeers = HelixPolicy_ParseLinuxRangeList(
                listBuf, HELIX_NUMA_MAX_CPUS, peerCpus, HELIX_NUMA_MAX_CPUS);
            if (nPeers == 0U) {
                continue;
            }
            // `HelixPolicy_ParseLinuxRangeList` outputs sorted ascending IDs,
            // so `peerCpus[0]` is the canonical representative of this LLC.
            uint16_t rep = peerCpus[0];
            for (uint32_t p = 0U; p < nPeers; p++) {
                uint16_t peer = peerCpus[p];
                if (peer < HELIX_NUMA_MAX_CPUS &&
                    cpuLlcRep[peer] == UINT16_MAX) {
                    cpuLlcRep[peer] = rep;
                }
            }
        }
        uint32_t llcDomains = HelixPolicy_AssignLlcDomains(
            cpuLlcRep, cpuAllowed, cpuCap, maxSlots, heap->numaCpuToSlot,
            heap->numaCpuLocalRank);
        if (llcDomains >= 2U) {
            heap->numaNodeCount = llcDomains;
            heap->numaPolicyMode = HELIX_NUMA_MODE_PREFERRED;
            heap->numaHumongousInterleave = 0U;
            atomic_store_explicit(&heap->numaMbindSupported, false,
                                  memory_order_relaxed);
            HelixPolicy_BuildNumaWordMasks(llcDomains, heap->numaBlockShift,
                                           heap->numaWordMasks);
            GC_LOG_INFO("Helix GC: detected %u L3/LLC cache domains on single "
                        "NUMA node (domain-local allocation, mbind=off)",
                        (unsigned)llcDomains);
        }
        return;
    }
    uint16_t nodeCpusByRaw[HELIX_NUMA_MAX_NODES][HELIX_NUMA_MAX_CPUS];
    uint32_t nCpusByRaw[HELIX_NUMA_MAX_NODES];
    uint32_t usableByRaw[HELIX_NUMA_MAX_NODES];
    bool hasSysfsByRaw[HELIX_NUMA_MAX_NODES];
    memset(nCpusByRaw, 0, sizeof(nCpusByRaw));
    memset(usableByRaw, 0, sizeof(usableByRaw));
    memset(hasSysfsByRaw, 0, sizeof(hasSysfsByRaw));

    bool anySysfsCpulist = false;
    uint32_t scanCount =
        rawCount > HELIX_NUMA_MAX_NODES ? HELIX_NUMA_MAX_NODES : rawCount;
    for (uint32_t i = 0U; i < scanCount; i++) {
        uint16_t phys = rawNodes[i];
        char path[128];
        char cpuBuf[2048];
        snprintf(path, sizeof(path), "/sys/devices/system/node/node%u/cpulist",
                 (unsigned)phys);
        if (!helixReadSmallTextFile(path, cpuBuf, sizeof(cpuBuf))) {
            continue;
        }
        anySysfsCpulist = true;
        hasSysfsByRaw[i] = true;
        uint32_t nCpus = HelixPolicy_ParseLinuxRangeList(
            cpuBuf, HELIX_NUMA_MAX_CPUS, nodeCpusByRaw[i], HELIX_NUMA_MAX_CPUS);
        nCpusByRaw[i] = nCpus;
        uint32_t usableOnNode = 0U;
        for (uint32_t k = 0U; k < nCpus; k++) {
            uint16_t c = nodeCpusByRaw[i][k];
            if (!hasAff || (c < CPU_SETSIZE && CPU_ISSET((int)c, &affSet))) {
                usableOnNode++;
            }
        }
        usableByRaw[i] = usableOnNode;
    }

    uint16_t activeNodes[HELIX_NUMA_MAX_NODES];
    uint32_t activeCount = 0U;
    for (uint32_t i = 0U; i < scanCount && activeCount < maxSlots; i++) {
        if (anySysfsCpulist && !hasSysfsByRaw[i] &&
            cfg.mode != (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE) {
            continue;
        }
        if (!HelixPolicy_ShouldIncludeNumaNode(cfg.mode, anySysfsCpulist,
                                               nCpusByRaw[i], usableByRaw[i],
                                               hasAff)) {
            continue;
        }
        uint32_t slot = activeCount++;
        activeNodes[slot] = rawNodes[i];
        uint8_t rank = 0U;
        for (uint32_t k = 0U; k < nCpusByRaw[i]; k++) {
            uint16_t c = nodeCpusByRaw[i][k];
            if (c < HELIX_NUMA_MAX_CPUS) {
                heap->numaCpuToSlot[c] = (int8_t)slot;
                heap->numaCpuLocalRank[c] = rank;
                if (rank < 255U) {
                    rank++;
                }
            }
        }
    }
    if (activeCount <= 1U) {
        memset(heap->numaCpuToSlot, -1, sizeof(heap->numaCpuToSlot));
        memset(heap->numaCpuLocalRank, 0, sizeof(heap->numaCpuLocalRank));
        return;
    }
    const uint32_t maxMbindBit = (uint32_t)(sizeof(unsigned long) * 8U - 1U);
    bool allMbindEncodable = true;
    for (uint32_t s = 0U; s < activeCount; s++) {
        heap->numaPhysNodeIds[s] = activeNodes[s];
        if (activeNodes[s] >= maxMbindBit) {
            allMbindEncodable = false;
        }
    }
    heap->numaNodeCount = activeCount;
    heap->numaPolicyMode = (cfg.mode == (uint8_t)HELIX_NUMA_CONFIG_INTERLEAVE)
                               ? HELIX_NUMA_MODE_INTERLEAVE
                               : HELIX_NUMA_MODE_PREFERRED;
    heap->numaHumongousInterleave =
        (cfg.mode == (uint8_t)HELIX_NUMA_CONFIG_AUTO) ? 1U : 0U;
    atomic_store_explicit(&heap->numaMbindSupported, allMbindEncodable,
                          memory_order_relaxed);
    HelixPolicy_BuildNumaWordMasks(activeCount, heap->numaBlockShift,
                                   heap->numaWordMasks);
#endif
#else
    (void)store;
#endif
}

static void helixRaiseActivePoolsToNumaFloor(HelixHeap *heap,
                                             uint32_t committed) {
    if (heap->numaNodeCount <= 1U) {
        return;
    }
    HelixActiveRegionPool *pools[5] = {
        &heap->activeYoungPool, &heap->activeYoungLeafPool,
        &heap->activeOldCopyPool, &heap->activeOldLeafCopyPool,
        &heap->activeSurvivorCopyPool};
    for (int i = 0; i < 5; i++) {
        uint32_t floorStripes =
            HelixActivePool_MinStripesFor(heap, pools[i], committed);
        if (floorStripes <= 1U) {
            continue;
        }
        uint32_t cur =
            atomic_load_explicit(&pools[i]->stripeCount, memory_order_acquire);
        while (cur < floorStripes) {
            if (atomic_compare_exchange_weak_explicit(
                    &pools[i]->stripeCount, &cur, floorStripes,
                    memory_order_acq_rel, memory_order_acquire)) {
                break;
            }
        }
    }
}

uint8_t HelixNuma_CurrentDomain(int slotIdx) {
    if (UNLIKELY(helixHeap.initialized &&
                 helixHeap.numaPolicyMode == HELIX_NUMA_MODE_SIMULATED &&
                 helixHeap.numaNodeCount > 1U)) {
        int cpu = HelixHeap_CurrentCpuId();
        uint32_t uSlot = 0U;
        uint32_t rank = 0U;
        if (cpu >= 0 && (uint32_t)cpu < HELIX_NUMA_MAX_CPUS &&
            helixHeap.numaCpuToSlot[cpu] >= 0) {
            uSlot = (uint32_t)helixHeap.numaCpuToSlot[cpu];
            rank = (uint32_t)helixHeap.numaCpuLocalRank[cpu];
        } else {
            uint32_t s = (slotIdx >= 0) ? (uint32_t)slotIdx : 0U;
            uSlot = s % helixHeap.numaNodeCount;
            rank = s / helixHeap.numaNodeCount;
        }
        return HelixPolicy_EncodeNumaDomain(uSlot, rank >> 2,
                                            helixHeap.numaNodeCount);
    }
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&             \
    defined(__GLIBC__) &&                                                      \
    (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 29))
    unsigned cpu = 0U;
    unsigned node = 0U;
    if (getcpu(&cpu, &node) == 0) {
        if (helixHeap.initialized && helixHeap.numaNodeCount > 1U) {
            uint32_t nodeCount = helixHeap.numaNodeCount;
            uint32_t logicalSlot = UINT32_MAX;
            uint32_t subGroup = cpu >> 3;
            if (cpu < HELIX_NUMA_MAX_CPUS &&
                helixHeap.numaCpuToSlot[cpu] >= 0) {
                logicalSlot = (uint32_t)helixHeap.numaCpuToSlot[cpu];
                subGroup = (uint32_t)helixHeap.numaCpuLocalRank[cpu] >> 2;
            } else {
                for (uint32_t s = 0U; s < nodeCount; s++) {
                    if (helixHeap.numaPhysNodeIds[s] == node) {
                        logicalSlot = s;
                        break;
                    }
                }
            }
            if (logicalSlot < nodeCount) {
                return HelixPolicy_EncodeNumaDomain(logicalSlot, subGroup,
                                                    nodeCount);
            }
        }
        uint32_t fallbackNodes = (node >= 4U) ? (node + 1U) : 4U;
        return HelixPolicy_EncodeNumaDomain(node, cpu >> 3, fallbackNodes);
    }
#elif defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    int cpu = sched_getcpu();
    if (cpu >= 0) {
        if (helixHeap.initialized && helixHeap.numaNodeCount > 1U &&
            (uint32_t)cpu < HELIX_NUMA_MAX_CPUS &&
            helixHeap.numaCpuToSlot[cpu] >= 0) {
            return HelixPolicy_EncodeNumaDomain(
                (uint32_t)helixHeap.numaCpuToSlot[cpu],
                (uint32_t)helixHeap.numaCpuLocalRank[cpu] >> 2,
                helixHeap.numaNodeCount);
        }
        return (uint8_t)(((unsigned)cpu >> 3) & HELIX_NUMA_DOMAIN_MASK);
    }
#endif
    uint32_t s = (slotIdx >= 0) ? (uint32_t)slotIdx : 0U;
    return (uint8_t)((s >> 2) & HELIX_NUMA_DOMAIN_MASK);
}

HelixChunkDequePool *HelixChunkDequePool_Create(void) {
    HelixChunkDequePool *pool =
        (HelixChunkDequePool *)HelixFootprint_AlignedCalloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS,
            HelixFootprint_RuntimeCacheLineSize(), sizeof(HelixChunkDequePool));
    if (pool == NULL) {
        fprintf(stderr,
                "Helix GC: failed to allocate Chase-Lev deque pool "
                "(%zu bytes)\n",
                sizeof(HelixChunkDequePool));
        _Exit(1);
    }
    atomic_init(&pool->activeMask, 0ULL);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_init(&pool->domainMasks[d], 0ULL);
    }
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_init(&pool->slots[i].top, 0);
        atomic_init(&pool->slots[i].bottom, 0);
        pool->slots[i].p2cRng = 0ULL;
        for (uint32_t j = 0U; j < HELIX_CL_CAP; j++) {
            atomic_init(&pool->slots[i].buf[j], NULL);
        }
    }
    return pool;
}

void HelixChunkDequePool_Destroy(HelixChunkDequePool *pool) {
    if (pool == NULL) {
        return;
    }
    HelixFootprint_AlignedFree(HELIX_FOOTPRINT_RUNTIME_BUFFERS, pool,
                               sizeof(HelixChunkDequePool));
}

static void helixSpanRingPoolInit(HelixSpanRingPool *pool) {
    atomic_init(&pool->spanWorkMask, 0ULL);
    for (uint32_t d = 0U; d < HELIX_NUMA_MAX_DOMAINS; d++) {
        atomic_init(&pool->domainMasks[d], 0ULL);
    }
    mutex_init(&pool->overflowLock);
    pool->overflowHead = NULL;
    pool->overflowTail = NULL;
    pool->overflowFreeList = NULL;
    atomic_init(&pool->overflowCount, 0U);
    pool->overflowFreeChunks = 0U;
    for (int i = 0; i < HELIX_FJ_MAX_SLOTS; i++) {
        atomic_init(&pool->slots[i].head, 0ULL);
        atomic_init(&pool->slots[i].tail, 0ULL);
        pool->slots[i].p2cRng = 0ULL;
        for (uint32_t j = 0U; j < HELIX_SPAN_SPMC_CAP; j++) {
            atomic_init(&pool->slots[i].buf[j], 0U);
        }
    }
}

static void helixSpanRingPoolReleaseOverflowChunks(HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return;
    }
    HelixSpanOverflowChunk *c = pool->overflowHead;
    while (c != NULL) {
        HelixSpanOverflowChunk *next = c->next;
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                            sizeof(HelixSpanOverflowChunk));
        c = next;
    }
    c = pool->overflowFreeList;
    while (c != NULL) {
        HelixSpanOverflowChunk *next = c->next;
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                            sizeof(HelixSpanOverflowChunk));
        c = next;
    }
    pool->overflowHead = NULL;
    pool->overflowTail = NULL;
    pool->overflowFreeList = NULL;
    atomic_store_explicit(&pool->overflowCount, 0U, memory_order_relaxed);
    pool->overflowFreeChunks = 0U;
}

HelixSpanRingPool *HelixSpanRingPool_Create(void) {
    HelixSpanRingPool *pool = (HelixSpanRingPool *)HelixFootprint_AlignedCalloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, HelixFootprint_RuntimeCacheLineSize(),
        sizeof(HelixSpanRingPool));
    if (pool == NULL) {
        fprintf(stderr,
                "Helix GC: failed to allocate Green Tea span ring pool "
                "(%zu bytes)\n",
                sizeof(HelixSpanRingPool));
        _Exit(1);
    }
    helixSpanRingPoolInit(pool);
    return pool;
}

void HelixSpanRingPool_Destroy(HelixSpanRingPool *pool) {
    if (pool == NULL) {
        return;
    }
    helixSpanRingPoolReleaseOverflowChunks(pool);
    HelixFootprint_AlignedFree(HELIX_FOOTPRINT_RUNTIME_BUFFERS, pool,
                               sizeof(HelixSpanRingPool));
}

// Caller must hold `heap->metadataLock` (or be inside single-threaded
// `HelixHeap_Init` before `heap->initialized = true`).
static void *helixReserveBackingOrExit(HelixHeap *heap, size_t size,
                                       size_t alignment, const char *what,
                                       bool thpEnabled, HelixBackingKind kind,
                                       HelixBackingCategory category) {
    const HelixBackingStore *store = heap->backingStore;
    if (store == NULL || store->reserve == NULL) {
        GC_LOG_ERROR("Helix GC: missing backing store while reserving %s",
                     what);
        _Exit(1);
    }
    if (heap->backingMappingCount >= HELIX_MAX_BACKING_MAPPINGS) {
        GC_LOG_ERROR("Helix GC: backing mapping table overflow (%u/%u) for %s",
                     (unsigned)heap->backingMappingCount,
                     (unsigned)HELIX_MAX_BACKING_MAPPINGS, what);
        _Exit(1);
    }
    void *rawHandle = NULL;
    size_t rawSize = 0U;
    void *mem = store->reserve(store->ctx, size, alignment, kind, thpEnabled,
                               what, &rawHandle, &rawSize);
    if (mem == NULL) {
        GC_LOG_ERROR(
            "Helix GC: failed to map %zu bytes (align=%zu) for %s (%s)", size,
            alignment, what, store->name != NULL ? store->name : "unknown");
        _Exit(1);
    }
    if (alignment > 1U && (((alignment & (alignment - 1U)) != 0U) ||
                           (((uintptr_t)mem & (alignment - 1U)) != 0U))) {
        GC_LOG_ERROR("Helix GC: backing store '%s' returned misaligned ptr %p "
                     "for %s (required pow2 align=%zu)",
                     store->name != NULL ? store->name : "unknown", mem, what,
                     alignment);
        _Exit(1);
    }
    HelixBackingMapping *rec =
        &heap->backingMappings[heap->backingMappingCount++];
    rec->alignedAddr = mem;
    rec->size = size;
    rec->rawHandle = rawHandle;
    rec->rawSize = rawSize;
    rec->tag = what;
    rec->category = category;
    if ((unsigned)category < (unsigned)HELIX_BACKING_CAT_COUNT) {
        atomic_fetch_add_explicit(&heap->backingCategoryBytes[category],
                                  (uint64_t)size, memory_order_release);
    }
    return mem;
}

static void *reserveMetadataOrExit(HelixHeap *heap, size_t size,
                                   const char *what, bool allowThp,
                                   HelixBackingKind kind,
                                   HelixBackingCategory category) {
    const HelixBackingStore *store = heap->backingStore;
    size_t align = HelixFootprint_RuntimeCacheLineSize();
    bool useThp = false;
    if (store != NULL && store->supportsVirtualOvercommit) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        align = (size_t)getPageSize();
        if (align == 0U) {
            align = 4096U;
        }
#endif
        useThp = allowThp && heap->thpEnabled;
    }
    void *mem = helixReserveBackingOrExit(heap, size, align, what, useThp, kind,
                                          category);
    if (size >= ((size_t)2U << 20)) {
        (void)helixNumaBindRangeInterleaved(heap, mem, size);
    }
    return mem;
}

#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static void commitMetadataRange(const HelixHeap *heap, void *base,
                                size_t byteOff, size_t byteLen,
                                const char *what) {
    if (base == NULL || byteLen == 0) {
        return;
    }
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsVirtualOvercommit) {
        return;
    }
    size_t pageSize = getPageSize();
    size_t pageMask = pageSize - 1U;
    size_t start = byteOff & ~pageMask;
    size_t end = byteOff + byteLen;
    if (end < byteOff) {
        GC_LOG_ERROR("Helix GC: overflow committing %s", what);
        _Exit(1);
    }
    size_t roundedEnd = Helix_AlignUp(end, pageSize);
    if (roundedEnd < end) {
        GC_LOG_ERROR("Helix GC: overflow rounding commit end for %s", what);
        _Exit(1);
    }
    size_t commitSize = roundedEnd - start;
    bool ok = (heap->backingStore != NULL && heap->backingStore->commit != NULL)
                  ? heap->backingStore->commit(
                        heap->backingStore->ctx,
                        (void *)((uintptr_t)base + start), commitSize)
                  : false;
    if (!ok) {
        GC_LOG_ERROR("Helix GC: failed to commit %zu bytes at +%zu for %s",
                     commitSize, start, what);
        _Exit(1);
    }
}

static void commitBitmapRegionRange(const HelixHeap *heap,
                                    const HelixBitmap *bm, uint32_t startRegion,
                                    uint32_t regionCount, const char *what) {
    if (bm->words == NULL || regionCount == 0) {
        return;
    }
    size_t granulesPerRegion =
        heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t startGranule = (size_t)startRegion * granulesPerRegion;
    size_t endGranule = startGranule + (size_t)regionCount * granulesPerRegion;
    size_t startWord = startGranule >> 6;
    size_t endWord = (endGranule + 63U) >> 6;
    commitMetadataRange(heap, (void *)bm->words, startWord * sizeof(uint64_t),
                        (endWord - startWord) * sizeof(uint64_t), what);
}

static void commitCardRegionRange(const HelixHeap *heap, uint8_t *table,
                                  uint32_t startRegion, uint32_t regionCount,
                                  size_t elemSize, const char *what) {
    if (table == NULL || regionCount == 0) {
        return;
    }
    size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
    size_t startCard = (size_t)startRegion * cardsPerRegion;
    size_t cardCount = (size_t)regionCount * cardsPerRegion;
    commitMetadataRange(heap, (void *)table, startCard * elemSize,
                        cardCount * elemSize, what);
}

static void commitCardBitmapRegionRange(const HelixHeap *heap,
                                        const HelixBitmap *bm,
                                        uint32_t startRegion,
                                        uint32_t regionCount,
                                        const char *what) {
    if (bm->words == NULL || regionCount == 0) {
        return;
    }
    size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
    size_t startCard = (size_t)startRegion * cardsPerRegion;
    size_t endCard = startCard + (size_t)regionCount * cardsPerRegion;
    size_t startWord = startCard >> 6;
    size_t endWord = (endCard + 63U) >> 6;
    commitMetadataRange(heap, (void *)bm->words, startWord * sizeof(uint64_t),
                        (endWord - startWord) * sizeof(uint64_t), what);
}
#endif

static void commitCoreMetadataRange(HelixHeap *heap, uint32_t startRegion,
                                    uint32_t regionCount) {
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (regionCount == 0) {
        return;
    }
    commitMetadataRange(
        heap, (void *)heap->regions, (size_t)startRegion * sizeof(HelixRegion),
        (size_t)regionCount * sizeof(HelixRegion), "region descriptor table");
    commitMetadataRange(heap, (void *)heap->csetTable, (size_t)startRegion,
                        (size_t)regionCount, "cset table");
    commitCardRegionRange(heap, heap->cardTable, startRegion, regionCount,
                          sizeof(uint8_t), "card table");
    commitBitmapRegionRange(heap, &heap->allocBitmap, startRegion, regionCount,
                            "alloc bitmap");
    commitBitmapRegionRange(heap, &heap->pinBitmap, startRegion, regionCount,
                            "pin bitmap");
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

static void commitYoungMetadataRange(HelixHeap *heap, uint32_t startRegion,
                                     uint32_t regionCount) {
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    commitCardRegionRange(heap, heap->cardSnapshot, startRegion, regionCount,
                          sizeof(uint8_t), "card snapshot");
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

#ifndef SCALANATIVE_GC_HELIX_NO_MMU
static void commitYoungPinProbeRange(HelixHeap *heap, uint32_t startRegion,
                                     uint32_t regionCount) {
#if defined(_WIN32)
    if (regionCount == 0U || heap->youngPinLiveBitmap.words == NULL) {
        return;
    }
    commitBitmapRegionRange(heap, &heap->youngPinLiveBitmap, startRegion,
                            regionCount, "young pin probe bitmap");
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}
#endif

static void commitOldMetadataRange(HelixHeap *heap, uint32_t startRegion,
                                   uint32_t regionCount) {
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (regionCount == 0) {
        return;
    }
    commitBitmapRegionRange(heap, &heap->liveBitmap, startRegion, regionCount,
                            "live bitmap");
    commitBitmapRegionRange(heap, &heap->scannedBitmap, startRegion,
                            regionCount, "scanned bitmap");
    if (heap->spanQueueState != NULL) {
        size_t spansPerRegion = heap->regionSize >> HELIX_SPAN_SHIFT;
        size_t startSpan = (size_t)startRegion * spansPerRegion;
        size_t spanCount = (size_t)regionCount * spansPerRegion;
        commitMetadataRange(heap, (void *)heap->spanQueueState,
                            startSpan * sizeof(_Atomic(uint16_t)),
                            spanCount * sizeof(_Atomic(uint16_t)),
                            "span queue state");
    }
    commitCardRegionRange(heap, heap->oldDeltaCards, startRegion, regionCount,
                          sizeof(uint8_t), "old delta cards");
    commitCardRegionRange(heap, heap->oldGroupDeltaSnap, startRegion,
                          regionCount, sizeof(uint8_t), "old group delta snap");
    if (heap->oldDeltaBundle.words != NULL) {
        size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
        size_t startB = ((size_t)startRegion * cardsPerRegion) >> 6;
        size_t endB =
            (((size_t)(startRegion + regionCount) * cardsPerRegion) + 63U) >> 6;
        size_t startW = startB >> 6;
        size_t endW = (endB + 63U) >> 6;
        if (endW > startW) {
            commitMetadataRange(heap, (void *)heap->oldDeltaBundle.words,
                                startW * sizeof(_Atomic(uint64_t)),
                                (endW - startW) * sizeof(_Atomic(uint64_t)),
                                "old delta bundle");
            commitMetadataRange(heap,
                                (void *)heap->oldGroupDeltaBundleSnap.words,
                                startW * sizeof(_Atomic(uint64_t)),
                                (endW - startW) * sizeof(_Atomic(uint64_t)),
                                "old group delta bundle snap");
        }
    }
    commitCardRegionRange(heap, heap->oldGroupDrainCards, startRegion,
                          regionCount, sizeof(uint8_t),
                          "old group drain cards");
    commitCardRegionRange(heap, heap->oldGroupCardSnapshot, startRegion,
                          regionCount, sizeof(uint8_t),
                          "old group card snapshot");
    if (heap->oldPhase4YoungLimitOff != NULL) {
        commitMetadataRange(heap, (void *)heap->oldPhase4YoungLimitOff,
                            (size_t)startRegion * sizeof(_Atomic(uint32_t)),
                            (size_t)regionCount * sizeof(_Atomic(uint32_t)),
                            "old phase4 young limit");
    }
    if (heap->crdt.entries != NULL) {
        commitCardRegionRange(heap, (uint8_t *)heap->crdt.entries, startRegion,
                              regionCount, sizeof(uint32_t), "CRDT");
    }
#else
    (void)heap;
    (void)startRegion;
    (void)regionCount;
#endif
}

static bool helixShouldAllocParallelDeques(const HelixHeap *heap) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) ||                            \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)heap;
    return false;
#else
    return (heap->backingStore == NULL ||
            heap->backingStore->supportsVirtualOvercommit);
#endif
}

// =============================================================================
// Lazy Auxiliary Metadata Initialization (PR #5792)
// =============================================================================
void HelixHeap_EnsureYoungMetadata(HelixHeap *heap) {
    if (LIKELY(atomic_load_explicit(&heap->youngMetadataReady,
                                    memory_order_acquire))) {
        return;
    }
    mutex_lock(&heap->metadataLock);
    if (!atomic_load_explicit(&heap->youngMetadataReady,
                              memory_order_relaxed)) {
        heap->cardSnapshot = (uint8_t *)reserveMetadataOrExit(
            heap, heap->cardCount, "helix-card-snapshot", true,
            HELIX_BACKING_CORE_META, HELIX_BACKING_CAT_CARD_TABLES);
        heap->cardBackingYoung = heap->cardSnapshot;
        heap->youngWorkDeque = helixShouldAllocParallelDeques(heap)
                                   ? HelixChunkDequePool_Create()
                                   : NULL;
        commitYoungMetadataRange(heap, 0, heap->metadataCommittedRegions);
        atomic_store_explicit(&heap->youngMetadataReady, true,
                              memory_order_release);
    }
    mutex_unlock(&heap->metadataLock);
}

void HelixHeap_EnsureYoungPinProbeBitmap(HelixHeap *heap) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // Preserve strict SRAM footprint on freestanding/No-MMU targets.
    (void)heap;
    return;
#else
    if (LIKELY(atomic_load_explicit(&heap->youngPinProbeReady,
                                    memory_order_acquire))) {
        return;
    }
    mutex_lock(&heap->metadataLock);
    if (!atomic_load_explicit(&heap->youngPinProbeReady,
                              memory_order_relaxed)) {
        size_t objBitmapBytes = HelixBitmap_RequiredBytes(heap->granuleCount);
        void *probeBmMem = reserveMetadataOrExit(
            heap, objBitmapBytes, "helix-young-pin-probe-bitmap", false,
            HELIX_BACKING_CORE_META, HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS);
        HelixBitmap_Init(&heap->youngPinLiveBitmap, probeBmMem,
                         heap->granuleCount);
        commitYoungPinProbeRange(heap, 0U, heap->metadataCommittedRegions);
        if (heap->youngPinnedRootWords == NULL) {
            heap->youngPinnedRootWords = (uintptr_t *)HelixFootprint_Malloc(
                HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                (size_t)HELIX_YOUNG_PINNED_ROOT_CAP * sizeof(uintptr_t));
        }
        atomic_store_explicit(&heap->youngPinProbeReady, true,
                              memory_order_release);
    }
    mutex_unlock(&heap->metadataLock);
#endif
}

void HelixHeap_EnsureOldMetadata(HelixHeap *heap) {
    if (LIKELY(atomic_load_explicit(&heap->oldMetadataReady,
                                    memory_order_acquire))) {
        return;
    }
    mutex_lock(&heap->metadataLock);
    if (!atomic_load_explicit(&heap->oldMetadataReady, memory_order_relaxed)) {
        size_t objBitmapBytes = HelixBitmap_RequiredBytes(heap->granuleCount);
        void *liveBmMem = reserveMetadataOrExit(
            heap, objBitmapBytes, "helix-live-bitmap", true,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS);
        HelixBitmap_Init(&heap->liveBitmap, liveBmMem, heap->granuleCount);

        void *scannedBmMem = reserveMetadataOrExit(
            heap, objBitmapBytes, "helix-scanned-bitmap", true,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS);
        HelixBitmap_Init(&heap->scannedBitmap, scannedBmMem,
                         heap->granuleCount);

        heap->spanQueueState = (_Atomic(uint16_t) *)reserveMetadataOrExit(
            heap, heap->spanCount * sizeof(_Atomic(uint16_t)),
            "helix-span-queue", true, HELIX_BACKING_CONC_META,
            HELIX_BACKING_CAT_OTHER_METADATA);

        heap->oldDeltaCards = (uint8_t *)reserveMetadataOrExit(
            heap, heap->cardCount, "helix-old-delta-cards", true,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_CARD_TABLES);
        heap->oldGroupDeltaSnap = (uint8_t *)reserveMetadataOrExit(
            heap, heap->cardCount, "helix-old-delta-snap", true,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_CARD_TABLES);
        size_t deltaBundleCount = (heap->cardCount + 63U) >> 6;
        size_t deltaBundleBytes = HelixBitmap_RequiredBytes(deltaBundleCount);
        void *deltaBundleMem = reserveMetadataOrExit(
            heap, deltaBundleBytes, "helix-old-delta-bundle", false,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_CARD_TABLES);
        HelixBitmap_Init(&heap->oldDeltaBundle, deltaBundleMem,
                         deltaBundleCount);
        void *deltaBundleSnapMem = reserveMetadataOrExit(
            heap, deltaBundleBytes, "helix-old-delta-bundle-snap", false,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_CARD_TABLES);
        HelixBitmap_Init(&heap->oldGroupDeltaBundleSnap, deltaBundleSnapMem,
                         deltaBundleCount);
        heap->oldGroupDrainCards = (uint8_t *)reserveMetadataOrExit(
            heap, heap->cardCount, "helix-old-drain-cards", true,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_CARD_TABLES);
        heap->oldGroupCardSnapshot = (uint8_t *)reserveMetadataOrExit(
            heap, heap->cardCount, "helix-old-card-snapshot", true,
            HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_CARD_TABLES);
        heap->cardBackingOld[0] = heap->oldDeltaCards;
        heap->cardBackingOld[1] = heap->oldGroupDeltaSnap;
        heap->cardBackingOld[2] = heap->oldGroupDrainCards;
        heap->cardBackingOld[3] = heap->oldGroupCardSnapshot;
        _Static_assert(((size_t)1U << HELIX_MAX_REGION_SHIFT) <= UINT32_MAX,
                       "oldPhase4YoungLimitOff uint32_t must hold regionSize");
        heap->oldPhase4YoungLimitOff =
            (_Atomic(uint32_t) *)reserveMetadataOrExit(
                heap, (size_t)heap->maxRegions * sizeof(_Atomic(uint32_t)),
                "helix-old-p4-young-limit", false, HELIX_BACKING_CONC_META,
                HELIX_BACKING_CAT_OTHER_METADATA);

        size_t crdtBytes = HelixCRDT_RequiredBytes(heap->cardCount);
        void *crdtMem = reserveMetadataOrExit(
            heap, crdtBytes, "helix-crdt", true, HELIX_BACKING_CONC_META,
            HELIX_BACKING_CAT_REMEMBERED_SETS);
        HelixCRDT_Init(&heap->crdt, crdtMem, heap->cardCount);
        if (helixShouldAllocParallelDeques(heap)) {
            heap->oldMarkDeque = HelixChunkDequePool_Create();
            heap->oldSpanRing = HelixSpanRingPool_Create();
            heap->oldSpanRingFromBacking = false;
        } else {
            heap->oldMarkDeque = NULL;
            heap->oldSpanRing = (HelixSpanRingPool *)reserveMetadataOrExit(
                heap, sizeof(HelixSpanRingPool), "helix-old-span-ring", false,
                HELIX_BACKING_CONC_META, HELIX_BACKING_CAT_OTHER_METADATA);
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
            commitMetadataRange(heap, heap->oldSpanRing, 0U,
                                sizeof(HelixSpanRingPool), "old span ring");
#endif
            helixSpanRingPoolInit(heap->oldSpanRing);
            heap->oldSpanRingFromBacking = true;
        }

        commitOldMetadataRange(heap, 0, heap->metadataCommittedRegions);

        atomic_store_explicit(&heap->oldMetadataReady, true,
                              memory_order_release);
    }
    mutex_unlock(&heap->metadataLock);
}

bool HelixHeap_EnsureGroupRSet(HelixHeap *heap, uint32_t groupIdx) {
    _Static_assert(HELIX_MAX_GROUPS <= 32U,
                   "groupRSetReadyMask requires HELIX_MAX_GROUPS <= 32");
    assert(groupIdx < HELIX_MAX_GROUPS);
    if (UNLIKELY(groupIdx >= HELIX_MAX_GROUPS)) {
        return false;
    }
    uint32_t bit = (uint32_t)1U << groupIdx;
    if (LIKELY((atomic_load_explicit(&heap->groupRSetReadyMask,
                                     memory_order_acquire) &
                bit) != 0U)) {
        return false;
    }
    mutex_lock(&heap->metadataLock);
    bool newlyMapped = false;
    if (heap->groupRSets[groupIdx].words == NULL) {
        size_t rsetBytes = HelixBitmap_RequiredBytes(heap->cardCount);
        void *rsetMem = reserveMetadataOrExit(
            heap, rsetBytes, "helix-group-rset", true, HELIX_BACKING_CONC_META,
            HELIX_BACKING_CAT_REMEMBERED_SETS);
        HelixBitmap_Init(&heap->groupRSets[groupIdx], rsetMem, heap->cardCount);
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        commitCardBitmapRegionRange(heap, &heap->groupRSets[groupIdx], 0U,
                                    heap->metadataCommittedRegions,
                                    "group RSet");
#endif
        newlyMapped = true;
    }
    atomic_fetch_or_explicit(&heap->groupRSetReadyMask, bit,
                             memory_order_release);
    mutex_unlock(&heap->metadataLock);
    return newlyMapped;
}

// =============================================================================
// Heap Initialization & Shutdown
// =============================================================================
static double parseDoubleEnvWithFlag(const char *name, double defVal,
                                     bool *outExplicit) {
    if (outExplicit != NULL)
        *outExplicit = false;
    const char *env = getenv(name);
    if (env == NULL || env[0] == '\0')
        return defVal;
    char *end = NULL;
    double v = strtod(env, &end);
    if (end == env || v <= 0.0 || v >= 1.0)
        return defVal;
    if (outExplicit != NULL)
        *outExplicit = true;
    return v;
}

HELIX_INTERNAL uint64_t helix_parseUint64EnvOrDefault(const char *envName,
                                                      uint64_t defaultVal) {
    const char *raw = getenv(envName);
    if (raw == NULL || raw[0] == '\0') {
        return defaultVal;
    }
    const char *p = raw;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') {
        p++;
    }
    if (*p == '+') {
        p++;
    }
    if (*p < '0' || *p > '9') {
        GC_LOG_WARN("Ignoring %s=%s, using default %llu", envName, raw,
                    (unsigned long long)defaultVal);
        return defaultVal;
    }
    errno = 0;
    char *endPtr = NULL;
    unsigned long long parsed = strtoull(p, &endPtr, 10);
    while (endPtr != NULL && (*endPtr == ' ' || *endPtr == '\t' ||
                              *endPtr == '\r' || *endPtr == '\n')) {
        endPtr++;
    }
    if (errno == ERANGE || endPtr == NULL || endPtr == p || *endPtr != '\0' ||
        (uint64_t)parsed != parsed) {
        GC_LOG_WARN("Ignoring %s=%s, using default %llu", envName, raw,
                    (unsigned long long)defaultVal);
        return defaultVal;
    }
    return (uint64_t)parsed;
}

static double parseDoubleEnv(const char *name, double defVal) {
    return parseDoubleEnvWithFlag(name, defVal, NULL);
}

static void initRegionDescriptor(HelixHeap *heap, uint32_t i) {
    HelixRegion *r = &heap->regions[i];
    r->id = i;
    atomic_init(&r->state, HELIX_REGION_FREE);
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
    atomic_init(&r->top, base);
    atomic_init(&r->tams, base);
    atomic_init(&r->liveBytes, 0);
    atomic_init(&r->permanentPinCount, 0);
    atomic_init(&r->transientPinCount, 0U);
    atomic_init(&r->cyclePinned, 0);
    atomic_init(&r->age, 0);
    atomic_init(&r->groupId, -1);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    atomic_init(&r->regionFlags, HELIX_REGION_FLAG_NONE);
    atomic_init(&r->dirtyLimit, base);
    atomic_init(&r->bitmapState, HELIX_BM_FULL);
    r->decayState = HELIX_REGION_DECAY_CLEAN;
}

static void reinitShrunkRegionDescriptor(HelixHeap *heap, uint32_t i) {
    HelixRegion *r = &heap->regions[i];
    r->id = i;
    atomic_store_explicit(&r->state, HELIX_REGION_FREE, memory_order_relaxed);
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, i);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_relaxed);
    if (HelixHeap_HasOldMetadata(heap) &&
        heap->oldPhase4YoungLimitOff != NULL) {
        atomic_store_explicit(&heap->oldPhase4YoungLimitOff[i], 0U,
                              memory_order_relaxed);
    }
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, 0, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    HelixRegion_ResetLifecycleFlags(r, HELIX_REGION_FLAG_NONE,
                                    memory_order_relaxed);
    // Preserve r->dirtyLimit, r->decayState, and HELIX_REGION_FLAG_PRETOUCHED
    // across tail-shrink + re-grow so macOS/Windows MADV_FREE_REUSABLE /
    // MEM_RESET pages still zero dirty bytes and restore footprint accounting
    // on reuse.
    atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL, memory_order_relaxed);
}

// =============================================================================
// Lowest-Address First-Fit Flat Free-Region Bitmaps & Lock-Free Hot Magazine
// =============================================================================

static inline bool helixIsLongLivedSingleState(HelixRegionState st) {
    return st != HELIX_REGION_YOUNG && st != HELIX_REGION_YOUNG_SURVIVOR;
}

typedef enum {
    HELIX_QUAD_CLASS_YOUNG_PARTIAL = 0,
    HELIX_QUAD_CLASS_OLD_PARTIAL = 1,
    HELIX_QUAD_CLASS_PADDED_FULL = 2
} HelixQuadPopClass;

static inline uint64_t
freeBitmapSelectQuadClassWordLocked(const HelixHeap *heap, uint32_t w,
                                    uint32_t committed, uint64_t tierBits,
                                    HelixQuadPopClass qClass) {
    uint64_t validMask = HelixSwar_ValidWordMask64(committed, w);
    if ((tierBits & validMask) == 0ULL) {
        return 0ULL;
    }
    uint64_t freeComb = heap->freeHotBitmap[w] | heap->freeColdBitmap[w];
    uint64_t youngBits = (heap->youngRegionBitmap != NULL)
                             ? atomic_load_explicit(&heap->youngRegionBitmap[w],
                                                    memory_order_relaxed)
                             : 0ULL;
    uint64_t youngPartial = 0ULL;
    uint64_t oldPartial = 0ULL;
    uint64_t paddedFull = 0ULL;
    HelixSwar_PartitionQuadClasses64(tierBits, freeComb, youngBits, validMask,
                                     &youngPartial, &oldPartial, &paddedFull);
    if (qClass == HELIX_QUAD_CLASS_YOUNG_PARTIAL) {
        return youngPartial;
    }
    if (qClass == HELIX_QUAD_CLASS_OLD_PARTIAL) {
        return oldPartial;
    }
    return paddedFull;
}

static inline uint64_t helixNumaSlotWordFilter(const HelixHeap *heap,
                                               uint32_t w, int preferredSlot,
                                               bool localPass) {
    if (preferredSlot < 0 || heap->numaNodeCount <= 1U) {
        return localPass ? ~0ULL : 0ULL;
    }
    uint32_t uSlot = (uint32_t)preferredSlot % heap->numaNodeCount;
    if (heap->numaBlockShift >= 6U) {
        // Every 64-region bitmap word falls uniformly inside a single NUMA
        // block when `numaBlockShift >= 6` (e.g. TB-scale VMA-bounded blocks),
        // giving exact O(1) filtering with zero mask-table expansion.
        uint32_t wordSlot =
            (w >> (heap->numaBlockShift - 6U)) % heap->numaNodeCount;
        bool isLocal = (wordSlot == uSlot);
        return (isLocal == localPass) ? ~0ULL : 0ULL;
    }
    uint64_t m = heap->numaWordMasks[w % heap->numaNodeCount][uSlot];
    return localPass ? m : ~m;
}

static inline void helixAccountNumaPop(HelixHeap *heap, int preferredSlot,
                                       uint32_t id) {
    if (preferredSlot < 0 || heap->numaNodeCount <= 1U) {
        return;
    }
    uint32_t gotSlot = HelixPolicy_NumaSlotForRegion(id, heap->numaBlockShift,
                                                     heap->numaNodeCount);
    if (gotSlot == ((uint32_t)preferredSlot % heap->numaNodeCount)) {
        atomic_fetch_add_explicit(&heap->numaLocalRegionPops, 1ULL,
                                  memory_order_relaxed);
    } else {
        atomic_fetch_add_explicit(&heap->numaFallbackRegionPops, 1ULL,
                                  memory_order_relaxed);
    }
}

static inline uint32_t freeHotBitmapPopClassMaskedLocked(HelixHeap *heap,
                                                         uint32_t committed,
                                                         HelixQuadPopClass qCls,
                                                         int preferredSlot,
                                                         bool localPass) {
    uint32_t wordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t raw = heap->freeHotBitmap[w];
        uint64_t filtered =
            raw & helixNumaSlotWordFilter(heap, w, preferredSlot, localPass);
        if (filtered == 0ULL) {
            continue;
        }
        uint64_t cand = freeBitmapSelectQuadClassWordLocked(heap, w, committed,
                                                            filtered, qCls);
        if (cand != 0ULL) {
            uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(cand);
            uint32_t id = (w << 6) + bitIdx;
            if (LIKELY(id < committed)) {
                heap->freeHotBitmap[w] = raw & ~(1ULL << bitIdx);
                if (heap->decayWheel.nodes != NULL) {
                    HelixDecayWheel_Deschedule(&heap->decayWheel, id);
                }
                helixAccountNumaPop(heap, preferredSlot, id);
                return id;
            }
        }
    }
    return UINT32_MAX;
}

static inline uint32_t
freeHotBitmapPopClassPassSlotLocked(HelixHeap *heap, uint32_t committed,
                                    HelixQuadPopClass qCls, int preferredSlot) {
    uint32_t id = freeHotBitmapPopClassMaskedLocked(heap, committed, qCls,
                                                    preferredSlot, true);
    if (id != UINT32_MAX || preferredSlot < 0 || heap->numaNodeCount <= 1U) {
        return id;
    }
    return freeHotBitmapPopClassMaskedLocked(heap, committed, qCls,
                                             preferredSlot, false);
}

#ifndef SCALANATIVE_GC_HELIX_NO_MMU
static inline uint32_t freeHotBitmapPopClassPassLocked(HelixHeap *heap,
                                                       uint32_t committed,
                                                       HelixQuadPopClass qCls) {
    return freeHotBitmapPopClassPassSlotLocked(heap, committed, qCls, -1);
}
static inline uint32_t freeHotBitmapPopLowestLocked(HelixHeap *heap,
                                                    uint32_t committed) {
    uint32_t id = freeHotBitmapPopClassPassLocked(
        heap, committed, HELIX_QUAD_CLASS_YOUNG_PARTIAL);
    if (id != UINT32_MAX) {
        return id;
    }
    id = freeHotBitmapPopClassPassLocked(heap, committed,
                                         HELIX_QUAD_CLASS_OLD_PARTIAL);
    if (id != UINT32_MAX) {
        return id;
    }
    return freeHotBitmapPopClassPassLocked(heap, committed,
                                           HELIX_QUAD_CLASS_PADDED_FULL);
}
#endif

// Quiesce all in-flight lock-free `hotFreeMag` poppers via the strict C11
// `seq_cst` Dekker handshake (`draining++` -> wait `activePoppers == 0`),
// return every staged `DIRTY` free region back to `freeHotBitmap` (re-arming
// `decayWheel`), and restore `draining--`. Caller MUST hold `heap->regionLock`.
void HelixHeap_DrainHotFreeMagLocked(HelixHeap *heap) {
    HelixHotFreeMag *mag = &heap->hotFreeMag;
    atomic_fetch_add_explicit(&mag->draining, 1U, memory_order_seq_cst);
    uint32_t spins = 0U;
    while (atomic_load_explicit(&mag->activePoppers, memory_order_seq_cst) !=
           0U) {
        if (spins < 64U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
        spins++;
    }
    if (atomic_load_explicit(&mag->count, memory_order_acquire) > 0U) {
        for (uint32_t i = 0U; i < HELIX_HOT_FREE_MAG_CAP; i++) {
            uint32_t id = atomic_exchange_explicit(&mag->slots[i], UINT32_MAX,
                                                   memory_order_acq_rel);
            if (id != UINT32_MAX) {
                helixFreeBitmapAddLocked(heap, id);
            }
        }
        atomic_store_explicit(&mag->count, 0U, memory_order_release);
    }
    atomic_store_explicit(&mag->head, 0U, memory_order_relaxed);
    atomic_store_explicit(&mag->tail, 0U, memory_order_relaxed);
    atomic_fetch_sub_explicit(&mag->draining, 1U, memory_order_release);
}

static inline uint32_t
freeMuzzyBitmapPopClassMaskedLocked(HelixHeap *heap, uint32_t committed,
                                    HelixQuadPopClass qCls, int preferredSlot,
                                    bool localPass) {
    uint32_t wordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t raw = heap->freeMuzzyBitmap[w];
        uint64_t filtered =
            raw & helixNumaSlotWordFilter(heap, w, preferredSlot, localPass);
        if (filtered == 0ULL) {
            continue;
        }
        uint64_t cand = freeBitmapSelectQuadClassWordLocked(heap, w, committed,
                                                            filtered, qCls);
        if (cand != 0ULL) {
            uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(cand);
            uint32_t id = (w << 6) + bitIdx;
            if (LIKELY(id < committed)) {
                uint64_t mask = 1ULL << bitIdx;
                heap->freeMuzzyBitmap[w] &= ~mask;
                heap->freeColdBitmap[w] &= ~mask;
                helixFreeCountAdjustMuzzyLocked(heap, -1);
                helixAccountNumaPop(heap, preferredSlot, id);
                return id;
            }
        }
    }
    return UINT32_MAX;
}

static inline uint32_t
freeMuzzyBitmapPopClassPassSlotLocked(HelixHeap *heap, uint32_t committed,
                                      HelixQuadPopClass qCls,
                                      int preferredSlot) {
    uint32_t id = freeMuzzyBitmapPopClassMaskedLocked(heap, committed, qCls,
                                                      preferredSlot, true);
    if (id != UINT32_MAX || preferredSlot < 0 || heap->numaNodeCount <= 1U) {
        return id;
    }
    return freeMuzzyBitmapPopClassMaskedLocked(heap, committed, qCls,
                                               preferredSlot, false);
}

static inline uint32_t
freeColdBitmapPopClassMaskedLocked(HelixHeap *heap, uint32_t committed,
                                   HelixQuadPopClass qCls, int preferredSlot,
                                   bool localPass) {
    uint32_t wordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t raw = heap->freeColdBitmap[w];
        uint64_t filtered =
            raw & helixNumaSlotWordFilter(heap, w, preferredSlot, localPass);
        if (filtered == 0ULL) {
            continue;
        }
        uint64_t cand = freeBitmapSelectQuadClassWordLocked(heap, w, committed,
                                                            filtered, qCls);
        if (cand != 0ULL) {
            uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(cand);
            uint32_t id = (w << 6) + bitIdx;
            if (LIKELY(id < committed)) {
                heap->freeColdBitmap[w] = raw & ~(1ULL << bitIdx);
                helixFreeCountAdjustCleanLocked(heap, -1);
                helixAccountNumaPop(heap, preferredSlot, id);
                return id;
            }
        }
    }
    return UINT32_MAX;
}

static inline uint32_t
freeColdBitmapPopClassPassSlotLocked(HelixHeap *heap, uint32_t committed,
                                     HelixQuadPopClass qCls,
                                     int preferredSlot) {
    uint32_t id = freeColdBitmapPopClassMaskedLocked(heap, committed, qCls,
                                                     preferredSlot, true);
    if (id != UINT32_MAX || preferredSlot < 0 || heap->numaNodeCount <= 1U) {
        return id;
    }
    return freeColdBitmapPopClassMaskedLocked(heap, committed, qCls,
                                              preferredSlot, false);
}

static inline bool freeBitmapDrainHotMagIfNonEmptyLocked(HelixHeap *heap,
                                                         bool *alreadyDrained) {
    if (*alreadyDrained) {
        return false;
    }
    if (atomic_load_explicit(&heap->hotFreeMag.count, memory_order_acquire) >
            0U ||
        atomic_load_explicit(&heap->hotFreeMag.activePoppers,
                             memory_order_acquire) > 0U) {
        HelixHeap_DrainHotFreeMagLocked(heap);
        *alreadyDrained = true;
        return true;
    }
    *alreadyDrained = true;
    return false;
}

static inline uint32_t
freeBitmapPopForStateSlotLocked(HelixHeap *heap, uint32_t committed,
                                HelixRegionState newState, int preferredSlot) {
    const bool longLived = helixIsLongLivedSingleState(newState);
    const HelixQuadPopClass priCls = longLived ? HELIX_QUAD_CLASS_OLD_PARTIAL
                                               : HELIX_QUAD_CLASS_YOUNG_PARTIAL;
    const HelixQuadPopClass secCls = longLived ? HELIX_QUAD_CLASS_YOUNG_PARTIAL
                                               : HELIX_QUAD_CLASS_OLD_PARTIAL;
    const bool protectQuads =
        atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                             memory_order_relaxed) > 0ULL;
    bool magDrained = false;

    // 1. Primary generational partial-quad pass on hot DIRTY pages.
    uint32_t id = freeHotBitmapPopClassPassSlotLocked(heap, committed, priCls,
                                                      preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }
    if (longLived && freeBitmapDrainHotMagIfNonEmptyLocked(heap, &magDrained)) {
        id = freeHotBitmapPopClassPassSlotLocked(heap, committed, priCls,
                                                 preferredSlot);
        if (id != UINT32_MAX) {
            return id;
        }
    }
    if (protectQuads) {
        id = freeMuzzyBitmapPopClassPassSlotLocked(heap, committed, priCls,
                                                   preferredSlot);
        if (id != UINT32_MAX) {
            return id;
        }
    }

    // 2. Secondary partial-quad pass across hot DIRTY (and zero-fault MUZZY
    //    when 4x Super-Regions are active) before shattering any full 4-quad.
    id = freeHotBitmapPopClassPassSlotLocked(heap, committed, secCls,
                                             preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }
    if (freeBitmapDrainHotMagIfNonEmptyLocked(heap, &magDrained)) {
        id = freeHotBitmapPopClassPassSlotLocked(heap, committed, priCls,
                                                 preferredSlot);
        if (id != UINT32_MAX) {
            return id;
        }
        id = freeHotBitmapPopClassPassSlotLocked(heap, committed, secCls,
                                                 preferredSlot);
        if (id != UINT32_MAX) {
            return id;
        }
    }
    if (protectQuads) {
        id = freeMuzzyBitmapPopClassPassSlotLocked(heap, committed, secCls,
                                                   preferredSlot);
        if (id != UINT32_MAX) {
            return id;
        }
    }

    // 3. No hot/muzzy partial quads remain: break the lowest-address full
    //    4-aligned quad on hot DIRTY pages first, then MUZZY, then CLEAN.
    id = freeHotBitmapPopClassPassSlotLocked(
        heap, committed, HELIX_QUAD_CLASS_PADDED_FULL, preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }

    id = freeMuzzyBitmapPopClassPassSlotLocked(heap, committed, priCls,
                                               preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }
    id = freeMuzzyBitmapPopClassPassSlotLocked(heap, committed, secCls,
                                               preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }
    id = freeMuzzyBitmapPopClassPassSlotLocked(
        heap, committed, HELIX_QUAD_CLASS_PADDED_FULL, preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }

    id = freeColdBitmapPopClassPassSlotLocked(heap, committed, priCls,
                                              preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }
    id = freeColdBitmapPopClassPassSlotLocked(heap, committed, secCls,
                                              preferredSlot);
    if (id != UINT32_MAX) {
        return id;
    }
    return freeColdBitmapPopClassPassSlotLocked(
        heap, committed, HELIX_QUAD_CLASS_PADDED_FULL, preferredSlot);
}

// SIMD + 64-bit aligned run search for power-of-2 spans (2 or 4 regions):
// scans 256 regions per iteration in NEON/AVX2 when `span == 4` on large heaps
// (`>= 256` regions), keeping 4x Medium Super-Regions aligned to 1-2 MiB
// boundaries (Go pageAlloc / Linux THP alignment, zero partial hugepage splits)
// while searching strictly lowest-address-first (LAFF).
typedef enum {
    HELIX_FREE_RUN_HOT_ONLY = 0,
    HELIX_FREE_RUN_HOT_OR_MUZZY = 1,
    HELIX_FREE_RUN_ANY = 2
} HelixFreeRunTier;

static inline uint64_t freeBitmapTierWordLocked(const HelixHeap *heap,
                                                uint32_t w,
                                                HelixFreeRunTier tier) {
    if (tier == HELIX_FREE_RUN_HOT_ONLY) {
        return heap->freeHotBitmap[w];
    }
    if (tier == HELIX_FREE_RUN_HOT_OR_MUZZY) {
        return heap->freeHotBitmap[w] | heap->freeMuzzyBitmap[w];
    }
    return heap->freeHotBitmap[w] | heap->freeColdBitmap[w];
}

static uint32_t freeBitmapFindAlignedRunInMaskLocked(const HelixHeap *heap,
                                                     uint32_t committed,
                                                     uint32_t span,
                                                     HelixFreeRunTier tier) {
    if (span != 2U && span != 4U) {
        return UINT32_MAX;
    }
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t w = 0U;
    if (span == 4U) {
        // Full interior 4-word (256-region) SIMD chunks strictly below any
        // partial tail word so committed-bit masking is never needed here.
        uint32_t fullWords = committed >> 6;
        for (; w + 4U <= fullWords; w += 4U) {
            uint64_t avail4[4] = {
                freeBitmapTierWordLocked(heap, w + 0U, tier),
                freeBitmapTierWordLocked(heap, w + 1U, tier),
                freeBitmapTierWordLocked(heap, w + 2U, tier),
                freeBitmapTierWordLocked(heap, w + 3U, tier),
            };
            int bitOff = HelixSimd_FindAlignedRun4In4Words(avail4);
            if (bitOff >= 0) {
                return (w << 6) + (uint32_t)bitOff;
            }
        }
    }
    if (span == 2U) {
        // Prefer 2-aligned pairs inside already-partial 4-aligned quads before
        // shattering an intact 4-aligned free quad.
        for (uint32_t pw = 0U; pw < wordLimit; pw++) {
            uint64_t validMask = HelixSwar_ValidWordMask64(committed, pw);
            uint64_t avail =
                freeBitmapTierWordLocked(heap, pw, tier) & validMask;
            if (avail == 0ULL) {
                continue;
            }
            uint64_t freeComb =
                (heap->freeHotBitmap[pw] | heap->freeColdBitmap[pw]) &
                validMask;
            uint64_t fullMask =
                HelixSwar_FullQuadsMask64(freeComb | ~validMask);
            uint64_t partAvail = avail & ~fullMask;
            uint64_t m = partAvail & (partAvail >> 1) & 0x5555555555555555ULL;
            if (m != 0ULL) {
                return (pw << 6) + (uint32_t)HelixSwar_Ctz64(m);
            }
        }
    }
    for (; w < wordLimit; w++) {
        uint64_t avail = freeBitmapTierWordLocked(heap, w, tier) &
                         HelixSwar_ValidWordMask64(committed, w);
        if (avail == 0ULL) {
            continue;
        }
        uint64_t m;
        if (span == 4U) {
            uint64_t p2 = avail & (avail >> 1);
            m = p2 & (p2 >> 2) & 0x1111111111111111ULL;
        } else {
            m = avail & (avail >> 1) & 0x5555555555555555ULL;
        }
        if (m != 0ULL) {
            return (w << 6) + (uint32_t)HelixSwar_Ctz64(m);
        }
    }
    return UINT32_MAX;
}

// Word-level lowest-address contiguous run search (word-level contiguous
// bitmask scan). Touches zero HelixRegion descriptors.
static uint32_t freeBitmapFindRunInMaskLocked(const HelixHeap *heap,
                                              uint32_t committed, uint32_t span,
                                              HelixFreeRunTier tier) {
    if (span == 0U || span > committed)
        return UINT32_MAX;
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t runStart = 0U;
    uint32_t runLen = 0U;
    for (uint32_t w = 0; w < wordLimit; w++) {
        uint64_t avail = freeBitmapTierWordLocked(heap, w, tier);
        if (w == wordLimit - 1U && (committed & 63U) != 0U) {
            avail &= ((1ULL << (committed & 63U)) - 1ULL);
        }
        if (avail == 0ULL) {
            runLen = 0U;
            continue;
        }
        if (avail == ~0ULL) {
            if (runLen == 0U)
                runStart = w << 6;
            runLen += 64U;
            if (runLen >= span)
                return runStart;
            continue;
        }
        uint32_t bit = 0U;
        while (bit < 64U) {
            uint64_t shifted = avail >> bit;
            if (shifted == 0ULL) {
                runLen = 0U;
                break;
            }
            uint32_t zeros = (uint32_t)__builtin_ctzll(shifted);
            if (zeros > 0U) {
                runLen = 0U;
                bit += zeros;
                if (bit >= 64U)
                    break;
                shifted = avail >> bit;
            }
            uint64_t inv = ~shifted;
            uint32_t ones =
                (inv == 0ULL) ? (64U - bit) : (uint32_t)__builtin_ctzll(inv);
            if (ones > 64U - bit)
                ones = 64U - bit;
            if (runLen == 0U)
                runStart = (w << 6) + bit;
            runLen += ones;
            if (runLen >= span)
                return runStart;
            bit += ones;
            if (bit < 64U)
                runLen = 0U;
        }
    }
    return UINT32_MAX;
}

// 3-tier `dirty -> muzzy -> clean` tiered LAFF run
// search:
//   1. Hot (resident DIRTY pages) + power-of-2 aligned (zero page faults, THP
//      aligned);
//   2. Hot unaligned (zero page faults);
//   3. Combined (Hot | Cold) + power-of-2 aligned;
//   4. Combined (Hot | Cold) general LAFF fallback (preserves tail shrink).
static uint32_t freeBitmapFindAlignedRunForSlotLocked(const HelixHeap *heap,
                                                      uint32_t committed,
                                                      uint32_t span,
                                                      HelixFreeRunTier tier,
                                                      int preferredSlot) {
    if (preferredSlot < 0 || heap->numaNodeCount <= 1U ||
        (span != 2U && span != 4U)) {
        return freeBitmapFindAlignedRunInMaskLocked(heap, committed, span,
                                                    tier);
    }
    uint32_t wordLimit = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t avail = freeBitmapTierWordLocked(heap, w, tier) &
                         HelixSwar_ValidWordMask64(committed, w) &
                         helixNumaSlotWordFilter(heap, w, preferredSlot, true);
        if (avail == 0ULL) {
            continue;
        }
        uint64_t m;
        if (span == 4U) {
            uint64_t p2 = avail & (avail >> 1);
            m = p2 & (p2 >> 2) & 0x1111111111111111ULL;
        } else {
            m = avail & (avail >> 1) & 0x5555555555555555ULL;
        }
        if (m != 0ULL) {
            return (w << 6) + (uint32_t)HelixSwar_Ctz64(m);
        }
    }
    return freeBitmapFindAlignedRunInMaskLocked(heap, committed, span, tier);
}

static uint32_t freeBitmapFindRunSlotLocked(const HelixHeap *heap,
                                            uint32_t committed, uint32_t span,
                                            int preferredSlot) {
    if (span == 0U || span > committed) {
        return UINT32_MAX;
    }
    for (int t = (int)HELIX_FREE_RUN_HOT_ONLY; t <= (int)HELIX_FREE_RUN_ANY;
         t++) {
        HelixFreeRunTier tier = (HelixFreeRunTier)t;
        if (span == 2U || span == 4U) {
            uint32_t rAligned = freeBitmapFindAlignedRunForSlotLocked(
                heap, committed, span, tier, preferredSlot);
            if (rAligned != UINT32_MAX) {
                return rAligned;
            }
        }
        uint32_t rAny =
            freeBitmapFindRunInMaskLocked(heap, committed, span, tier);
        if (rAny != UINT32_MAX) {
            return rAny;
        }
    }
    return UINT32_MAX;
}

static uint32_t freeBitmapFindRunLocked(const HelixHeap *heap,
                                        uint32_t committed, uint32_t span) {
    return freeBitmapFindRunSlotLocked(heap, committed, span, -1);
}

HELIX_COLD void HelixHeap_Init(HelixHeap *heap, size_t minHeapSize,
                               size_t maxHeapSize) {
    memset(heap, 0, sizeof(HelixHeap));
    const HelixBackingStore *store = HelixBackingStore_GetDefault();
    if (store == NULL || store->reserve == NULL) {
        GC_LOG_ERROR("Helix GC: no backing store available for heap init");
        _Exit(1);
    }
    heap->backingStore = store;
    const bool isNoMmu = !store->supportsVirtualOvercommit;
    const bool allowMicroRegions = isNoMmu || (UINTPTR_MAX == UINT32_MAX) ||
#if defined(SCALANATIVE_GC_HELIX_EMBEDDED) || defined(TARGET_PLAYDATE) ||      \
    defined(SCALANATIVE_GC_HELIX_NO_MMU)
                                   true;
#else
                                   false;
#endif

    // Distinguish explicit over-limit heap requests from auto-sizing
    // (`maxHeapSize == 0`).
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    const bool explicitOverCompressedLimit =
        (maxHeapSize > HELIX_COMPRESSED_MAX_HEAP_BYTES) &&
        ((Parse_Env_Or_Default("GC_MAXIMUM_HEAP_SIZE", 0) >
          HELIX_COMPRESSED_MAX_HEAP_BYTES)
#ifdef SCALANATIVE_GC_CONFIG_MAX_HEAP_SIZE
         || ((size_t)SCALANATIVE_GC_CONFIG_MAX_HEAP_SIZE >
             HELIX_COMPRESSED_MAX_HEAP_BYTES)
#endif
        );
#endif
    size_t memLimit = getMemoryLimit();
    if (maxHeapSize == 0U) {
        maxHeapSize =
            isNoMmu ? memLimit
                    : HelixMemoryControl_ProbeContainerHeapLimit(memLimit);
#if UINTPTR_MAX == UINT32_MAX
        if (maxHeapSize > ((size_t)512U << 20)) {
            maxHeapSize = (size_t)512U << 20;
        }
#endif
    }
    if (maxHeapSize == 0U || maxHeapSize > memLimit) {
        maxHeapSize = memLimit;
    }
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
    if (maxHeapSize > HELIX_COMPRESSED_MAX_HEAP_BYTES) {
        if (explicitOverCompressedLimit) {
            GC_LOG_ERROR(
                "Helix GC: maxHeapSize (%zu MiB) exceeds %zu MiB compressed-"
                "reference limit (shift=%u); rebuild with %s"
                "withCompressedReferences(false) / GC_HELIX_COMPRESSED_REFS=0",
                maxHeapSize >> 20,
                (size_t)(HELIX_COMPRESSED_MAX_HEAP_BYTES >> 20),
                (unsigned)HELIX_COMPRESSED_SHIFT,
                (HELIX_COMPRESSED_SHIFT == 3U)
                    ? "withCompressedReferencesShift(4) or "
                    : "");
            _Exit(1);
        }
        maxHeapSize = HELIX_COMPRESSED_MAX_HEAP_BYTES;
    }
#endif
    size_t minHeapFloor =
        allowMicroRegions ? ((size_t)1U << 20) : HELIX_MIN_HEAP_SIZE;
    if (isNoMmu && store->maxPhysicalBytes > 0U &&
        store->maxPhysicalBytes < minHeapFloor * 2U) {
        minHeapFloor = (size_t)256U << 10;
    }
    if (maxHeapSize < minHeapFloor) {
        maxHeapSize = minHeapFloor;
    }
    if (minHeapSize < minHeapFloor) {
        minHeapSize = minHeapFloor;
    }
    if (minHeapSize > maxHeapSize) {
        minHeapSize = maxHeapSize;
    }

    // On bounded No-MMU physical SRAM arenas, clamp maxHeapSize to the arena
    // budget BEFORE selecting micro-region granularity, then refine against the
    // exact metadata headroom so the heap + all metadata tables fit cleanly
    // inside `store->maxPhysicalBytes` with zero virtual overcommit.
    if (isNoMmu && store->maxPhysicalBytes > 0U &&
        maxHeapSize > store->maxPhysicalBytes) {
        maxHeapSize = store->maxPhysicalBytes;
        if (minHeapSize > maxHeapSize) {
            minHeapSize = maxHeapSize;
        }
    }

    size_t configuredRegionSize = Parse_Env_Or_Default(
        "GC_HELIX_REGION_SIZE", GC_CONFIG_REGION_SIZE_OR(0));
    uint32_t regionShift = HelixPolicy_ChooseRegionShiftEx(
        minHeapSize, maxHeapSize, configuredRegionSize, allowMicroRegions);
    size_t regionSize = (size_t)1 << regionShift;

    if (isNoMmu && store->maxPhysicalBytes > 0U) {
        size_t arenaMaxHeap = HelixBackingStore_RecommendedHeapBytesForArena(
            store->maxPhysicalBytes, regionSize);
        if (configuredRegionSize == 0U && allowMicroRegions) {
            if (arenaMaxHeap > 0U && maxHeapSize > arenaMaxHeap) {
                uint32_t refinedShift = HelixPolicy_ChooseRegionShiftEx(
                    arenaMaxHeap, arenaMaxHeap, 0U, true);
                if (refinedShift < regionShift) {
                    regionShift = refinedShift;
                    regionSize = (size_t)1 << regionShift;
                    arenaMaxHeap =
                        HelixBackingStore_RecommendedHeapBytesForArena(
                            store->maxPhysicalBytes, regionSize);
                }
            }
            while (arenaMaxHeap < 4U * regionSize &&
                   regionShift > HELIX_MICRO_REGION_SHIFT) {
                regionShift--;
                regionSize = (size_t)1 << regionShift;
                arenaMaxHeap = HelixBackingStore_RecommendedHeapBytesForArena(
                    store->maxPhysicalBytes, regionSize);
            }
        }
        if (arenaMaxHeap < 4U * regionSize) {
            GC_LOG_ERROR("Helix GC: No-MMU arena (%zu bytes) is too small for "
                         "4 x %zu-byte regions + metadata",
                         store->maxPhysicalBytes, regionSize);
            _Exit(1);
        }
        if (maxHeapSize > arenaMaxHeap) {
            maxHeapSize = arenaMaxHeap;
        }
    }

    // Align sizes to whole regions.
    maxHeapSize = (maxHeapSize / regionSize) * regionSize;
    if (maxHeapSize < 4 * regionSize) {
        maxHeapSize = 4 * regionSize;
    }
    if (isNoMmu) {
        minHeapSize = maxHeapSize;
    } else {
        minHeapSize =
            ((minHeapSize + regionSize - 1) / regionSize) * regionSize;
        if (minHeapSize < 4 * regionSize) {
            minHeapSize = 4 * regionSize;
        }
        if (minHeapSize > maxHeapSize) {
            minHeapSize = maxHeapSize;
        }
    }

    uint32_t maxRegions = (uint32_t)(maxHeapSize >> regionShift);
    uint32_t initRegions = (uint32_t)(minHeapSize >> regionShift);
    size_t granuleCount = maxHeapSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t cardCount = maxHeapSize >> HELIX_CARD_SHIFT;
    size_t spanCount = maxHeapSize >> HELIX_SPAN_SHIFT;

    heap->regionShift = regionShift;
    heap->regionSize = regionSize;
    // Scale TLAB bounds cleanly across micro-region embedded heaps
    // (16-64 KB regions -> 4K..16K), ultra-small heaps (4-16 MB -> 8K..16K),
    // and large multi-core Pekko/http4s server heaps (> 32 MB -> 16K..256K).
    if (regionSize <= ((size_t)64U << 10)) {
        size_t qReg = regionSize >> 2;
        if (qReg < HELIX_TLAB_MICRO_MIN_REFILL) {
            qReg = HELIX_TLAB_MICRO_MIN_REFILL;
        }
        heap->tlabMinRefillSize = HELIX_TLAB_MICRO_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_MICRO_MIN_REFILL;
        heap->tlabMaxRefillSize =
            qReg < HELIX_TLAB_MIN_REFILL ? qReg : HELIX_TLAB_MIN_REFILL;
        heap->leafTlabMaxRefillSize = heap->tlabMaxRefillSize;
    } else if (maxHeapSize <= ((size_t)16U << 20)) {
        heap->tlabMinRefillSize = HELIX_TLAB_EMBEDDED_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_EMBEDDED_MIN_REFILL;
        heap->tlabMaxRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->leafTlabMaxRefillSize = heap->tlabMaxRefillSize;
    } else if (maxHeapSize <= ((size_t)32U << 20)) {
        heap->tlabMinRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->tlabMaxRefillSize = ((size_t)32U << 10);
        heap->leafTlabMaxRefillSize = heap->tlabMaxRefillSize;
    } else {
        heap->tlabMinRefillSize = HELIX_TLAB_MIN_REFILL;
        heap->tlabRefillSize = HELIX_TLAB_MAX_REFILL;
        size_t maxByHeap = (maxHeapSize > ((size_t)512U << 20))
                               ? HELIX_TLAB_SERVER_MAX_REFILL
                               : ((size_t)128U << 10);
        size_t maxByRegion = regionSize >> 3; // <= 12.5% of regionSize
        if (maxByRegion < HELIX_TLAB_MIN_REFILL) {
            maxByRegion = HELIX_TLAB_MIN_REFILL;
        }
        // Keep non-leaf TLAB spans <= 32 KiB (L1d-resident) so conservative
        // `HelixHeap_FindObjectContaining` walks on 1 MiB..128 MiB regions stay
        // O(<= 32 KiB) (~15 us) instead of scanning 128-256 KiB of dead objects
        // per stack root, while `YOUNG_LEAF` (`>= 512 B`, per-object exact
        // `allocBitmap` bits) retains full 128-256 KiB server refill scaling.
        size_t nonLeafCap = ((size_t)32U << 10);
        heap->tlabMaxRefillSize =
            nonLeafCap < maxByRegion ? nonLeafCap : maxByRegion;
        heap->leafTlabMaxRefillSize =
            maxByHeap < maxByRegion ? maxByHeap : maxByRegion;
    }
    if (heap->tlabMinRefillSize > regionSize) {
        heap->tlabMinRefillSize = regionSize;
    }
    if (heap->tlabRefillSize > regionSize) {
        heap->tlabRefillSize = regionSize;
    }
    if (heap->tlabMaxRefillSize > regionSize) {
        heap->tlabMaxRefillSize = regionSize;
    }
    if (heap->tlabMaxRefillSize < heap->tlabMinRefillSize) {
        heap->tlabMaxRefillSize = heap->tlabMinRefillSize;
    }
    if (heap->leafTlabMaxRefillSize > regionSize) {
        heap->leafTlabMaxRefillSize = regionSize;
    }
    if (heap->leafTlabMaxRefillSize < heap->tlabMinRefillSize) {
        heap->leafTlabMaxRefillSize = heap->tlabMinRefillSize;
    }
    heap->maxRegions = maxRegions;
    heap->granuleCount = granuleCount;
    heap->cardCount = cardCount;
    heap->spanCount = spanCount;
    atomic_init(&heap->committedRegions, initRegions);
    heap->highWaterCommitted = initRegions;
    heap->heapMaxBytes = maxHeapSize;
    atomic_init(&heap->heapCommittedBytes, minHeapSize);
    heap->minHeapSize = minHeapSize;
    heap->maxHeapSize = maxHeapSize;

    // Configurable Helix occupancy and trigger ratios.
    heap->liveThreshold =
        parseDoubleEnv("GC_HELIX_LIVE_THRESHOLD", HELIX_DEFAULT_LIVE_THRESHOLD);
    heap->youngRatio =
        parseDoubleEnv("GC_HELIX_YOUNG_RATIO", HELIX_DEFAULT_YOUNG_RATIO);
    heap->oldTriggerRatio = parseDoubleEnv("GC_HELIX_OLD_TRIGGER_RATIO",
                                           HELIX_DEFAULT_OLD_TRIGGER_RATIO);
    heap->youngTriggerRatio = parseDoubleEnvWithFlag(
        "GC_HELIX_YOUNG_TRIGGER_RATIO", HELIX_DEFAULT_YOUNG_TRIGGER_RATIO,
        &heap->youngTriggerExplicit);
    double minYRatio = parseDoubleEnv("GC_HELIX_MIN_YOUNG_RATIO",
                                      HELIX_DEFAULT_MIN_YOUNG_RATIO);
    if (!(minYRatio >= 0.05))
        minYRatio = 0.05;
    if (!(minYRatio <= 0.80))
        minYRatio = 0.80;
    double maxYRatio = parseDoubleEnvWithFlag("GC_HELIX_MAX_YOUNG_RATIO",
                                              HELIX_DEFAULT_MAX_YOUNG_RATIO,
                                              &heap->maxYoungRatioExplicit);
    if (!(maxYRatio <= 0.85))
        maxYRatio = 0.85;
    if (!(maxYRatio >= minYRatio))
        maxYRatio = minYRatio;
    heap->minYoungRatio = minYRatio;
    heap->maxYoungRatio = maxYRatio;
    double periodicSec = parseDoubleEnv("GC_HELIX_PERIODIC_GC_SEC", 0.0);
    uint64_t periodicNs = 0ULL;
    if (periodicSec > 0.0) {
        if (periodicSec > 86400.0) {
            periodicSec = 86400.0;
        }
        periodicNs = (uint64_t)(periodicSec * 1e9);
        if (periodicNs < HELIX_PERIODIC_GC_MIN_NS) {
            periodicNs = HELIX_PERIODIC_GC_MIN_NS;
        } else if (periodicNs > HELIX_PERIODIC_GC_MAX_NS) {
            periodicNs = HELIX_PERIODIC_GC_MAX_NS;
        }
    }
    atomic_init(&heap->periodicGcIntervalNs, periodicNs);
    atomic_init(&heap->lastAnyGcEndNs, Time_current_nanos());
    atomic_init(&heap->periodicGcRunning, false);
    atomic_init(&heap->periodicCleanAllocFingerprint, 0ULL);
    atomic_init(&heap->periodicIdleClean, false);
    atomic_init(&heap->periodicGcIdleSkipped, 0ULL);
    atomic_init(&heap->redlineReliefAllocFingerprint, 0ULL);
    atomic_init(&heap->redlineReliefLatched, false);
    uint64_t defaultMaxAllocStallMs =
        (uint64_t)GC_CONFIG_MAX_ALLOC_STALL_MS_OR(0ULL);
    uint64_t cfgMaxAllocStallMs = helix_parseUint64EnvOrDefault(
        "GC_HELIX_MAX_ALLOC_STALL_MS", defaultMaxAllocStallMs);
    uint64_t initMaxAllocStallNs = 0ULL;
    if (cfgMaxAllocStallMs > 0ULL) {
        uint64_t clampedMs = cfgMaxAllocStallMs;
        const uint64_t maxSafeMs = HELIX_ALLOC_CTX_DEADLINE_MASK / 1000000ULL;
        if (clampedMs > maxSafeMs) {
            clampedMs = maxSafeMs;
        }
        initMaxAllocStallNs = clampedMs * 1000000ULL;
    }
    atomic_init(&heap->maxAllocStallNs, initMaxAllocStallNs);
    heap->maxGroups = (uint32_t)Parse_Env_Or_Default_Long("GC_HELIX_MAX_GROUPS",
                                                          HELIX_MAX_GROUPS);
    if (heap->maxGroups == 0 || heap->maxGroups > HELIX_MAX_GROUPS) {
        heap->maxGroups = HELIX_MAX_GROUPS;
    }
    long defaultMaxAge = (maxHeapSize > ((size_t)32U << 20))
                             ? (long)HELIX_MAX_PROMOTION_AGE
                             : (long)HELIX_PROMOTION_AGE;
    long cfgMaxAge =
        Parse_Env_Or_Default_Long("GC_HELIX_MAX_TENURING_AGE", defaultMaxAge);
    if (cfgMaxAge < (long)HELIX_MIN_PROMOTION_AGE)
        cfgMaxAge = (long)HELIX_MIN_PROMOTION_AGE;
    if (cfgMaxAge > (long)HELIX_MAX_PROMOTION_AGE)
        cfgMaxAge = (long)HELIX_MAX_PROMOTION_AGE;
    heap->maxPromotionAge = (uint8_t)cfgMaxAge;
    uint8_t initThresh = (heap->maxPromotionAge < (uint8_t)HELIX_PROMOTION_AGE)
                             ? heap->maxPromotionAge
                             : (uint8_t)HELIX_PROMOTION_AGE;
    atomic_init(&heap->tenuringThreshold, initThresh);

    // PR #5792: Capture GC_NPROCS env override (and Linux startup CPU affinity)
    // without calling sysconf(_SC_NPROCESSORS_ONLN) or spawning GC pthreads
    // during process startup.
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#ifdef __linux__
    helix_saveStartupAffinity();
#endif
    int64_t envThreads =
        (int64_t)Parse_Env_Or_Default_Long("GC_HELIX_THREADS", 0);
    int64_t envNprocs = (int64_t)Parse_Env_Or_Default_Long("GC_NPROCS", 0);
    if (envThreads < 0) {
        envThreads = 0;
    } else if (envThreads > (int64_t)HELIX_MAX_GC_THREADS) {
        envThreads = (int64_t)HELIX_MAX_GC_THREADS;
    }
    if (envNprocs < 0) {
        envNprocs = 0;
    } else if (envNprocs > (int64_t)HELIX_MAX_GC_THREADS) {
        envNprocs = (int64_t)HELIX_MAX_GC_THREADS;
    }
    // Treat `GC_NPROCS <= 2` (without explicit `GC_HELIX_THREADS`) as a
    // low-core processor cap so 2-vCPU emulation uses the adaptive 1-worker
    // budget instead of forcing 2 normal threads; preserve `GC_NPROCS > 2`
    // as an explicit thread override for multi-worker tests.
    if (envThreads == 0 && envNprocs > 2) {
        envThreads = envNprocs;
    }
    heap->envGcThreads = (int)envThreads;
    heap->envNprocsCap = (int)envNprocs;
    atomic_init(&heap->resolvedNprocs, 1);
    atomic_init(&heap->normalGcThreads, 1);
    atomic_init(&heap->chasingGcThreads, 1);
    atomic_init(&heap->perfCoreCount, 1);
    heap->hostPerfCoreCount = 1;
    heap->platform =
        isNoMmu
            ? HelixPlatform_StrategyForKind(HELIX_PLATFORM_EMBEDDED_HANDHELD)
            : HelixPlatform_CurrentStrategy();
#ifdef SCALANATIVE_GC_CONFIG_POWER_MODE
    int compilePowerMode = SCALANATIVE_GC_CONFIG_POWER_MODE;
#else
    int compilePowerMode = HELIX_POWER_MODE_AUTO;
#endif
    heap->powerMode = (uint8_t)HelixPlatform_ResolvePowerModeFor(
        heap->platform, getenv("GC_HELIX_POWER_MODE"), compilePowerMode);
    atomic_init(&heap->ecoInteractiveUntilNs, 0ULL);
    atomic_init(&heap->lastFrameHintNs, 0ULL);
    atomic_init(&heap->frameLoopActiveUntilNs, 0ULL);
    atomic_init(&heap->frameHintCount, 0ULL);
    atomic_init(&heap->frameHintAssistSlices, 0ULL);
    if (isNoMmu) {
        heap->envGcThreads = 1;
        heap->envNprocsCap = 1;
        atomic_init(&heap->threadCountsResolved, true);
        atomic_init(&heap->bgInitState, HELIX_BG_FAILED);
        atomic_init(&heap->oldBgInitState, HELIX_BG_FAILED);
    } else {
        atomic_init(&heap->threadCountsResolved, false);
        atomic_init(&heap->bgInitState, HELIX_BG_UNINIT);
        atomic_init(&heap->oldBgInitState, HELIX_BG_UNINIT);
    }
#else
    // Single-threaded build (`SN_ThreadLocal` is non-TLS global storage): run
    // all GC work inline on the single thread with zero background pthreads.
    heap->envGcThreads = 1;
    heap->envNprocsCap = 1;
    atomic_init(&heap->resolvedNprocs, 1);
    atomic_init(&heap->normalGcThreads, 1);
    atomic_init(&heap->chasingGcThreads, 1);
    atomic_init(&heap->perfCoreCount, 1);
    heap->hostPerfCoreCount = 1;
    heap->platform = HelixPlatform_CurrentStrategy();
#ifdef SCALANATIVE_GC_CONFIG_POWER_MODE
    int compilePowerMode = SCALANATIVE_GC_CONFIG_POWER_MODE;
#else
    int compilePowerMode = HELIX_POWER_MODE_AUTO;
#endif
    heap->powerMode = (uint8_t)HelixPlatform_ResolvePowerModeFor(
        heap->platform, getenv("GC_HELIX_POWER_MODE"), compilePowerMode);
    atomic_init(&heap->ecoInteractiveUntilNs, 0ULL);
    atomic_init(&heap->lastFrameHintNs, 0ULL);
    atomic_init(&heap->frameLoopActiveUntilNs, 0ULL);
    atomic_init(&heap->frameHintCount, 0ULL);
    atomic_init(&heap->frameHintAssistSlices, 0ULL);
    atomic_init(&heap->threadCountsResolved, true);
    atomic_init(&heap->bgInitState, HELIX_BG_FAILED);
    atomic_init(&heap->oldBgInitState, HELIX_BG_FAILED);
#endif

    // THP alignment & Linux sync-defrag guard:
    // Only hint 2 MiB Transparent Huge Pages on large Linux heaps (>= 64 MB)
    // with >= 2 MiB regions so heap regions align to whole hugepages (zero
    // partial split on MADV_DONTNEED) and dense >= 2 MiB metadata tables align
    // to 2 MiB for dTLB locality, while small/embedded heaps never suffer 2 MiB
    // THP RSS inflation.
    // PITFALL: On standard Linux distros whose
    // `/sys/kernel/mm/transparent_hugepage/defrag` is `[madvise]`, `[always]`,
    // or `[defer+madvise]`, advising `MADV_HUGEPAGE` causes the kernel to run
    // synchronous direct memory compaction inside the faulting mutator's
    // `Managed` page-fault handler, stalling single-thread TTSP for 6-15 ms and
    // slowing cold multi-GB evacuation 4x+. In auto mode
    // (`GC_HELIX_THP` unset), skip `MADV_HUGEPAGE` when `defrag` is synchronous
    // while still honoring explicit `GC_HELIX_THP=1` and auto-enabling on
    // non-blocking `[defer]` / `[never]` kernels.
    const char *thpRaw = getenv("GC_HELIX_THP");
    bool thpExplicit = (thpRaw != NULL && thpRaw[0] != '\0');
    long thpEnv = Parse_Env_Or_Default_Long("GC_HELIX_THP", 1L);
    heap->thpExplicitOff = (thpExplicit && thpEnv == 0L);
#if defined(__linux__) && defined(MADV_HUGEPAGE) &&                            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (!thpExplicit && thpEnv != 0L && helixProbeLinuxThpDefragIsSync()) {
        GC_LOG_DEBUG("Helix GC: auto-disabling MADV_HUGEPAGE because Linux "
                     "THP defrag mode is synchronous (set GC_HELIX_THP=1 to "
                     "force)");
        thpEnv = 0L;
    }
#endif
    heap->thpEnabled =
        !isNoMmu && HelixHeap_ShouldEnableThp(maxHeapSize, regionSize, thpEnv);
    heap->thpCoalesceEnabled =
        !isNoMmu && HelixHeap_ShouldEnableSubRegionThpCoalesce(
                        maxHeapSize, regionSize, thpEnv);

    // Reserve main heap virtual/physical address space via pluggable backing
    // store. When sub-2 MiB Linux THP coalescing OR background OLD
    // `MADV_COLLAPSE` may run (`!thpExplicitOff && maxHeapSize >= 64 MiB`),
    // align `heapBase` to 2 MiB so every `(startId & (stride - 1)) == 0` block
    // lands on a true 2 MiB PMD boundary under ASLR.
    bool alignForSub2MThp =
        !isNoMmu && regionSize < HELIX_THP_PAGE_SIZE &&
        (heap->thpCoalesceEnabled ||
         (!heap->thpExplicitOff && maxHeapSize >= (64ULL * 1024ULL * 1024ULL)));
    size_t heapAlign = alignForSub2MThp ? HELIX_THP_PAGE_SIZE : regionSize;
    atomic_init(&heap->freeMuzzyRegionCount, 0U);
    atomic_init(&heap->freeCleanRegionCount, 0U);
    for (uint32_t c = 0U; c < (uint32_t)HELIX_BACKING_CAT_COUNT; c++) {
        atomic_init(&heap->backingCategoryBytes[c], 0ULL);
    }

    atomic_init(&heap->numaLocalRegionPops, 0ULL);
    atomic_init(&heap->numaFallbackRegionPops, 0ULL);
    atomic_init(&heap->numaMbindCalls, 0ULL);
    helixInitNumaTopology(heap, store, regionSize);

    heap->heapBase = (uintptr_t)helixReserveBackingOrExit(
        heap, maxHeapSize, heapAlign, "helix-heap", heap->thpEnabled,
        HELIX_BACKING_HEAP, HELIX_BACKING_CAT_HEAP_DATA);
    if (store->commit != NULL &&
        !store->commit(store->ctx, (void *)heap->heapBase, minHeapSize)) {
        GC_LOG_ERROR("Helix GC: failed to commit initial heap");
        _Exit(1);
    }
    heap->numaBoundHighWater = initRegions;
    helixNumaBindRegionSpan(heap, 0U, initRegions);

    // Allocate region descriptors (demand-zeroed; only [0..initRegions) are
    // touched at startup) and mutator fast-path barrier/lookup tables.
    // Auxiliary GC-only tables (cardSnapshot, oldDeltaCards, liveBitmap, CRDT,
    // and 16 groupRSets) are deferred until Young/Old GC actually runs.
    // Sparse/small control tables (`regions`, `csetTable`, `pinBitmap`) stay
    // 4 KiB-aligned (`allowThp = false`) so sparse pinning never faults 2 MiB
    // hugepages; dense hot-scanned tables (`cardTable`, `allocBitmap`, and
    // lazy Mark/CRDT/Card tables) opt into 2 MiB THP when >= 2 MiB.
    heap->regions = (HelixRegion *)reserveMetadataOrExit(
        heap, (size_t)maxRegions * sizeof(HelixRegion), "helix-regions", false,
        HELIX_BACKING_CORE_META, HELIX_BACKING_CAT_REGION_TABLE);
    heap->csetTable = (uint8_t *)reserveMetadataOrExit(
        heap, maxRegions, "helix-cset", false, HELIX_BACKING_CORE_META,
        HELIX_BACKING_CAT_REGION_TABLE);
    heap->cardTable = (uint8_t *)reserveMetadataOrExit(
        heap, cardCount, "helix-card-table", true, HELIX_BACKING_CORE_META,
        HELIX_BACKING_CAT_CARD_TABLES);
    heap->cardBackingInit = heap->cardTable;

    size_t objBitmapBytes = HelixBitmap_RequiredBytes(granuleCount);
    void *allocBmMem = reserveMetadataOrExit(
        heap, objBitmapBytes, "helix-alloc-bitmap", true,
        HELIX_BACKING_CORE_META, HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS);
    void *pinBmMem = reserveMetadataOrExit(
        heap, objBitmapBytes, "helix-pin-bitmap", false,
        HELIX_BACKING_CORE_META, HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS);
    HelixBitmap_Init(&heap->allocBitmap, allocBmMem, granuleCount);
    HelixBitmap_Init(&heap->pinBitmap, pinBmMem, granuleCount);
    atomic_init(&heap->crdtOverflowCards, 0ULL);
    atomic_init(&heap->lastOldCrdtActiveCards, 0ULL);
    atomic_init(&heap->lastOldCrdt12Cards, 0ULL);
    atomic_init(&heap->lastOldCrdtOverflowCards, 0ULL);

    commitCoreMetadataRange(heap, 0, initRegions);

    mutex_init(&heap->metadataLock);
    heap->metadataCommittedRegions = initRegions;
    atomic_init(&heap->youngMetadataReady, false);
    atomic_init(&heap->youngPermPinSeen, false);
    atomic_init(&heap->youngPinnedNonLeafSeen, false);
    atomic_init(&heap->youngLeafSegregationActive, false);
    atomic_init(&heap->youngPinProbeReady, false);
    heap->youngPinLiveBitmap.words = NULL;
    heap->youngPinnedRootWords = NULL;
    heap->youngPinnedRootCaptureActive = false;
    atomic_init(&heap->youngPinnedRootCount, 0U);
    atomic_init(&heap->youngPinnedRootCursor, 0U);
    atomic_init(&heap->youngPinnedRootOverflow, false);
    atomic_init(&heap->oldMetadataReady, false);
    atomic_init(&heap->groupRSetReadyMask, 0U);

    // Initialize locks and region free list for initially committed regions.
    mutex_init(&heap->regionLock);
    mutex_init(&heap->gcCycleLock);
    mutex_init(&heap->workerSpawnLock);
    mutex_init(&heap->taskDispatchLock);
    for (uint32_t d = 0; d < HELIX_EVAC_DOMAIN_COUNT; d++) {
        mutex_init(&heap->evacAbortLock[d]);
        atomic_init(&heap->evacAbortState[d], HELIX_EVAC_NORMAL);
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            atomic_init(&heap->evacCopierStripes[d][i].count, 0);
        }
    }
    atomic_init(&heap->fullStwPinGate, 0U);
    atomic_init(&heap->unmanagedEvacInFlight, 0U);
    atomic_init(&heap->specialPendingHead, NULL);
    atomic_init(&heap->specialDrainStatus, HELIX_SPECIAL_DRAIN_IDLE);
    helix_mutex_init(&heap->specialObjectsLock);
    heap->specialObjects = NULL;
    heap->specialObjectCount = 0;
    heap->specialObjectCap = 0;
    heap->specialObjectHash = NULL;
    heap->specialObjectHashCap = 0;
    heap->specialObjectHashTombstones = 0;
    heap->specialObjectHashSynced = 0;
    atomic_init(&heap->specialObjectHashNeedsRebuild, false);
    heap->specialOldPrefix = 0;
    heap->stwInitYoungSpecialOldPrefix = SIZE_MAX;
    atomic_init(&heap->specialObjectCountHint, 0U);
    atomic_init(&heap->hasCacheableTracerSpecials, false);
    memset(&heap->deferredRoots, 0, sizeof(heap->deferredRoots));
    atomic_init(&heap->specialMpscSubmissions, 0ULL);
    atomic_init(&heap->stwResumedSpecials, 0U);
    atomic_init(&heap->stwResumedOldPrefixSpecials, 0U);
    heap->forkPendingSpecialThreads = NULL;
    atomic_init(&heap->stwRootScanState, NULL);
    atomic_init(&heap->stwRescueState, NULL);
    atomic_init(&heap->lastStwSpecialYoungSkipped, 0ULL);
    atomic_init(&heap->lastStwSpecialOldGroupSkipped, 0ULL);
    atomic_init(&heap->lastOldFinalMarkVtSkipped, 0ULL);
    atomic_init(&heap->lastStwRootWorkers, 0U);
    atomic_init(&heap->lastOldInitMarkStwWorkers, 0U);
    atomic_init(&heap->lastStwJoinWaitNs, 0ULL);
    atomic_init(&heap->lastStwRootScanBytes, 0U);
    atomic_init(&heap->lastStwSpecialCount, 0U);
    atomic_init(&heap->lastStwMutatorCount, 0U);
    atomic_init(&heap->lastStwDiagStackBytes, 0ULL);
    atomic_init(&heap->lastStwDiagCustomBytes, 0ULL);
    atomic_init(&heap->lastStwDiagSpecialBytes, 0ULL);
    atomic_init(&heap->lastStwDiagDynBytes, 0ULL);
    atomic_init(&heap->lastStwDiagDynNs, 0ULL);
    mutex_init(&heap->customRoots.lock);
    atomic_flag_clear(&heap->weakSlotsLock);
    atomic_init(&heap->handlePrefetcher, NULL);
    atomic_init(&heap->slotPrefetcher, NULL);
    HelixCompressedRefs_InitStaticSpan(heap);

    heap->freeBitmapWords = (maxRegions + 63U) >> 6;
    heap->freeHotBitmap = (uint64_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(uint64_t));
    heap->freeMuzzyBitmap = (uint64_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(uint64_t));
    heap->freeColdBitmap = (uint64_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(uint64_t));
    heap->scannableRegionBitmap = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(_Atomic(uint64_t)));
    heap->youngRegionBitmap = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(_Atomic(uint64_t)));
    heap->oldRegionBitmap = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(_Atomic(uint64_t)));
    heap->rawPtrRegionBitmap = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(_Atomic(uint64_t)));
    heap->youngEagerLeafBitmap = (_Atomic(uint64_t) *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(_Atomic(uint64_t)));
    heap->stwYoungRootBitmap = (uint64_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeBitmapWords,
        sizeof(uint64_t));
    if (heap->freeHotBitmap == NULL || heap->freeMuzzyBitmap == NULL ||
        heap->freeColdBitmap == NULL || heap->scannableRegionBitmap == NULL ||
        heap->youngRegionBitmap == NULL || heap->oldRegionBitmap == NULL ||
        heap->rawPtrRegionBitmap == NULL ||
        heap->youngEagerLeafBitmap == NULL ||
        heap->stwYoungRootBitmap == NULL) {
        GC_LOG_ERROR("Helix GC: failed to allocate region bitmaps");
        _Exit(1);
    }
    for (uint32_t i = 0; i < initRegions; i++) {
        initRegionDescriptor(heap, i);
        helixFreeBitmapAddLocked(heap, i);
    }
    atomic_init(&heap->freeRegionCount, initRegions);
    atomic_init(&heap->youngRegionCount, 0);
    atomic_init(&heap->oldRegionCount, 0);
    atomic_init(&heap->humongousRegionCount, 0);
    atomic_init(&heap->youngEagerLeafRegionCount, 0);
    atomic_init(&heap->emergencyRegionId, UINT32_MAX);
    // Starts unavailable (`true`) until HelixHeap_RefillEmergencyReserve
    // installs a valid reserve region, maintaining the invariant
    // `(!emergencyClaimed) => (emergencyRegionId != UINT32_MAX)`.
    atomic_init(&heap->emergencyClaimed, true);
    HelixHotFreeMag_Init(&heap->hotFreeMag);
    HelixActivePool_Init(&heap->activeYoungPool);
    HelixActivePool_Init(&heap->activeYoungLeafPool);
    HelixActivePool_InitCopy(&heap->activeOldCopyPool);
    HelixActivePool_InitCopy(&heap->activeOldLeafCopyPool);
    HelixActivePool_InitCopy(&heap->activeSurvivorCopyPool);
    for (uint32_t a = 0; a < HELIX_MAX_PROMOTION_AGE; a++) {
        atomic_init(&heap->activeSurvivorByAge[a], UINT32_MAX);
    }
    HelixActivePool_InitPinned(&heap->activePinnedPool);
    HelixActivePool_InitRawPtr(&heap->activeRawPtrPool);
    helixRaiseActivePoolsToNumaFloor(heap, initRegions);
    HelixMediumPool_Init(&heap->activeMediumPool);
    HelixMediumPool_Init(&heap->activeMediumLeafPool);
    memset(heap->activeMediumLeafLastCursor, 0,
           sizeof(heap->activeMediumLeafLastCursor));
    heap->recycledGaps = NULL;
    heap->recycledGapCount = 0U;
    heap->recycledGapCapacity = 0U;
    atomic_init(&heap->recycledGapHint, 0U);
    atomic_init(&heap->recycledGapBytes, 0U);
    atomic_init(&heap->recycledGapMisses, 0U);

    atomic_init(&heap->phase, HELIX_PHASE_IDLE);
    atomic_init(&heap->youngGcActive, false);
    atomic_init(&heap->oldGcActive, false);
    atomic_init(&heap->oldMarkingActive, false);
    atomic_init(&heap->oldGroupEvacActive, false);
    atomic_init(&heap->oldGroupSnapYoungConsumed, false);
    atomic_init(&heap->oldGroupPhase43Started, false);
    atomic_init(&heap->explicitGcActive, false);
    heap->explicitGcStw = false;
    {
        const char *stwEnv = getenv("GC_HELIX_EXPLICIT_GC_STW");
        if (stwEnv != NULL &&
            (strcmp(stwEnv, "1") == 0 || strcmp(stwEnv, "true") == 0 ||
             strcmp(stwEnv, "TRUE") == 0)) {
            heap->explicitGcStw = true;
        }
    }
    atomic_init(&heap->youngGcBlocked, false);
    atomic_init(&heap->oldMarkPreemptible, false);
    atomic_init(&heap->oldMarkPreemptRequested, false);
    atomic_init(&heap->oldPhase4Preemptible, false);
    atomic_init(&heap->oldPhase4PreemptRequested, false);
    atomic_init(&heap->taskSlicePreempted, false);
    atomic_init(&heap->chasingMode, false);
    atomic_init(&heap->currentOldGroup, -1);
    atomic_init(&heap->youngGcCount, 0);
    atomic_init(&heap->oldGcCount, 0);
    atomic_init(&heap->fullGcCount, 0);
    atomic_init(&heap->consecutiveYoungSkips, 0U);
    atomic_init(&heap->consecutiveZeroReclaimOldGcs, 0U);
    atomic_init(&heap->consecutiveLowGainOldGcs, 0U);
    atomic_init(&heap->youngEagerLeafSurvPermille, 0U);
    atomic_init(&heap->youngEagerLeafBackoff, 0U);
    atomic_init(&heap->youngEagerLeafCooldownOldGcs, 0U);
    atomic_init(&heap->youngEagerLeafCooldownArmedNs, 0ULL);
    atomic_init(&heap->lastOldGcCountOnYoungSkip, UINT64_MAX);
    atomic_init(&heap->coRunYoungDuringOldMarkCount, 0);
    atomic_init(&heap->preemptYoungDuringOldPhase4Count, 0);
    atomic_init(&heap->oldGroupSnapYoungSkips, 0ULL);
    atomic_init(&heap->oldGroupSnapPrunedCards, 0ULL);
    atomic_init(&heap->coalescedDecaySyscallsSaved, 0ULL);
    atomic_init(&heap->decaySketchProtectedSkips, 0ULL);
    atomic_init(&heap->pacerCoalescedWakeups, 0ULL);
    atomic_init(&heap->idlePrezeroedRegions, 0ULL);
    atomic_init(&heap->idlePrezeroAborts, 0ULL);
    atomic_init(&heap->clockAlignedWaits, 0ULL);
    HelixFreqSketch_Init(&heap->decayChurnSketch, 0U);
    HelixDecayWheel_Init(&heap->decayWheel, NULL, 0U, helixMonotonicNowNs());
    HelixFreqSketch_Init(&heap->oldCardHotSketch, 0U);
    atomic_init(&heap->mediumSuperRegionAllocs, 0ULL);
    atomic_init(&heap->mediumSuperRegionsOpened, 0ULL);
    atomic_init(&heap->mediumSuperFallbackHumongous, 0ULL);
    atomic_init(&heap->youngEagerLeafReclaimedRegions, 0ULL);
    atomic_init(&heap->youngEagerLeafReclaimedSpans, 0ULL);
    atomic_init(&heap->stalledMutators, 0);
    atomic_init(&heap->allocStallCount, 0ULL);
    atomic_init(&heap->allocStallTotalNs, 0ULL);
    atomic_init(&heap->allocStallMaxNs, 0ULL);
    atomic_init(&heap->allocStallTotalCpuNs, 0ULL);
    atomic_init(&heap->allocStallYoungWaitNs, 0ULL);
    atomic_init(&heap->allocStallOldWaitNs, 0ULL);
    atomic_init(&heap->allocStallAssistNs, 0ULL);
    atomic_init(&heap->allocStallTimeoutCount, 0ULL);
    atomic_init(&heap->hasRecycledRegions, false);
    atomic_init(&heap->oldReclaimedEver, false);
    atomic_init(&heap->oldLiveBitmapValid, false);
    atomic_init(&heap->youngOldLiveValid, false);
    heap->diagYcAll =
        (Parse_Env_Or_Default_Long("GC_HELIX_DIAG_YC_ALL", 0L) > 0L);
    atomic_init(&heap->youngPromotedBytes, 0);
    atomic_init(&heap->youngEvacCopiedBytes, 0);
    atomic_init(&heap->totalPromotedBytes, 0ULL);
    atomic_init(&heap->weakRefsCollectedPending, false);
    atomic_init(&heap->clearSoftReferences, false);
    atomic_init(&heap->weakRefWakeEpoch, 1ULL);
    atomic_init(&heap->weakRefWaiters, 0U);
    helix_mutex_init(&heap->weakRefWakeLock);
    helix_cond_init(&heap->weakRefWakeCond);
    atomic_init(&heap->weakRefWakeShutdown, false);
    atomic_init(&heap->weakRefWakeUsers, HELIX_WEAK_WAKE_READY_BIT);
    atomic_init(&heap->oomHprofDumpTaken, false);

    HelixWorkQueue_Init(&heap->youngWorkQueue);
    HelixWorkQueue_Init(&heap->oldMarkQueue);
    HelixWorkQueue_Init(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Init(&heap->oldMarkRawYoungRoots);
    HelixWorkQueue_Init(&heap->satbQueue);
    HelixWorkQueue_Init(&heap->youngWeakRefQueue);
    HelixWorkQueue_Init(&heap->oldWeakRefQueue);
    HelixWorkQueue_Init(&heap->oldLvbCopyQueue);
    HelixArraySliceQueue_Init(&heap->oldMarkArraySliceQueue);
    HelixArraySliceQueue_Init(&heap->youngEvacArraySliceQueue);
    HelixFjPool_Init(&heap->fjPool);
    heap->youngWorkDeque = NULL;
    heap->oldMarkDeque = NULL;
    heap->oldSpanRing = NULL;
    HelixGroupPlan_Init(&heap->groupPlan);

    uint64_t initNowNs = Time_current_nanos();
    atomic_init(&heap->directOldAllocBytes, 0);
    atomic_init(&heap->lastDirectOldSampleNs, initNowNs);
    atomic_init(&heap->directOldBurstStartNs, 0ULL);
    atomic_init(&heap->promotionRateBps, 0);
    atomic_init(&heap->estimatedOldGcNs, 50000000ULL); // 50ms initial estimate
    atomic_init(&heap->lastOldGcEndNs, 0ULL);
    atomic_init(&heap->oldDecayDueNs, 0ULL);
    heap->lastYoungGcTimeNs = initNowNs;
    atomic_init(&heap->oldTriggerMinRegions, 0);
    atomic_init(&heap->youngAllocatedRegions, 0);
    atomic_init(&heap->lastYoungAllocatedRegions, 0);
    atomic_init(&heap->lastYoungPostRegions, 0U);
    atomic_init(&heap->youngBurstStartNs, 0ULL);
    atomic_init(&heap->youngSurvivalPermille, 800ULL);
    atomic_init(&heap->youngSurvivalPeakPermille, 800ULL);
    atomic_init(&heap->youngSurvRetentionPermille, 750ULL);
    atomic_init(&heap->youngSurvRetentionPeakPermille, 800ULL);
    atomic_init(&heap->youngAllocRateBps, 0ULL);
    atomic_init(&heap->estimatedYoungGcNs, 1000000ULL);
    atomic_init(&heap->maxRecentYoungGcNs, 1000000ULL);
    atomic_init(&heap->oldScanRateBps, (uint64_t)256ULL << 20);
    atomic_init(&heap->reclaimProgressEpoch, 0ULL);
    atomic_init(&heap->youngCleanLowSurvStreak, 0U);
    HelixPolicy_ClimberInit(&heap->youngClimber);
    atomic_init(&heap->youngClimberOffsetPermille, 0);
    HelixPolicy_TenuringAgeGuardInit(&heap->tenuringAgeGuard);
    atomic_init(&heap->lastYoungPinnedRegions, 0U);
    atomic_init(&heap->lastYoungEmptyRegions, 0U);
    atomic_init(&heap->lastFinalMarkPinnedRegions, 0U);
    atomic_init(&heap->permPinOldNewSinceMajorGc, 0U);
    atomic_init(&heap->externalMemoryBytes, 0ULL);
    atomic_init(&heap->externalMemoryBaselineBytes, 0ULL);
    atomic_init(&heap->externalMemoryReleaseEpoch, 0ULL);
    atomic_init(&heap->consecutiveZeroExtOldGcs, 0U);
    atomic_init(&heap->activeYoungToSpaceReserve, 0U);
    atomic_init(&heap->activeOldGroupToSpaceReserve, 0U);
    atomic_init(&heap->youngFallbackPromoted, false);
    atomic_init(&heap->youngAssistOpen, false);
    atomic_init(&heap->oldMarkAssistOpen, false);
    atomic_init(&heap->oldEvacAssistOpen, false);
    atomic_init(&heap->youngAssistInFlight, 0);
    atomic_init(&heap->oldMarkAssistInFlight, 0);
    atomic_init(&heap->oldEvacAssistInFlight, 0);
    atomic_init(&heap->assistWindowState, 0ULL);
    atomic_init(&heap->assistSliceCount, 0ULL);

    // Reserve 1 emergency region for recoverable OutOfMemoryError throwing.
    HelixStableRef_Init(&heap->stableRefs);
    HelixVerify_InitFromEnv(heap);
    if (heap == &helixHeap) {
        HelixAllocProfile_InitFromEnv();
    }
    HelixMemoryControl_InitFromEnv(heap);
    HelixHeap_RefillEmergencyReserve(heap);

    // Publish barrier fast-path globals only for the singleton process heap so
    // isolated test/scratch heaps never clobber live `&helixHeap` state.
    if (heap == &helixHeap) {
        HelixBarrier_Init(heap);
    }

    // Initialize worker & background coordinator synchronization primitives
    // without spawning pthreads until GC is first triggered (PR #5792).
    atomic_init(&heap->workerSpawnFailed, false);
    atomic_init(&heap->workerSpawnRetryAfterNs, 0ULL);
    heap->spawnedWorkerCount = 0;
    atomic_init(&heap->totalWorkerCount, 0);
    atomic_init(&heap->workersShutdown, false);
    helix_mutex_init(&heap->workerLock);
    helix_cond_init(&heap->workerWakeCond);
    helix_cond_init(&heap->workerDoneCond);
    heap->activeTask = HELIX_TASK_NONE;
    heap->taskEpoch = 0;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->runningWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    atomic_init(&heap->workerSignalEpoch, 0ULL);
    atomic_init(&heap->runningWorkersHint, 0);
    helix_mutex_init(&heap->oldMarkPauseLock);
    helix_cond_init(&heap->oldMarkPauseCond);
    atomic_init(&heap->oldMarkPauseRequested, false);
    heap->oldMarkActiveWorkers = 0;
    heap->oldMarkPausedWorkers = 0;
    atomic_init(&heap->oldMarkWorkingWorkers, 0);
    atomic_init(&heap->youngEvacWorkingWorkers, 0);
    heap->stwFinalMarkAllowTracer = false;
    heap->stwFinalMarkRecordCrdt = true;
    heap->stwOldLvbSingleChunk = NULL;
    atomic_init(&heap->stwOldLvbCursor, 0U);
    atomic_init(&heap->taskCursor, 0);
    atomic_init(&heap->oldPhase4Cursor, 0);
    atomic_init(&heap->oldPreclearCursor, 0);
    atomic_init(&heap->oldPreclearLimit, 0U);
    atomic_init(&heap->youngCardCursor, 0);
    atomic_init(&heap->lastYoungCycleCardsScanned, 0U);
    atomic_init(&heap->lastYoungCopiedBytes, 0ULL);
    atomic_init(&heap->youngMicroStwCooldown, 0U);
    atomic_init(&heap->youngMicroStwBailStreak, 0U);
    atomic_init(&heap->youngMicroStwCompletedCount, 0ULL);
    atomic_init(&heap->youngMicroStwBailoutCount, 0ULL);
    heap->youngCardLimit = 0;
    heap->youngEvacWorkUnits = 0U;
    atomic_init(&heap->taskHasHelpers, false);
    memset(heap->workerMetrics, 0, sizeof(heap->workerMetrics));
    for (int t = 0; t < HELIX_TASK_COUNT; t++) {
        atomic_init(&heap->taskSkewReports[t].lastWorkTotal, 0ULL);
        atomic_init(&heap->taskSkewReports[t].lastBytesTotal, 0ULL);
        atomic_init(&heap->taskSkewReports[t].lastStallSpins, 0ULL);
        atomic_init(&heap->taskSkewReports[t].lastWorkImbalancePermille, 1000U);
        atomic_init(&heap->taskSkewReports[t].lastBytesImbalancePermille,
                    1000U);
        atomic_init(&heap->taskSkewReports[t].lastWorkerCount, 0U);
    }
    heap->youngReclaimIds = (uint32_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, maxRegions, sizeof(uint32_t));
    heap->oldReclaimIds = (uint32_t *)HelixFootprint_Calloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, maxRegions, sizeof(uint32_t));
    heap->reclaimNext = (uint32_t *)HelixFootprint_Malloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, (size_t)maxRegions * sizeof(uint32_t));
    if (heap->youngReclaimIds == NULL || heap->oldReclaimIds == NULL ||
        heap->reclaimNext == NULL) {
        GC_LOG_ERROR("Helix GC: failed to allocate reclaim queue buffers");
        _Exit(1);
    }
    for (uint32_t i = 0U; i < maxRegions; i++) {
        heap->reclaimNext[i] = HELIX_RECLAIM_NOT_QUEUED;
    }
    heap->reclaimYoungHead = HELIX_RECLAIM_LIST_END;
    heap->reclaimOldHead = HELIX_RECLAIM_LIST_END;
    heap->reclaimYoungQueuedCount = 0U;
    heap->reclaimOldQueuedCount = 0U;
    atomic_init(&heap->reclaimStealsInFlight, 0U);
    atomic_init(&heap->reclaimDrainsInFlight, 0U);
    atomic_init(&heap->reclaimOnDemandSteals, 0ULL);
    atomic_init(&heap->reclaimStreamBatches, 0ULL);
    atomic_init(&heap->satbHandshakeEpoch, 0U);
    atomic_init(&heap->satbRaggedHandshakes, 0ULL);
    atomic_init(&heap->satbRaggedPreDrainsSaved, 0ULL);
    atomic_init(&heap->satbRaggedMutatorFlushes, 0ULL);
    atomic_init(&heap->satbRaggedMonotonicConverged, 0ULL);
    atomic_init(&heap->satbRaggedFallbacks, 0ULL);
    heap->activeReclaimIds = NULL;
    heap->activeReclaimCount = 0;
    heap->activeReclaimClearOld = false;

    heap->bgThreadStarted = false;
    heap->oldBgThreadStarted = false;
    atomic_init(&heap->bgShutdown, false);
    atomic_init(&heap->bgRequestYoung, false);
    atomic_init(&heap->bgRequestOld, false);
    atomic_init(&heap->bgYoungRunning, false);
    atomic_init(&heap->bgOldRunning, false);

    helix_mutex_init(&heap->bgLock);
    helix_cond_init(&heap->bgWakeCond);
    helix_cond_init(&heap->oldBgWakeCond);
    helix_cond_init(&heap->bgDoneCond);
    helix_mutex_lock(&heap->bgLock);
    HelixPacer_Init(&heap->idleDecayPacer,
                    (heap->powerMode == HELIX_POWER_MODE_ECO)
                        ? HELIX_PACER_ECO_TOLERANCE_NS
                        : HELIX_PACER_PERF_TOLERANCE_NS);
    helix_mutex_unlock(&heap->bgLock);

    heap->initialized = true;
    HelixFootprint_OnHeapInit();
    if (heap == &helixHeap) {
        HelixFootprint_ResetExitPrintLatch();
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#if !defined(_WIN32)
        atomic_store_explicit(&helixDiagOwnerPid, getpid(),
                              memory_order_release);
#endif
        if (!atomic_exchange_explicit(&helixDiagAtExitRegistered, true,
                                      memory_order_acq_rel)) {
            if (atexit(HelixHeap_FlushDiagnosticsOnExit) != 0) {
                atomic_store_explicit(&helixDiagAtExitRegistered, false,
                                      memory_order_release);
            }
        }
        atomic_store_explicit(&helixGlobalHeapExitReady, true,
                              memory_order_release);
#endif
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (UNLIKELY(
            atomic_load_explicit(&heap->stressMode, memory_order_relaxed) ==
            (uint8_t)HELIX_STRESS_UNIQUE_STACK)) {
        (void)HelixHeap_EnsureBgCoordinator(heap);
    }
#endif
    GC_LOG_INFO("Helix GC initialized: init=%zuMB max=%zuMB region=%zuKB "
                "regions=%u/%u (lazy workers)",
                minHeapSize / (1024 * 1024), maxHeapSize / (1024 * 1024),
                regionSize / 1024, initRegions, maxRegions);
}

NOINLINE void HelixHeap_FlushDiagnosticsOnExit(void) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#if !defined(_WIN32)
    pid_t ownerPid =
        atomic_load_explicit(&helixDiagOwnerPid, memory_order_acquire);
    if (ownerPid > 0 && getpid() != ownerPid) {
        return;
    }
#endif
    bool needFootprint =
        atomic_load_explicit(&helixGlobalHeapExitReady, memory_order_acquire) &&
        HelixFootprint_HasPendingExitPrint();
    bool needAlloc = HelixAllocProfile_HasPendingAutoDump();
    bool needPerfetto = HelixTrace_HasPendingAutoDump();
    if (!needFootprint && !needAlloc && !needPerfetto) {
        return;
    }
    // Transition a Managed mutator entering `atexit()` (for example via
    // `System.exit()` or an application shutdown hook calling `exit()` without
    // returning from `main()` to `scalanative_GC_shutdown()`) into Unmanaged
    // BEFORE acquiring diagnostic locks or performing file I/O so an active
    // background GC cycle cannot block waiting for a safepoint. Never free
    // diagnostic buffers here because daemon threads may still be alive during
    // `atexit()`. Emit Memory Footprint BEFORE AllocProfile so dump staging
    // buffers do not inflate `DIAGNOSTICS_PEAK`.
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && !HelixMutatorThread_IsAtSafepoint(self)) {
        HelixMutatorThread_SwitchState(self, GC_MutatorThreadState_Unmanaged);
    }
    if (needFootprint) {
        HelixFootprint_MaybePrintOnExit();
    }
    if (needAlloc) {
        HelixAllocProfile_FlushAutoOnExit();
    }
    if (needPerfetto) {
        HelixTrace_FlushAutoOnExit();
    }
#endif
}

HELIX_COLD void HelixHeap_Shutdown(HelixHeap *heap) {
    if (!heap->initialized)
        return;

    helix_mutex_lock(&heap->bgLock);
    atomic_store_explicit(&heap->bgShutdown, true, memory_order_release);
    HelixPacer_Cancel(&heap->idleDecayPacer);
    bool joinBg = heap->bgThreadStarted;
    bool joinOldBg = heap->oldBgThreadStarted;
    helix_cond_broadcast(&heap->bgWakeCond);
    helix_cond_broadcast(&heap->oldBgWakeCond);
    helix_cond_broadcast(&heap->bgDoneCond);
    helix_mutex_unlock(&heap->bgLock);
    if (joinBg) {
        helix_thread_join(heap->bgThread);
        heap->bgThreadStarted = false;
    }
    if (joinOldBg) {
        helix_thread_join(heap->oldBgThread);
        heap->oldBgThreadStarted = false;
    }
    atomic_store_explicit(&heap->bgInitState, HELIX_BG_UNINIT,
                          memory_order_release);
    atomic_store_explicit(&heap->oldBgInitState, HELIX_BG_UNINIT,
                          memory_order_release);

    mutex_lock(&heap->workerSpawnLock);
    helix_mutex_lock(&heap->workerLock);
    atomic_store_explicit(&heap->workersShutdown, true, memory_order_release);
    atomic_fetch_add_explicit(&heap->workerSignalEpoch, 1ULL,
                              memory_order_release);
    helix_cond_broadcast(&heap->workerWakeCond);
    helix_mutex_unlock(&heap->workerLock);
    int toJoin = heap->spawnedWorkerCount;
    heap->spawnedWorkerCount = 0;
    atomic_store_explicit(&heap->totalWorkerCount, 0, memory_order_release);
    mutex_unlock(&heap->workerSpawnLock);

    for (int i = 0; i < toJoin; i++) {
        helix_thread_join(heap->workerThreads[i]);
    }
    // Emit the optional exit memory footprint summary once background and
    // worker threads have quiesced, while all backing mappings and metadata
    // remain intact, then mark `initialized = false` (happens-after all
    // thread joins so readers like `HelixMemoryControl_PretouchStep` cannot
    // race on `heap->initialized`).
    if (heap == &helixHeap) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        atomic_store_explicit(&helixGlobalHeapExitReady, false,
                              memory_order_release);
#endif
        HelixFootprint_MaybePrintOnExit();
    }
    heap->initialized = false;
    // Close new weak-ref waiter/signaler entry FIRST, wake any parked
    // `@blocking` ReferenceRegistry waiter, and only destroy the condvar/mutex
    // once all in-flight users have exited `weakRefWakeLock`.
    atomic_fetch_and_explicit(&heap->weakRefWakeUsers,
                              HELIX_WEAK_WAKE_USERS_MASK, memory_order_acq_rel);
    helix_mutex_lock(&heap->weakRefWakeLock);
    atomic_store_explicit(&heap->weakRefWakeShutdown, true,
                          memory_order_release);
    helix_cond_broadcast(&heap->weakRefWakeCond);
    helix_mutex_unlock(&heap->weakRefWakeLock);
    bool weakWakeQuiesced = false;
    for (int spin = 0; spin < 2000; spin++) {
        if ((atomic_load_explicit(&heap->weakRefWakeUsers,
                                  memory_order_acquire) &
             HELIX_WEAK_WAKE_USERS_MASK) == 0U &&
            atomic_load_explicit(&heap->weakRefWaiters, memory_order_acquire) ==
                0U) {
            weakWakeQuiesced = true;
            break;
        }
        Helix_MicroYield();
    }

    // Release quarantined regions (restoring PROT_READ|PROT_WRITE) and drain
    // the lock-free hot free-region magazine before freeing region bitmaps or
    // unmapping heap storage.
    (void)HelixVerify_FlushQuarantine(heap);
    mutex_lock(&heap->regionLock);
    HelixHeap_DrainHotFreeMagLocked(heap);
    mutex_unlock(&heap->regionLock);
    HelixMemoryControl_Shutdown(heap);
    heap->reclaimingDeferredCount = 0U;
    heap->reclaimingTransientCount = 0U;
    atomic_store_explicit(&heap->reservedRefillInFlight, 0U,
                          memory_order_relaxed);
    helix_cond_destroy(&heap->bgDoneCond);
    helix_cond_destroy(&heap->oldBgWakeCond);
    helix_cond_destroy(&heap->bgWakeCond);
    helix_mutex_destroy(&heap->bgLock);
    helix_cond_destroy(&heap->workerDoneCond);
    helix_cond_destroy(&heap->workerWakeCond);
    helix_mutex_destroy(&heap->workerLock);
    helix_cond_destroy(&heap->oldMarkPauseCond);
    helix_mutex_destroy(&heap->oldMarkPauseLock);
    if (weakWakeQuiesced) {
        helix_cond_destroy(&heap->weakRefWakeCond);
        helix_mutex_destroy(&heap->weakRefWakeLock);
    }
    HelixGroupPlan_Destroy(&heap->groupPlan);
    HelixWorkQueue_Destroy(&heap->youngWorkQueue);
    HelixWorkQueue_Destroy(&heap->oldMarkQueue);
    HelixWorkQueue_Destroy(&heap->oldMarkYoungQueue);
    HelixWorkQueue_Destroy(&heap->oldMarkRawYoungRoots);
    HelixDeferredRoots_Release(heap);
    HelixWorkQueue_Destroy(&heap->satbQueue);
    HelixWorkQueue_Destroy(&heap->youngWeakRefQueue);
    HelixWorkQueue_Destroy(&heap->oldWeakRefQueue);
    HelixWorkQueue_Destroy(&heap->oldLvbCopyQueue);
    HelixArraySliceQueue_Destroy(&heap->oldMarkArraySliceQueue);
    HelixArraySliceQueue_Destroy(&heap->youngEvacArraySliceQueue);
    HelixChunkDequePool_Destroy(heap->youngWorkDeque);
    HelixChunkDequePool_Destroy(heap->oldMarkDeque);
    if (heap->oldSpanRingFromBacking) {
        helixSpanRingPoolReleaseOverflowChunks(heap->oldSpanRing);
    } else {
        HelixSpanRingPool_Destroy(heap->oldSpanRing);
    }
    heap->youngWorkDeque = NULL;
    heap->oldMarkDeque = NULL;
    heap->oldSpanRing = NULL;
    heap->oldSpanRingFromBacking = false;
    HelixRootNode *rootNode = heap->customRoots.head;
    while (rootNode != NULL) {
        HelixRootNode *next = rootNode->next;
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, rootNode,
                            sizeof(HelixRootNode));
        rootNode = next;
    }
    heap->customRoots.head = NULL;
    HelixStableRef_Shutdown(&heap->stableRefs);
    size_t freeBmBytes = (size_t)heap->freeBitmapWords * sizeof(uint64_t);
    size_t atomicBmBytes =
        (size_t)heap->freeBitmapWords * sizeof(_Atomic(uint64_t));
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeHotBitmap,
                        freeBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeMuzzyBitmap,
                        freeBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->freeColdBitmap,
                        freeBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                        heap->scannableRegionBitmap, atomicBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                        heap->youngRegionBitmap, atomicBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->oldRegionBitmap,
                        atomicBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                        heap->rawPtrRegionBitmap, atomicBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                        heap->youngEagerLeafBitmap, atomicBmBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                        heap->stwYoungRootBitmap, freeBmBytes);
    heap->freeHotBitmap = NULL;
    heap->freeMuzzyBitmap = NULL;
    heap->freeColdBitmap = NULL;
    heap->scannableRegionBitmap = NULL;
    heap->youngRegionBitmap = NULL;
    heap->oldRegionBitmap = NULL;
    heap->rawPtrRegionBitmap = NULL;
    heap->youngEagerLeafBitmap = NULL;
    heap->stwYoungRootBitmap = NULL;
    atomic_store_explicit(&heap->youngEagerLeafRegionCount, 0U,
                          memory_order_relaxed);
    memset(heap->activeMediumLeafLastCursor, 0,
           sizeof(heap->activeMediumLeafLastCursor));
    atomic_store_explicit(&heap->freeMuzzyRegionCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->freeCleanRegionCount, 0U,
                          memory_order_relaxed);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->decayWheel.nodes,
                        (size_t)heap->decayWheel.capacity *
                            sizeof(HelixDecayNode));
    HelixDecayWheel_Init(&heap->decayWheel, NULL, 0U, 0ULL);
    atomic_store_explicit(&heap->pacerCoalescedWakeups, 0ULL,
                          memory_order_relaxed);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                        heap->specialObjectHash,
                        heap->specialObjectHashCap * sizeof(uint32_t));
    heap->specialObjectHash = NULL;
    heap->specialObjectHashCap = 0U;
    heap->specialObjectHashTombstones = 0U;
    heap->specialObjectHashSynced = 0U;
    atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, false,
                          memory_order_relaxed);
    heap->specialOldPrefix = 0U;
    {
        HelixSpecialChunk *pending = atomic_exchange_explicit(
            &heap->specialPendingHead, NULL, memory_order_relaxed);
        while (pending != NULL) {
            HelixSpecialChunk *next = pending->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, pending,
                                sizeof(HelixSpecialChunk));
            pending = next;
        }
        atomic_store_explicit(&heap->specialDrainStatus,
                              HELIX_SPECIAL_DRAIN_IDLE, memory_order_relaxed);
    }
    if (heap == &helixHeap) {
        HelixMutatorThreads_LockRead();
        HelixMutatorThreads_ForEach(t) {
            if (t->specialSpareChunk != NULL) {
                HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                                    t->specialSpareChunk,
                                    sizeof(HelixSpecialChunk));
                t->specialSpareChunk = NULL;
            }
            atomic_store_explicit(&t->satbHasPending, 0U, memory_order_relaxed);
            atomic_store_explicit(&t->satbAckEpoch, 0U, memory_order_relaxed);
        }
        HelixMutatorThreads_UnlockRead();
    }
    helix_mutex_destroy(&heap->specialObjectsLock);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->recycledGaps,
                        (size_t)heap->recycledGapCapacity *
                            sizeof(struct HelixRecycledGap));
    heap->recycledGaps = NULL;
    heap->recycledGapCount = 0U;
    heap->recycledGapCapacity = 0U;
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS,
                        heap->checkmarkInitRoots,
                        heap->checkmarkInitRootCap * sizeof(uintptr_t));
    heap->checkmarkInitRoots = NULL;
    heap->checkmarkInitRootCount = 0U;
    heap->checkmarkInitRootCap = 0U;
    HelixVerify_Shutdown(heap);
    if (heap == &helixHeap) {
        HelixAllocProfile_Shutdown();
        HelixTrace_Shutdown();
    }
    assert(atomic_load_explicit(&heap->reclaimStealsInFlight,
                                memory_order_acquire) == 0U);
    assert(atomic_load_explicit(&heap->reclaimDrainsInFlight,
                                memory_order_acquire) == 0U);
    size_t reclaimBytes = (size_t)heap->maxRegions * sizeof(uint32_t);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->youngReclaimIds,
                        reclaimBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->oldReclaimIds,
                        reclaimBytes);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->reclaimNext,
                        reclaimBytes);
    heap->youngReclaimIds = NULL;
    heap->oldReclaimIds = NULL;
    heap->reclaimNext = NULL;
    heap->reclaimYoungHead = HELIX_RECLAIM_LIST_END;
    heap->reclaimOldHead = HELIX_RECLAIM_LIST_END;
    heap->reclaimYoungQueuedCount = 0U;
    heap->reclaimOldQueuedCount = 0U;
    atomic_store_explicit(&heap->reclaimStealsInFlight, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->reclaimDrainsInFlight, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbHandshakeEpoch, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedHandshakes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedPreDrainsSaved, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedMutatorFlushes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedMonotonicConverged, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedFallbacks, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->totalPromotedBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicIdleClean, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicCleanAllocFingerprint, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicGcIdleSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->redlineReliefAllocFingerprint, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->redlineReliefLatched, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->crdtOverflowCards, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldCrdtActiveCards, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldCrdt12Cards, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldCrdtOverflowCards, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oomHprofDumpTaken, false,
                          memory_order_relaxed);
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->specialObjects,
                        heap->specialObjectCap * sizeof(HelixSpecialEntry));
    heap->specialObjects = NULL;
    heap->specialObjectCount = 0U;
    heap->specialObjectCap = 0U;
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->weakSlotRegions,
                        heap->weakSlotRegionCap * sizeof(HelixWeakSlotRegion));
    heap->weakSlotRegions = NULL;
    heap->weakSlotRegionCount = 0U;
    heap->weakSlotRegionCap = 0U;
    atomic_store_explicit(&heap->recycledGapHint, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapBytes, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapMisses, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->decaySketchProtectedSkips, 0ULL,
                          memory_order_relaxed);
    HelixFreqSketch_Reset(&heap->decayChurnSketch);
    HelixFreqSketch_Reset(&heap->oldCardHotSketch);
    HelixPolicy_ClimberInit(&heap->youngClimber);
    atomic_store_explicit(&heap->youngClimberOffsetPermille, 0,
                          memory_order_relaxed);
    HelixPolicy_TenuringAgeGuardInit(&heap->tenuringAgeGuard);
    HelixCompressedRefs_Shutdown(heap);

    // Clear lazy-metadata readiness flags with release ordering BEFORE
    // unmapping and nulling the backing pointers (defense-in-depth ordering).
    atomic_store_explicit(&heap->youngMetadataReady, false,
                          memory_order_release);
    atomic_store_explicit(&heap->youngPermPinSeen, false, memory_order_release);
    atomic_store_explicit(&heap->youngPinnedNonLeafSeen, false,
                          memory_order_release);
    atomic_store_explicit(&heap->youngLeafSegregationActive, false,
                          memory_order_release);
    atomic_store_explicit(&heap->youngPinProbeReady, false,
                          memory_order_release);
    if (heap->youngPinnedRootWords != NULL) {
        HelixFootprint_Free(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->youngPinnedRootWords,
            (size_t)HELIX_YOUNG_PINNED_ROOT_CAP * sizeof(uintptr_t));
        heap->youngPinnedRootWords = NULL;
    }
    heap->youngPinnedRootCaptureActive = false;
    atomic_store_explicit(&heap->youngPinnedRootCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngPinnedRootCursor, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngPinnedRootOverflow, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungCycleCardsScanned, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungCopiedBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwCooldown, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwBailStreak, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwCompletedCount, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwBailoutCount, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldMetadataReady, false, memory_order_release);
    atomic_store_explicit(&heap->groupRSetReadyMask, 0U, memory_order_release);

    // Unmap all reserved heap & metadata slices cleanly in reverse order via
    // the active backing store (essential for 32-bit VA hygiene across test
    // cycles and deterministic reclamation of No-MMU SRAM arenas).
    const HelixBackingStore *store = heap->backingStore;
    if (store != NULL && store->unmap != NULL) {
        for (uint32_t i = heap->backingMappingCount; i > 0U; i--) {
            HelixBackingMapping *rec = &heap->backingMappings[i - 1U];
            store->unmap(store->ctx, rec->alignedAddr, rec->size,
                         rec->rawHandle, rec->rawSize);
            rec->alignedAddr = NULL;
            rec->size = 0U;
            rec->rawHandle = NULL;
            rec->rawSize = 0U;
            rec->tag = NULL;
            rec->category = HELIX_BACKING_CAT_HEAP_DATA;
        }
    }
    for (uint32_t c = 0U; c < (uint32_t)HELIX_BACKING_CAT_COUNT; c++) {
        atomic_store_explicit(&heap->backingCategoryBytes[c], 0ULL,
                              memory_order_release);
    }
    heap->backingMappingCount = 0U;
    heap->backingStore = NULL;
    heap->heapBase = 0U;
    heap->regions = NULL;
    heap->csetTable = NULL;
    heap->cardTable = NULL;
    heap->cardSnapshot = NULL;
    heap->oldDeltaCards = NULL;
    heap->oldGroupDeltaSnap = NULL;
    heap->oldDeltaBundle.words = NULL;
    heap->oldGroupDeltaBundleSnap.words = NULL;
    heap->oldGroupDrainCards = NULL;
    heap->oldGroupCardSnapshot = NULL;
    heap->cardBackingInit = NULL;
    heap->cardBackingYoung = NULL;
    for (int ci = 0; ci < 4; ci++) {
        heap->cardBackingOld[ci] = NULL;
    }
    heap->oldPhase4YoungLimitOff = NULL;
    heap->spanQueueState = NULL;
    heap->allocBitmap.words = NULL;
    heap->pinBitmap.words = NULL;
    heap->youngPinLiveBitmap.words = NULL;
    heap->liveBitmap.words = NULL;
    heap->scannedBitmap.words = NULL;
    heap->crdt.entries = NULL;
    for (uint32_t g = 0U; g < HELIX_MAX_GROUPS; g++) {
        heap->groupRSets[g].words = NULL;
    }
    if (heap == &helixHeap) {
        memset(&scalanative_GC_helix_state, 0,
               sizeof(scalanative_GC_helix_state));
    }
    // Cross-platform deterministic leak guard: once all Helix heaps have shut
    // down, every heap-owned internal buffer and diagnostic buffer must be
    // released back to 0 bytes.
    uint32_t remainingHeaps = HelixFootprint_OnHeapShutdown();
    if (remainingHeaps == 0U) {
        assert(HelixFootprint_BucketCurrentBytes(
                   HELIX_FOOTPRINT_RUNTIME_BUFFERS) == 0ULL &&
               "HelixHeap_Shutdown leaked runtime buffer bytes");
        assert(HelixFootprint_BucketCurrentBytes(
                   HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == 0ULL &&
               "HelixHeap_Shutdown leaked diagnostic buffer bytes");
    }
}

HELIX_INTERNAL void
HelixHeap_ReadGlobalFootprintCore(HelixHeapFootprintCore *outCore) {
    memset(outCore, 0, sizeof(*outCore));
    HelixHeap *heap = &helixHeap;
    if (!heap->initialized) {
        return;
    }
    outCore->initialized = true;
    uint64_t regionBytes = (uint64_t)heap->regionSize;
    uint64_t reserved = (uint64_t)heap->maxHeapSize;
    uint64_t freeRegions = (uint64_t)atomic_load_explicit(
        &heap->freeRegionCount, memory_order_acquire);
    uint64_t muzzyRegions = (uint64_t)atomic_load_explicit(
        &heap->freeMuzzyRegionCount, memory_order_acquire);
    uint64_t cleanRegions = (uint64_t)atomic_load_explicit(
        &heap->freeCleanRegionCount, memory_order_acquire);
    uint64_t committed = (uint64_t)atomic_load_explicit(
        &heap->heapCommittedBytes, memory_order_acquire);
    if (committed > reserved) {
        reserved = committed;
    }
    uint64_t freeBytes = freeRegions * regionBytes;
    if (freeBytes > committed) {
        freeBytes = committed;
    }
    uint64_t muzzyBytes = muzzyRegions * regionBytes;
    if (muzzyBytes > freeBytes) {
        muzzyBytes = freeBytes;
    }
    uint64_t cleanBytes = cleanRegions * regionBytes;
    if (cleanBytes > (freeBytes - muzzyBytes)) {
        cleanBytes = freeBytes - muzzyBytes;
    }
    uint64_t dirtyBytes = freeBytes - muzzyBytes - cleanBytes;
    uint64_t usedBytes = committed - freeBytes;

    outCore->heapReservedBytes = reserved;
    outCore->heapCommittedBytes = committed;
    outCore->heapUsedBytes = usedBytes;
    outCore->heapFreeDirtyBytes = dirtyBytes;
    outCore->heapFreeMuzzyBytes = muzzyBytes;
    outCore->heapFreeCleanBytes = cleanBytes;
    for (uint32_t c = 0U; c < (uint32_t)HELIX_BACKING_CAT_COUNT; c++) {
        outCore->metaBytes[c] = atomic_load_explicit(
            &heap->backingCategoryBytes[c], memory_order_acquire);
    }
}

HELIX_COLD void HelixHeap_AfterForkChild(HelixHeap *heap) {
    // Only the fork-calling mutator thread survives in the child process;
    // reset all locks and mark background coordinator & workers unspawned so
    // any subsequent GC in the child spawns fresh threads cleanly.
    mutex_init(&heap->metadataLock);
    mutex_init(&heap->regionLock);
    HelixMediumPool_AfterForkChild(&heap->activeMediumPool);
    HelixMediumPool_AfterForkChild(&heap->activeMediumLeafPool);
    mutex_init(&heap->gcCycleLock);
    mutex_init(&heap->workerSpawnLock);
    mutex_init(&heap->taskDispatchLock);
    for (uint32_t d = 0; d < HELIX_EVAC_DOMAIN_COUNT; d++) {
        mutex_init(&heap->evacAbortLock[d]);
        atomic_store_explicit(&heap->evacAbortState[d], HELIX_EVAC_NORMAL,
                              memory_order_relaxed);
        for (uint32_t i = 0; i < HELIX_EVAC_COPIER_STRIPES; i++) {
            atomic_store_explicit(&heap->evacCopierStripes[d][i].count, 0,
                                  memory_order_relaxed);
        }
    }
    atomic_store_explicit(&heap->fullStwPinGate, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->unmanagedEvacInFlight, 0U,
                          memory_order_relaxed);
    helix_mutex_init(&heap->specialObjectsLock);
    // Preserve any parent chunks still queued on `specialPendingHead` without
    // calling free() in the async-signal-safe fork child; reset drain-owner
    // state to IDLE because no parent worker thread survives fork().
    atomic_store_explicit(&heap->specialDrainStatus, HELIX_SPECIAL_DRAIN_IDLE,
                          memory_order_relaxed);
    HelixHeap_ResetSpecialYoungCleanHandlesLocked(heap);
    heap->specialOldPrefix = 0;
    heap->stwInitYoungSpecialOldPrefix = SIZE_MAX;
    atomic_store_explicit(&heap->specialObjectCountHint,
                          heap->specialObjectCount, memory_order_relaxed);
    atomic_store_explicit(
        &heap->hasCacheableTracerSpecials,
        atomic_load_explicit(&heap->objectTracer, memory_order_relaxed) != NULL,
        memory_order_relaxed);
    heap->specialObjectHashSynced = SIZE_MAX;
    atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, true,
                          memory_order_release);
    atomic_store_explicit(&heap->stwResumedSpecials, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->stwResumedOldPrefixSpecials, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->stwRootScanState, NULL, memory_order_relaxed);
    atomic_store_explicit(&heap->stwRescueState, NULL, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwSpecialYoungSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwSpecialOldGroupSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldFinalMarkVtSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwRootWorkers, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldInitMarkStwWorkers, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwJoinWaitNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwSpecialCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwMutatorCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwDiagStackBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwDiagCustomBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwDiagSpecialBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwDiagDynBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwDiagDynNs, 0ULL, memory_order_relaxed);
    // Discard parent's Init-Old-Mark checkmark snapshot and unique-stack stress
    // table without calling free() in the async-signal-safe fork child.
    heap->checkmarkInitRoots = NULL;
    heap->checkmarkInitRootCount = 0U;
    heap->checkmarkInitRootCap = 0U;
    atomic_store_explicit(&heap->stressMode, (uint8_t)HELIX_STRESS_NONE,
                          memory_order_release);
    atomic_store_explicit(&heap->stressUniqueTable, 0U, memory_order_release);
    atomic_store_explicit(&heap->stressUniqueOccupied, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->stressUniqueTriggers, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->stressUniqueSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungPinnedRegions, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungEmptyRegions, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastFinalMarkPinnedRegions, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->permPinOldNewSinceMajorGc, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->consecutiveZeroExtOldGcs, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungAllocatedRegions,
                          atomic_load_explicit(&heap->youngAllocatedRegions,
                                               memory_order_relaxed),
                          memory_order_relaxed);
    atomic_store_explicit(
        &heap->lastYoungPostRegions,
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed),
        memory_order_relaxed);
    atomic_store_explicit(&heap->youngBurstStartNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->youngCleanLowSurvStreak, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngFallbackPromoted, false,
                          memory_order_relaxed);
    uint64_t forkNowNs = Time_current_nanos();
    atomic_store_explicit(&heap->lastAnyGcEndNs, forkNowNs,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldGcEndNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->oldDecayDueNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->directOldAllocBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastDirectOldSampleNs, forkNowNs,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->directOldBurstStartNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->ecoInteractiveUntilNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastFrameHintNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->frameLoopActiveUntilNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->frameHintCount, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->frameHintAssistSlices, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicGcRunning, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicIdleClean, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicCleanAllocFingerprint, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->periodicGcIdleSkipped, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->redlineReliefAllocFingerprint, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->redlineReliefLatched, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->crdtOverflowCards, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldCrdtActiveCards, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldCrdt12Cards, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldCrdtOverflowCards, 0ULL,
                          memory_order_relaxed);
    mutex_init(&heap->customRoots.lock);
    atomic_flag_clear(&heap->weakSlotsLock);
    HelixCompressedRefs_AfterForkChild(heap);

    HelixWorkQueue_ResetAfterFork(&heap->youngWorkQueue);
    HelixWorkQueue_ResetAfterFork(&heap->oldMarkQueue);
    HelixWorkQueue_ResetAfterFork(&heap->oldMarkYoungQueue);
    HelixWorkQueue_ResetAfterFork(&heap->oldMarkRawYoungRoots);
    // The next cycle unmaps the tables of an interrupted one.
    HelixDeferredRoots_DisarmSTW(heap);
    HelixSpanRingPool_ResetAfterFork(heap->oldSpanRing);
    HelixWorkQueue_ResetAfterFork(&heap->satbQueue);
    HelixWorkQueue_ResetAfterFork(&heap->youngWeakRefQueue);
    HelixWorkQueue_ResetAfterFork(&heap->oldWeakRefQueue);
    HelixWorkQueue_ResetAfterFork(&heap->oldLvbCopyQueue);
    HelixArraySliceQueue_ResetAfterFork(&heap->oldMarkArraySliceQueue);
    HelixArraySliceQueue_ResetAfterFork(&heap->youngEvacArraySliceQueue);
    HelixFjPool_Reset(&heap->fjPool);
    atomic_store_explicit(&heap->oldMarkWorkingWorkers, 0,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngEvacWorkingWorkers, 0,
                          memory_order_relaxed);
    heap->stwFinalMarkAllowTracer = false;
    heap->stwFinalMarkRecordCrdt = true;
    heap->stwOldLvbSingleChunk = NULL;
    atomic_store_explicit(&heap->stwOldLvbCursor, 0U, memory_order_relaxed);

    helix_mutex_init(&heap->workerLock);
    helix_cond_init(&heap->workerWakeCond);
    helix_cond_init(&heap->workerDoneCond);
    heap->spawnedWorkerCount = 0;
    atomic_store_explicit(&heap->totalWorkerCount, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->workerSpawnFailed, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->workerSpawnRetryAfterNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->workersShutdown, false, memory_order_relaxed);
    heap->activeTask = HELIX_TASK_NONE;
    heap->targetWorkersForTask = 0;
    heap->maxTargetWorkersForTask = 0;
    heap->runningWorkersForTask = 0;
    heap->completedWorkersForTask = 0;
    atomic_store_explicit(&heap->workerSignalEpoch, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->runningWorkersHint, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->taskHasHelpers, false, memory_order_relaxed);
    memset(heap->workerMetrics, 0, sizeof(heap->workerMetrics));
    for (int t = 0; t < HELIX_TASK_COUNT; t++) {
        atomic_store_explicit(&heap->taskSkewReports[t].lastWorkTotal, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->taskSkewReports[t].lastBytesTotal, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->taskSkewReports[t].lastStallSpins, 0ULL,
                              memory_order_relaxed);
        atomic_store_explicit(
            &heap->taskSkewReports[t].lastWorkImbalancePermille, 1000U,
            memory_order_relaxed);
        atomic_store_explicit(
            &heap->taskSkewReports[t].lastBytesImbalancePermille, 1000U,
            memory_order_relaxed);
        atomic_store_explicit(&heap->taskSkewReports[t].lastWorkerCount, 0U,
                              memory_order_relaxed);
    }
    helix_mutex_init(&heap->oldMarkPauseLock);
    helix_cond_init(&heap->oldMarkPauseCond);
    atomic_store_explicit(&heap->oldMarkPauseRequested, false,
                          memory_order_relaxed);
    heap->oldMarkActiveWorkers = 0;
    heap->oldMarkPausedWorkers = 0;

    // Defensively clear all active concurrent GC phase/barrier flags so a
    // child forked mid-evacuation or mid-marking never hangs or dereferences
    // stale state from vanished parent GC threads.
    bool hadActiveGc =
        atomic_load_explicit(&heap->youngGcActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->oldMarkingActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_relaxed) ||
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_relaxed) ||
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
            memory_order_relaxed) != 0 ||
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_relaxed) != 0 ||
        atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags,
            memory_order_relaxed) != 0;
    atomic_store_explicit(&heap->phase, HELIX_PHASE_IDLE, memory_order_relaxed);
    atomic_store_explicit(&heap->youngGcActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldGcActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldMarkingActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldGroupEvacActive, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldGroupSnapYoungConsumed, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldGroupPhase43Started, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->explicitGcActive, false, memory_order_relaxed);
    atomic_store_explicit(&heap->youngGcBlocked, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldMarkPreemptible, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldMarkPreemptRequested, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldPhase4Preemptible, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldPhase4PreemptRequested, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldPreclearCursor, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->oldPreclearLimit, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->taskSlicePreempted, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->activeYoungToSpaceReserve, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->activeOldGroupToSpaceReserve, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngAssistOpen, false, memory_order_relaxed);
    atomic_store_explicit(&heap->oldMarkAssistOpen, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldEvacAssistOpen, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngAssistInFlight, 0, memory_order_relaxed);
    atomic_store_explicit(&heap->oldMarkAssistInFlight, 0,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldEvacAssistInFlight, 0,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->assistWindowState, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->assistSliceCount, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->oldLiveBitmapValid, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngOldLiveValid, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->chasingMode, false, memory_order_relaxed);
    atomic_store_explicit(&heap->stalledMutators, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallCount, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallTotalNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallMaxNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallTotalCpuNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallYoungWaitNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallOldWaitNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallAssistNs, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->allocStallTimeoutCount, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->numaLocalRegionPops, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->numaFallbackRegionPops, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->numaMbindCalls, 0ULL, memory_order_relaxed);
    atomic_store_explicit(
        &heap->emergencyClaimed,
        atomic_load_explicit(&heap->emergencyRegionId, memory_order_relaxed) ==
            UINT32_MAX,
        memory_order_relaxed);
    atomic_store_explicit(&heap->currentOldGroup, -1, memory_order_relaxed);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_helix_evac_active,
                          HELIX_EVAC_ACTIVE_NONE, memory_order_relaxed);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active, 0,
        memory_order_relaxed);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_helix_weak_proc_flags, 0,
        memory_order_relaxed);
    if (hadActiveGc) {
        // Async-signal-safe post-fork reset: pass NULL for `recycleTo` so
        // parent-owned deque chunks are dropped without invoking `free()`;
        // all 8 HelixWorkQueues & 2 ArraySliceQueues were already reset above.
        HelixChunkDequePool_ResetAll(heap->youngWorkDeque, NULL);
        HelixChunkDequePool_ResetAll(heap->oldMarkDeque, NULL);
        size_t committedSpans = HelixHeap_CommittedSpans(heap);
        if (heap->spanQueueState != NULL && committedSpans > 0) {
            memset((void *)heap->spanQueueState, 0,
                   committedSpans * sizeof(*heap->spanQueueState));
        }
        // OR-merge any in-flight snapshot/delta dirty cards back into
        // cardTable before clearing the auxiliary buffers.
        size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;
        size_t activeCards =
            (size_t)HelixHeap_CommittedRegions(heap) * cardsPerRegion;
        if (heap->cardTable != NULL && activeCards > 0) {
            if (heap->cardSnapshot != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->cardSnapshot[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->cardSnapshot[c] = 0;
                    }
                }
            }
            if (heap->oldDeltaCards != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldDeltaCards[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldDeltaCards[c] = 0;
                    }
                }
            }
            if (heap->oldGroupDeltaSnap != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldGroupDeltaSnap[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldGroupDeltaSnap[c] = 0;
                    }
                }
            }
            size_t forkBundleWords = (((activeCards + 63U) >> 6) + 63U) >> 6;
            if (heap->oldDeltaBundle.words != NULL && forkBundleWords > 0U) {
                size_t wCap = forkBundleWords < heap->oldDeltaBundle.wordCount
                                  ? forkBundleWords
                                  : heap->oldDeltaBundle.wordCount;
                memset((void *)heap->oldDeltaBundle.words, 0,
                       wCap * sizeof(uint64_t));
            }
            if (heap->oldGroupDeltaBundleSnap.words != NULL &&
                forkBundleWords > 0U) {
                size_t wCap =
                    forkBundleWords < heap->oldGroupDeltaBundleSnap.wordCount
                        ? forkBundleWords
                        : heap->oldGroupDeltaBundleSnap.wordCount;
                memset((void *)heap->oldGroupDeltaBundleSnap.words, 0,
                       wCap * sizeof(uint64_t));
            }
            if (heap->oldGroupCardSnapshot != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldGroupCardSnapshot[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldGroupCardSnapshot[c] = 0;
                    }
                }
            }
            if (heap->oldGroupDrainCards != NULL) {
                for (size_t c = 0; c < activeCards; c++) {
                    if (heap->oldGroupDrainCards[c] != 0) {
                        heap->cardTable[c] = 1;
                        heap->oldGroupDrainCards[c] = 0;
                    }
                }
            }
        }
    }

    if (heap->oldPhase4YoungLimitOff != NULL) {
        uint32_t forkComm =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        for (uint32_t rIdx = 0U; rIdx < forkComm; rIdx++) {
            atomic_store_explicit(&heap->oldPhase4YoungLimitOff[rIdx], 0U,
                                  memory_order_relaxed);
        }
    }

    helix_mutex_init(&heap->weakRefWakeLock);
    helix_cond_init(&heap->weakRefWakeCond);
    atomic_store_explicit(&heap->weakRefWakeShutdown, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->weakRefWaiters, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->weakRefWakeEpoch, 1ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->weakRefWakeUsers, HELIX_WEAK_WAKE_READY_BIT,
                          memory_order_release);
    atomic_store_explicit(&heap->oomHprofDumpTaken, false,
                          memory_order_relaxed);

    helix_mutex_init(&heap->bgLock);
    helix_cond_init(&heap->bgWakeCond);
    helix_cond_init(&heap->oldBgWakeCond);
    helix_cond_init(&heap->bgDoneCond);
    helix_mutex_lock(&heap->bgLock);
    HelixPacer_Init(&heap->idleDecayPacer,
                    (heap->powerMode == HELIX_POWER_MODE_ECO)
                        ? HELIX_PACER_ECO_TOLERANCE_NS
                        : HELIX_PACER_PERF_TOLERANCE_NS);
    helix_mutex_unlock(&heap->bgLock);
    heap->bgThreadStarted = false;
    heap->oldBgThreadStarted = false;
    atomic_store_explicit(&heap->bgShutdown, false, memory_order_relaxed);
    atomic_store_explicit(&heap->bgRequestYoung, false, memory_order_relaxed);
    atomic_store_explicit(&heap->bgRequestOld, false, memory_order_relaxed);
    atomic_store_explicit(&heap->bgYoungRunning, false, memory_order_relaxed);
    atomic_store_explicit(&heap->bgOldRunning, false, memory_order_relaxed);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    atomic_store_explicit(&heap->bgInitState, HELIX_BG_UNINIT,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldBgInitState, HELIX_BG_UNINIT,
                          memory_order_relaxed);
#else
    atomic_store_explicit(&heap->bgInitState, HELIX_BG_FAILED,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->oldBgInitState, HELIX_BG_FAILED,
                          memory_order_relaxed);
#endif

    // Reset shared allocation region pools and lock-free hot magazine before
    // resuming child mutators (parent threads vanished at fork()).
    HelixHotFreeMag_ResetAfterFork(&heap->hotFreeMag);
    HelixActivePool_ResetAll(&heap->activeYoungPool);
    HelixActivePool_ResetAll(&heap->activeYoungLeafPool);
    HelixActivePool_ResetAll(&heap->activeOldCopyPool);
    HelixActivePool_ResetAll(&heap->activeOldLeafCopyPool);
    HelixActivePool_ResetAll(&heap->activeSurvivorCopyPool);
    HelixHeap_ResetSurvivorAgeSlots(heap);
    HelixActivePool_ResetAll(&heap->activePinnedPool);
    HelixActivePool_ResetAll(&heap->activeRawPtrPool);
    helixRaiseActivePoolsToNumaFloor(heap, HelixHeap_CommittedRegions(heap));
    atomic_store_explicit(&heap->consecutiveYoungSkips, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastOldGcCountOnYoungSkip, UINT64_MAX,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->consecutiveZeroReclaimOldGcs, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->consecutiveLowGainOldGcs, 0U,
                          memory_order_release);
    heap->recycledGapCount = 0U;
    atomic_store_explicit(&heap->recycledGapHint, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapBytes, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->recycledGapMisses, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->decaySketchProtectedSkips, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->pacerCoalescedWakeups, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->idlePrezeroedRegions, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->idlePrezeroAborts, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&heap->clockAlignedWaits, 0ULL, memory_order_relaxed);
    HelixFreqSketch_Reset(&heap->decayChurnSketch);
    HelixDecayWheel_Reset(&heap->decayWheel, helixMonotonicNowNs());
    // Reset free bitmaps & muzzy/clean counters before `FlushQuarantine` and
    // the single-threaded `0..committed` rebuild loop so a parent thread
    // interrupted mid-transition by `fork()` cannot leave stale bitmap bits or
    // cause underflow assertions inside `helixFreeBitmapAddLocked`.
    if (heap->freeBitmapWords > 0U) {
        size_t freeBmBytes = (size_t)heap->freeBitmapWords * sizeof(uint64_t);
        if (heap->freeHotBitmap != NULL) {
            memset(heap->freeHotBitmap, 0, freeBmBytes);
        }
        if (heap->freeColdBitmap != NULL) {
            memset(heap->freeColdBitmap, 0, freeBmBytes);
        }
        if (heap->freeMuzzyBitmap != NULL) {
            memset(heap->freeMuzzyBitmap, 0, freeBmBytes);
        }
    }
    atomic_store_explicit(&heap->freeMuzzyRegionCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->freeCleanRegionCount, 0U,
                          memory_order_relaxed);
    HelixFreqSketch_Reset(&heap->oldCardHotSketch);
    HelixPolicy_ClimberInit(&heap->youngClimber);
    atomic_store_explicit(&heap->youngClimberOffsetPermille, 0,
                          memory_order_relaxed);
    HelixPolicy_TenuringAgeGuardInit(&heap->tenuringAgeGuard);

    // Defensively release any quarantined regions (zero-malloc) before
    // resuming the forked child so no PROT_NONE/RECLAIMING region is leaked.
    (void)HelixVerify_FlushQuarantine(heap);
    HelixMemoryControl_AfterForkChild(heap);
    // Complete any in-flight deferred region reclamation abandoned by parent GC
    // threads that do not survive fork(), and clear any active CSet entries
    // and cycle pin bits left behind by an interrupted concurrent cycle.
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    bool hadAnyCSet = false;
    if (heap->csetTable != NULL) {
        for (uint32_t i = 0; i < committed; i++) {
            if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                     memory_order_relaxed) != HELIX_CSET_NONE) {
                hadAnyCSet = true;
                break;
            }
        }
    }
    if (hadActiveGc || hadAnyCSet) {
        HelixCollector_RecoverAfterForkChild(heap, hadActiveGc, hadAnyCSet);
    }
    uint32_t exactFree = 0U;
    uint32_t exactYoung = 0U;
    uint32_t exactOld = 0U;
    uint32_t exactHum = 0U;
    uint32_t exactYoungEager = 0U;
    memset(heap->activeMediumLeafLastCursor, 0,
           sizeof(heap->activeMediumLeafLastCursor));
    for (uint32_t i = 0; i < committed; i++) {
        HelixRegion *r = &heap->regions[i];
        uint8_t oldCSet =
            (heap->csetTable != NULL)
                ? atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                       memory_order_relaxed)
                : HELIX_CSET_NONE;
        if (oldCSet != HELIX_CSET_NONE) {
            atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[i],
                                  HELIX_CSET_NONE, memory_order_relaxed);
        }
        // Clear `youngPinLiveBitmap` whenever EITHER the region was in a
        // pinned-Young CSet OR `YOUNG_PIN_BM_DIRTY` is still set (e.g., a
        // deferred `RECLAIMING` region or a live `conservativeKeep` /
        // `dekkerBackoff` region whose `csetTable[i]` is already `NONE`)
        // strictly BEFORE clearing `YOUNG_PIN_BM_DIRTY` below so the child
        // never violates `YOUNG_PIN_BM_DIRTY == 0 => youngPinLiveBitmap == 0`.
        if ((HelixHeap_IsYoungPinnedCSet(oldCSet) ||
             HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY)) &&
            HelixHeap_HasYoungPinProbeBitmap(heap) &&
            heap->youngPinLiveBitmap.words != NULL) {
            uintptr_t pBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            size_t gStart = HelixHeap_GranuleIndex(heap, pBase);
            size_t gCount = heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
            HelixBitmap_ClearAlignedRange(&heap->youngPinLiveBitmap, gStart,
                                          gStart + gCount);
        }
        atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
        // If the parent forked mid-Young-GC after Init-Young STW tenured a
        // pinned non-leaf Young region in-place to `OLD` and stamped O(1)
        // `YOUNG_FULL_SCAN` (skipping STW `cardTable` `memset`) BEFORE parallel
        // card-scan workers swept it, conservatively dirty its populated cards
        // before clearing `YOUNG_FULL_SCAN` so the forked child's next Young GC
        // never misses `OLD -> Young` edges from it.
        if (heap->cardTable != NULL &&
            HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_FULL_SCAN) &&
            !HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF) &&
            atomic_load_explicit(&r->state, memory_order_relaxed) ==
                HELIX_REGION_OLD) {
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            size_t usedBytes =
                HelixRegion_UsedBytes(r, heap->heapBase, heap->regionShift);
            size_t startCard = HelixHeap_CardIndex(heap, rBase);
            size_t usedCards =
                (usedBytes + HELIX_CARD_SIZE - 1U) >> HELIX_CARD_SHIFT;
            if (usedCards > 0U) {
                memset(&heap->cardTable[startCard], HELIX_CARD_DIRTY,
                       usedCards);
            }
        }
        HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_LEAF_HIT |
                                     HELIX_REGION_FLAG_HAS_FORWARDED |
                                     HELIX_REGION_FLAG_RESCUE_SCANNED |
                                     HELIX_REGION_FLAG_YOUNG_FULL_SCAN |
                                     HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN |
                                     HELIX_REGION_FLAG_YOUNG_PIN_TENURING |
                                     HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
        if (atomic_load_explicit(&r->state, memory_order_relaxed) ==
            HELIX_REGION_RECLAIMING) {
            // Preserve HELIX_REGION_FLAG_PRETOUCHED if set so child-side decay
            // or tail-shrink releases any resident pages faulted before fork().
            HelixVerify_EnsureRegionWritable(heap, i);
            HelixHeap_ClearRegionMetadata(heap, i, true);
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, i);
            atomic_store_explicit(&r->top, rBase, memory_order_relaxed);
            atomic_store_explicit(&r->tams, rBase, memory_order_relaxed);
            atomic_store_explicit(&r->liveBytes, 0U, memory_order_relaxed);
            atomic_store_explicit(&r->permanentPinCount, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&r->transientPinCount, 0U,
                                  memory_order_relaxed);
            atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
            HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_LEAF |
                                         HELIX_REGION_FLAG_LEAF_HIT |
                                         HELIX_REGION_FLAG_HAS_FORWARDED |
                                         HELIX_REGION_FLAG_SUPER_HEAD |
                                         HELIX_REGION_FLAG_SUPER_CONT |
                                         HELIX_REGION_FLAG_RAW_PTR |
                                         HELIX_REGION_FLAG_YOUNG_EAGER |
                                         HELIX_REGION_FLAG_UNCOMPACTED_SURV);
            r->humongousSpan = 1U;
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
        }
        HelixRegionState postSt = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        uint32_t postFlags =
            atomic_load_explicit(&r->regionFlags, memory_order_relaxed);
        if (postSt == HELIX_REGION_FREE) {
            // Re-add unconditionally so any FREE region previously staged in
            // `hotFreeMag` or orphaned mid-pop by a vanished parent thread is
            // restored cleanly to `freeHotBitmap`/`freeColdBitmap`.
            helixFreeBitmapAddLocked(heap, i);
            exactFree++;
        } else if (postSt == HELIX_REGION_YOUNG ||
                   postSt == HELIX_REGION_YOUNG_SURVIVOR) {
            exactYoung++;
        } else if (postSt == HELIX_REGION_OLD) {
            exactOld++;
        } else if (postSt == HELIX_REGION_HUMONGOUS_START ||
                   postSt == HELIX_REGION_HUMONGOUS_CONT) {
            exactHum++;
        }
        if (!HelixRegion_IsInactiveState(postSt) &&
            (postFlags & HELIX_REGION_FLAG_YOUNG_EAGER) != 0U) {
            exactYoungEager++;
        }
        helixUpdateRegionBitmaps(heap, i, postSt, postFlags);
    }
    atomic_store_explicit(&heap->freeRegionCount, exactFree,
                          memory_order_release);
    atomic_store_explicit(&heap->youngRegionCount, exactYoung,
                          memory_order_release);
    atomic_store_explicit(&heap->oldRegionCount, exactOld,
                          memory_order_release);
    atomic_store_explicit(&heap->humongousRegionCount, exactHum,
                          memory_order_release);
    atomic_store_explicit(&heap->youngEagerLeafRegionCount, exactYoungEager,
                          memory_order_release);
    if (heap->freeMuzzyBitmap != NULL && heap->freeColdBitmap != NULL) {
        uint32_t exactMuzzy = 0U;
        uint32_t exactClean = 0U;
        uint32_t wordLimit = (committed + 63U) >> 6;
        for (uint32_t w = 0U; w < wordLimit; w++) {
            uint64_t m = heap->freeMuzzyBitmap[w];
            uint64_t c = heap->freeColdBitmap[w];
            exactMuzzy += (uint32_t)HelixSwar_Popcount64(m);
            exactClean += (uint32_t)HelixSwar_Popcount64(c & ~m);
        }
        atomic_store_explicit(&heap->freeMuzzyRegionCount, exactMuzzy,
                              memory_order_release);
        atomic_store_explicit(&heap->freeCleanRegionCount, exactClean,
                              memory_order_release);
    }
    if (heap == &helixHeap) {
        uint64_t liveRt = 0ULL;
        size_t freeBmB = (size_t)heap->freeBitmapWords * sizeof(uint64_t);
        size_t atomicBmB =
            (size_t)heap->freeBitmapWords * sizeof(_Atomic(uint64_t));
        if (heap->freeHotBitmap != NULL)
            liveRt += (uint64_t)freeBmB;
        if (heap->freeMuzzyBitmap != NULL)
            liveRt += (uint64_t)freeBmB;
        if (heap->freeColdBitmap != NULL)
            liveRt += (uint64_t)freeBmB;
        if (heap->scannableRegionBitmap != NULL)
            liveRt += (uint64_t)atomicBmB;
        if (heap->youngRegionBitmap != NULL)
            liveRt += (uint64_t)atomicBmB;
        if (heap->oldRegionBitmap != NULL)
            liveRt += (uint64_t)atomicBmB;
        if (heap->rawPtrRegionBitmap != NULL)
            liveRt += (uint64_t)atomicBmB;
        if (heap->youngEagerLeafBitmap != NULL)
            liveRt += (uint64_t)atomicBmB;
        if (heap->stwYoungRootBitmap != NULL)
            liveRt += (uint64_t)freeBmB;
        size_t reclaimB = (size_t)heap->maxRegions * sizeof(uint32_t);
        if (heap->youngReclaimIds != NULL)
            liveRt += (uint64_t)reclaimB;
        if (heap->oldReclaimIds != NULL)
            liveRt += (uint64_t)reclaimB;
        if (heap->reclaimNext != NULL)
            liveRt += (uint64_t)reclaimB;
        if (heap->decayWheel.nodes != NULL)
            liveRt += (uint64_t)((size_t)heap->decayWheel.capacity *
                                 sizeof(HelixDecayNode));
        if (heap->youngWorkDeque != NULL)
            liveRt += (uint64_t)sizeof(HelixChunkDequePool);
        if (heap->oldMarkDeque != NULL)
            liveRt += (uint64_t)sizeof(HelixChunkDequePool);
        if (heap->oldSpanRing != NULL && !heap->oldSpanRingFromBacking)
            liveRt += (uint64_t)sizeof(HelixSpanRingPool);
        for (uint32_t g = 0U; g < HELIX_MAX_GROUPS; g++) {
            if (heap->groupPlan.groups[g].regionIds != NULL) {
                liveRt +=
                    (uint64_t)((size_t)heap->groupPlan.groups[g].capacity *
                               sizeof(uint32_t));
            }
        }
        for (HelixRootNode *rn = heap->customRoots.head; rn != NULL;
             rn = rn->next) {
            liveRt += (uint64_t)sizeof(HelixRootNode);
        }
        for (HelixStableRefBlock *sb = atomic_load_explicit(
                 &heap->stableRefs.head, memory_order_relaxed);
             sb != NULL;
             sb = atomic_load_explicit(&sb->next, memory_order_relaxed)) {
            liveRt += (uint64_t)(sizeof(HelixStableRefBlock) +
                                 HELIX_STABLE_REF_BLOCK_ALIGN);
        }
        if (heap->specialObjects != NULL)
            liveRt +=
                (uint64_t)(heap->specialObjectCap * sizeof(HelixSpecialEntry));
        if (heap->specialObjectHash != NULL)
            liveRt += (uint64_t)(heap->specialObjectHashCap * sizeof(uint32_t));
        for (HelixSpecialChunk *sc = atomic_load_explicit(
                 &heap->specialPendingHead, memory_order_relaxed);
             sc != NULL; sc = sc->next) {
            liveRt += (uint64_t)sizeof(HelixSpecialChunk);
        }
        if (heap->weakSlotRegions != NULL)
            liveRt += (uint64_t)(heap->weakSlotRegionCap *
                                 sizeof(HelixWeakSlotRegion));
        if (heap->recycledGaps != NULL)
            liveRt += (uint64_t)((size_t)heap->recycledGapCapacity *
                                 sizeof(struct HelixRecycledGap));
        if (heap->youngPinnedRootWords != NULL)
            liveRt += (uint64_t)((size_t)HELIX_YOUNG_PINNED_ROOT_CAP *
                                 sizeof(uintptr_t));
        liveRt += HelixCompressedRefs_SurvivingRadixBytes(heap);
        // All diagnostic buffers (`HelixTrace` Perfetto ring,
        // `HelixAllocProfile` table, `checkmarkInitRoots`, `stressUniqueTable`)
        // were abandoned above without freeing.
        HelixFootprint_AfterForkChild(liveRt, 0ULL);
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
        atomic_store_explicit(&helixGlobalHeapExitReady, false,
                              memory_order_release);
#endif
    }
    heap->youngPinnedRootCaptureActive = false;
    atomic_store_explicit(&heap->youngPinnedRootCount, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngPinnedRootCursor, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngPinnedRootOverflow, false,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungCycleCardsScanned, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->lastYoungCopiedBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwCooldown, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwBailStreak, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwCompletedCount, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->youngMicroStwBailoutCount, 0ULL,
                          memory_order_relaxed);
    heap->reclaimingDeferredCount = 0U;
    heap->reclaimingTransientCount = 0U;
    heap->reclaimYoungHead = HELIX_RECLAIM_LIST_END;
    heap->reclaimOldHead = HELIX_RECLAIM_LIST_END;
    heap->reclaimYoungQueuedCount = 0U;
    heap->reclaimOldQueuedCount = 0U;
    atomic_store_explicit(&heap->reclaimStealsInFlight, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->reclaimDrainsInFlight, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbHandshakeEpoch, 0U, memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedHandshakes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedPreDrainsSaved, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedMutatorFlushes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedMonotonicConverged, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->satbRaggedFallbacks, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&heap->totalPromotedBytes, 0ULL,
                          memory_order_relaxed);
    if (heap->reclaimNext != NULL) {
        for (uint32_t i = 0U; i < heap->maxRegions; i++) {
            heap->reclaimNext[i] = HELIX_RECLAIM_NOT_QUEUED;
        }
    }
    atomic_store_explicit(&heap->reservedRefillInFlight, 0U,
                          memory_order_relaxed);
    mutex_lock(&heap->regionLock);
    if (heap->decayWheel.nodes != NULL && heap->freeHotBitmap != NULL) {
        uint64_t wheelBaseNs = heap->decayWheel.currentNs;
        uint32_t wordLimit = (committed + 63U) >> 6;
        for (uint32_t w = 0U; w < wordLimit; w++) {
            uint64_t bits = heap->freeHotBitmap[w];
            while (bits != 0ULL) {
                uint32_t bitIdx = (uint32_t)HelixSwar_Ctz64(bits);
                bits = HelixSwar_ClearLowestBit64(bits);
                uint32_t id = (w << 6) + bitIdx;
                if (id >= committed) {
                    break;
                }
                if (!HelixDecayWheel_IsScheduled(&heap->decayWheel, id)) {
                    uint8_t ticks =
                        helixDecayGraceTicksLocked(heap, committed, id);
                    uint64_t delayNs =
                        (uint64_t)ticks * HELIX_IDLE_DECAY_INTERVAL_NS;
                    uint64_t expireNs = (delayNs > UINT64_MAX - wheelBaseNs)
                                            ? UINT64_MAX
                                            : (wheelBaseNs + delayNs);
                    HelixDecayWheel_Schedule(&heap->decayWheel, id, expireNs,
                                             ticks > 2U);
                }
            }
        }
    }
    mutex_unlock(&heap->regionLock);
}

// =============================================================================
// Region Pool Operations & Heap Growth
// =============================================================================
static void helixLogHeapGrewDebugSafe(uint32_t add, size_t nextBytes) {
    if (LIKELY(GC_Log_GetLevel() > GC_LOG_LEVEL_DEBUG))
        return;
    // Never perform a safepoint transition (`SwitchState(Unmanaged)` / `Admit`)
    // inside region allocation or LVB evacuation paths (an STW could reclaim
    // the freshly popped region or the LVB source region), and never call
    // `GC_LOG_DEBUG` (`flockfile(stderr)`) while a mutator is `Managed` (could
    // deadlock an STW thread logging to `stderr`).
    MutatorThread *self = currentMutatorThread;
    if (self != NULL && currentThreadInfo.isInitialized &&
        atomic_load_explicit(&self->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        return;
    }
    GC_LOG_DEBUG("Helix GC: grew heap by %u regions (committed=%zuMB)", add,
                 nextBytes / (1024 * 1024));
}

static bool tryGrowLocked(HelixHeap *heap, uint32_t additionalRegions,
                          uint32_t *outAdded, size_t *outNextBytes,
                          uint32_t *outNumaBindStart,
                          uint32_t *outNumaBindCount) {
    if (outNumaBindStart != NULL)
        *outNumaBindStart = 0U;
    if (outNumaBindCount != NULL)
        *outNumaBindCount = 0U;
    uint32_t cur =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (cur >= heap->maxRegions) {
        return false;
    }
    uint32_t add = additionalRegions;
    if (add > heap->maxRegions - cur) {
        add = heap->maxRegions - cur;
    }
    if (add == 0) {
        return false;
    }
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    const HelixBackingStore *store = heap->backingStore;
    if (store == NULL) {
        return false;
    }
    if (store->supportsVirtualOvercommit) {
        uintptr_t commitStart =
            HelixRegion_Base(heap->heapBase, heap->regionShift, cur);
        if (store->commit == NULL ||
            !store->commit(store->ctx, (void *)commitStart,
                           (size_t)add * heap->regionSize)) {
            return false;
        }
        // Commit metadata slices for [cur, cur + add) before exposing the new
        // regions on freeListHead or advancing committedRegions / watermark.
        mutex_lock(&heap->metadataLock);
        commitCoreMetadataRange(heap, cur, add);
        if (atomic_load_explicit(&heap->youngMetadataReady,
                                 memory_order_acquire)) {
            commitYoungMetadataRange(heap, cur, add);
        }
        if (atomic_load_explicit(&heap->youngPinProbeReady,
                                 memory_order_acquire)) {
            commitYoungPinProbeRange(heap, cur, add);
        }
        if (atomic_load_explicit(&heap->oldMetadataReady,
                                 memory_order_acquire)) {
            commitOldMetadataRange(heap, cur, add);
        }
        for (uint32_t g = 0U; g < HELIX_MAX_GROUPS; g++) {
            if (heap->groupRSets[g].words != NULL) {
                commitCardBitmapRegionRange(heap, &heap->groupRSets[g], cur,
                                            add, "group RSet");
            }
        }
        if (cur + add > heap->metadataCommittedRegions) {
            heap->metadataCommittedRegions = cur + add;
        }
        mutex_unlock(&heap->metadataLock);
    }
#endif
    for (uint32_t idx = cur; idx < cur + add; idx++) {
        if (idx < heap->highWaterCommitted) {
            reinitShrunkRegionDescriptor(heap, idx);
        } else {
            initRegionDescriptor(heap, idx);
        }
        helixFreeBitmapAddLocked(heap, idx);
    }
    uint32_t nextCommitted = cur + add;
    if (nextCommitted > heap->highWaterCommitted) {
        heap->highWaterCommitted = nextCommitted;
    }
    if (nextCommitted > heap->numaBoundHighWater) {
        uint32_t prevBind = heap->numaBoundHighWater;
        heap->numaBoundHighWater = nextCommitted;
        if (outNumaBindStart != NULL)
            *outNumaBindStart = prevBind;
        if (outNumaBindCount != NULL)
            *outNumaBindCount = nextCommitted - prevBind;
    }
    helixRaiseActivePoolsToNumaFloor(heap, nextCommitted);
    size_t nextBytes = (size_t)nextCommitted * heap->regionSize;
    atomic_store_explicit(&heap->heapCommittedBytes, nextBytes,
                          memory_order_release);
    atomic_store_explicit(&heap->committedRegions, nextCommitted,
                          memory_order_release);
    atomic_fetch_add_explicit(&heap->freeRegionCount, add,
                              memory_order_release);
    atomic_fetch_add_explicit(&heap->reclaimProgressEpoch, (uint64_t)add,
                              memory_order_release);
    if (HelixMemoryControl_IsPretouchEnabled(&heap->memCtrl)) {
        uint64_t prevPacked = atomic_load_explicit(
            &heap->memCtrl.pretouchPendingRange, memory_order_relaxed);
        uint32_t prevStart = HelixMemoryControl_PretouchRangeStart(prevPacked);
        uint32_t prevEnd = HelixMemoryControl_PretouchRangeEnd(prevPacked);
        uint32_t nextStart = (prevStart >= prevEnd) ? cur : prevStart;
        atomic_store_explicit(
            &heap->memCtrl.pretouchPendingRange,
            HelixMemoryControl_PackPretouchRange(nextStart, nextCommitted),
            memory_order_release);
    }
    // Clear stale retained-pin suppression after expanding committed regions
    // outside an active Young GC so previously pinned Young regions that have
    // since unpinned are re-probed rather than staying suppressed until 3/4
    // max.
    if (!atomic_load_explicit(&heap->youngGcActive, memory_order_acquire)) {
        atomic_store_explicit(&heap->lastYoungPinnedRegions, 0U,
                              memory_order_release);
        atomic_store_explicit(&heap->lastYoungEmptyRegions, 0U,
                              memory_order_release);
        atomic_store_explicit(&heap->consecutiveYoungSkips, 0U,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->lastOldGcCountOnYoungSkip, UINT64_MAX,
                              memory_order_relaxed);
    }
    // Heap grew by `add > 0` regions under `regionLock` (`add == 0` returned
    // early above), so prior zero-reclaim Old GC verdicts are stale.
    atomic_store_explicit(&heap->consecutiveZeroReclaimOldGcs, 0U,
                          memory_order_release);
    atomic_store_explicit(&heap->consecutiveLowGainOldGcs, 0U,
                          memory_order_release);
    if (outAdded != NULL)
        *outAdded = add;
    if (outNextBytes != NULL)
        *outNextBytes = nextBytes;
    return true;
}

bool HelixHeap_TryGrow(HelixHeap *heap, uint32_t additionalRegions) {
    uint32_t added = 0U;
    size_t nextBytes = 0U;
    uint32_t bindStart = 0U;
    uint32_t bindCount = 0U;
    mutex_lock(&heap->regionLock);
    bool ok = tryGrowLocked(heap, additionalRegions, &added, &nextBytes,
                            &bindStart, &bindCount);
    mutex_unlock(&heap->regionLock);
    if (UNLIKELY(bindCount > 0U)) {
        helixNumaBindRegionSpan(heap, bindStart, bindCount);
    }
    if (ok) {
        helixLogHeapGrewDebugSafe(added, nextBytes);
    }
    return ok;
}

void HelixHeap_GetUsage(HelixHeap *heap, size_t *outTotal, size_t *outFree) {
    mutex_lock(&heap->regionLock);
    size_t totalBytes =
        atomic_load_explicit(&heap->heapCommittedBytes, memory_order_relaxed);
    uint64_t freeRegions =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    mutex_unlock(&heap->regionLock);
    uint64_t freeBytes64 = freeRegions * (uint64_t)heap->regionSize;
    if (freeBytes64 > (uint64_t)totalBytes) {
        freeBytes64 = (uint64_t)totalBytes;
    }
    size_t freeBytes = (size_t)freeBytes64;
    if (outTotal != NULL) {
        *outTotal = totalBytes;
    }
    if (outFree != NULL) {
        *outFree = freeBytes;
    }
}

bool helix_ensureCleanSpanCommitted(HelixHeap *heap, uint32_t startId,
                                    uint32_t span) {
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (span == 0U || heap == NULL || heap->backingStore == NULL ||
        !heap->backingStore->supportsVirtualOvercommit ||
        !heap->backingStore->supportsPageRelease ||
        heap->backingStore->commit == NULL) {
        return true;
    }
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, startId);
    size_t len = (size_t)span * heap->regionSize;
    return heap->backingStore->commit(heap->backingStore->ctx, (void *)base,
                                      len);
#else
    (void)heap;
    (void)startId;
    (void)span;
    return true;
#endif
}

void HelixHeap_AccountRegionStateChange(HelixHeap *heap,
                                        HelixRegionState oldState,
                                        HelixRegionState newState) {
    if (oldState == HELIX_REGION_YOUNG ||
        oldState == HELIX_REGION_YOUNG_SURVIVOR)
        atomic_fetch_sub_explicit(&heap->youngRegionCount, 1,
                                  memory_order_relaxed);
    else if (oldState == HELIX_REGION_OLD)
        atomic_fetch_sub_explicit(&heap->oldRegionCount, 1,
                                  memory_order_relaxed);
    else if (oldState == HELIX_REGION_HUMONGOUS_START ||
             oldState == HELIX_REGION_HUMONGOUS_CONT)
        atomic_fetch_sub_explicit(&heap->humongousRegionCount, 1,
                                  memory_order_relaxed);

    if (newState == HELIX_REGION_YOUNG ||
        newState == HELIX_REGION_YOUNG_SURVIVOR)
        atomic_fetch_add_explicit(&heap->youngRegionCount, 1,
                                  memory_order_relaxed);
    else if (newState == HELIX_REGION_OLD)
        atomic_fetch_add_explicit(&heap->oldRegionCount, 1,
                                  memory_order_relaxed);
    else if (newState == HELIX_REGION_HUMONGOUS_START ||
             newState == HELIX_REGION_HUMONGOUS_CONT)
        atomic_fetch_add_explicit(&heap->humongousRegionCount, 1,
                                  memory_order_relaxed);
}

static inline void helixReclaimQueuePushLocked(HelixHeap *heap, uint32_t rId,
                                               bool clearOldTables) {
    assert(heap->reclaimNext != NULL && rId < heap->maxRegions);
    assert(heap->reclaimNext[rId] == HELIX_RECLAIM_NOT_QUEUED);
    uint32_t *head =
        clearOldTables ? &heap->reclaimOldHead : &heap->reclaimYoungHead;
    uint32_t *qCount = clearOldTables ? &heap->reclaimOldQueuedCount
                                      : &heap->reclaimYoungQueuedCount;
    heap->reclaimNext[rId] = *head;
    *head = rId;
    (*qCount)++;
}

static inline bool helixIsIntactQueuedQuadLocked(const HelixHeap *heap,
                                                 uint32_t rId) {
    uint32_t qBase = rId & ~3U;
    if (qBase + 3U >= heap->maxRegions) {
        return false;
    }
    return heap->reclaimNext[qBase + 0U] != HELIX_RECLAIM_NOT_QUEUED &&
           heap->reclaimNext[qBase + 1U] != HELIX_RECLAIM_NOT_QUEUED &&
           heap->reclaimNext[qBase + 2U] != HELIX_RECLAIM_NOT_QUEUED &&
           heap->reclaimNext[qBase + 3U] != HELIX_RECLAIM_NOT_QUEUED;
}

static inline uint32_t
helixReclaimQueuePopBatchLocked(HelixHeap *heap, bool clearOldTables,
                                uint32_t *outIds, uint32_t maxBatch,
                                uint32_t bufCap, bool alignSuperQuads) {
    uint32_t *head =
        clearOldTables ? &heap->reclaimOldHead : &heap->reclaimYoungHead;
    uint32_t *qCount = clearOldTables ? &heap->reclaimOldQueuedCount
                                      : &heap->reclaimYoungQueuedCount;
    uint32_t got = 0U;
    while (*head != HELIX_RECLAIM_LIST_END && got < bufCap) {
        uint32_t rId = *head;
        if (UNLIKELY(rId >= heap->maxRegions || *qCount == 0U)) {
            GC_LOG_ERROR("Helix GC: corrupt reclaim queue head=%u max=%u "
                         "qCount=%u",
                         rId, heap->maxRegions, *qCount);
            abort();
        }
        if (got >= maxBatch) {
            if (!alignSuperQuads || got == 0U ||
                (rId >> 2) != (outIds[got - 1U] >> 2)) {
                break;
            }
        }
        *head = heap->reclaimNext[rId];
        heap->reclaimNext[rId] = HELIX_RECLAIM_NOT_QUEUED;
        (*qCount)--;
        outIds[got++] = rId;
    }
    return got;
}

static inline uint32_t helixReclaimQueuePopAnyOneLocked(HelixHeap *heap,
                                                        bool *outClearOld) {
    // Prefer Young reclaim queue (`clearOld = false`, ~1-2 us memset) over Old
    // reclaim queue (`clearOld = true`), enforcing strict regionSize caps so a
    // Managed mutator's unlocked metadata clear stays <= ~2 us (bounded TTSP).
    const bool protectQuads =
        atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                             memory_order_relaxed) > 0ULL;
    if (heap->reclaimYoungHead != HELIX_RECLAIM_LIST_END &&
        heap->regionSize <= HELIX_RECLAIM_STEAL_MAX_YOUNG_REGION_SIZE) {
        uint32_t *link = &heap->reclaimYoungHead;
        if (protectQuads) {
            uint32_t *scan = &heap->reclaimYoungHead;
            for (uint32_t steps = 0U;
                 steps < 16U && *scan != HELIX_RECLAIM_LIST_END; steps++) {
                uint32_t cand = *scan;
                if (UNLIKELY(cand >= heap->maxRegions ||
                             heap->reclaimYoungQueuedCount == 0U)) {
                    GC_LOG_ERROR("Helix GC: corrupt reclaim queue head=%u "
                                 "max=%u qCount=%u",
                                 cand, heap->maxRegions,
                                 heap->reclaimYoungQueuedCount);
                    abort();
                }
                if (!helixIsIntactQueuedQuadLocked(heap, cand)) {
                    link = scan;
                    break;
                }
                scan = &heap->reclaimNext[cand];
            }
        }
        uint32_t rId = *link;
        if (UNLIKELY(rId >= heap->maxRegions ||
                     heap->reclaimYoungQueuedCount == 0U)) {
            GC_LOG_ERROR(
                "Helix GC: corrupt reclaim queue head=%u max=%u qCount=%u", rId,
                heap->maxRegions, heap->reclaimYoungQueuedCount);
            abort();
        }
        *link = heap->reclaimNext[rId];
        heap->reclaimNext[rId] = HELIX_RECLAIM_NOT_QUEUED;
        heap->reclaimYoungQueuedCount--;
        *outClearOld = false;
        return rId;
    }
    if (heap->reclaimOldHead != HELIX_RECLAIM_LIST_END &&
        heap->regionSize <= HELIX_RECLAIM_STEAL_MAX_OLD_REGION_SIZE) {
        uint32_t *link = &heap->reclaimOldHead;
        if (protectQuads) {
            // Never shatter an intact 4-aligned evacuated Super-Region quad in
            // `reclaimOldHead` via a 1-region mutator steal on 256 KiB heaps:
            // unlink a non-quad singleton if present, else let `DrainQueued`
            // release the complete 4-region quad atomically.
            bool foundSingleton = false;
            for (uint32_t steps = 0U;
                 steps < 64U && *link != HELIX_RECLAIM_LIST_END; steps++) {
                uint32_t cand = *link;
                if (UNLIKELY(cand >= heap->maxRegions ||
                             heap->reclaimOldQueuedCount == 0U)) {
                    GC_LOG_ERROR("Helix GC: corrupt reclaim queue head=%u "
                                 "max=%u qCount=%u",
                                 cand, heap->maxRegions,
                                 heap->reclaimOldQueuedCount);
                    abort();
                }
                if (!helixIsIntactQueuedQuadLocked(heap, cand)) {
                    foundSingleton = true;
                    break;
                }
                link = &heap->reclaimNext[cand];
            }
            if (!foundSingleton) {
                return HELIX_RECLAIM_POP_NONE;
            }
        }
        uint32_t rId = *link;
        if (UNLIKELY(rId >= heap->maxRegions ||
                     heap->reclaimOldQueuedCount == 0U)) {
            GC_LOG_ERROR(
                "Helix GC: corrupt reclaim queue head=%u max=%u qCount=%u", rId,
                heap->maxRegions, heap->reclaimOldQueuedCount);
            abort();
        }
        *link = heap->reclaimNext[rId];
        heap->reclaimNext[rId] = HELIX_RECLAIM_NOT_QUEUED;
        heap->reclaimOldQueuedCount--;
        *outClearOld = true;
        return rId;
    }
    return HELIX_RECLAIM_POP_NONE;
}

#ifndef SCALANATIVE_GC_HELIX_NO_MMU
static inline bool helixHotFreeMagEligible(const HelixHeap *heap,
                                           uint32_t committed) {
    return HelixPolicy_CompactScaleRegions(committed, heap->regionSize) >=
               64U &&
           !atomic_load_explicit(&heap->nocacheEnabled, memory_order_acquire) &&
           atomic_load_explicit(&heap->quarantineCap, memory_order_acquire) ==
               0U &&
           atomic_load_explicit(&heap->phase, memory_order_acquire) !=
               HELIX_PHASE_FULL_STW;
}

static inline void helixHotFreeMagEffectiveLimits(uint32_t committed,
                                                  uint32_t *outCap,
                                                  uint32_t *outBatch) {
    // Scale staged supply-ring occupancy cap with committed region count so
    // compact heaps (e.g. 64m/256m = 256..1024 regions) stage at most 16
    // regions (batch 8, preserving contiguous-span headroom in `freeHotBitmap`)
    // while large multi-GB server heaps (`committed >= 1024`) utilize the full
    // 64-slot / 32-batch `PBUF_RING` lock-free supply ring.
    uint32_t effCap = (committed >= 1024U) ? HELIX_HOT_FREE_MAG_CAP : 16U;
    *outCap = effCap;
    *outBatch = effCap >> 1U;
}

static inline bool
helixHotFreeMagFindEmptySlotLocked(const HelixHotFreeMag *mag, bool singleNuma,
                                   uint32_t curTail, uint32_t *outIdx) {
    if (LIKELY(singleNuma)) {
        uint32_t idx = curTail & HELIX_HOT_FREE_MAG_MASK;
        if (atomic_load_explicit(&mag->slots[idx], memory_order_acquire) !=
            UINT32_MAX) {
            return false;
        }
        *outIdx = idx;
        return true;
    }
    uint32_t start = curTail & HELIX_HOT_FREE_MAG_MASK;
    for (uint32_t k = 0U; k < HELIX_HOT_FREE_MAG_CAP; k++) {
        uint32_t idx = (start + k) & HELIX_HOT_FREE_MAG_MASK;
        if (atomic_load_explicit(&mag->slots[idx], memory_order_acquire) ==
            UINT32_MAX) {
            *outIdx = idx;
            return true;
        }
    }
    return false;
}
#endif

static void helixHotFreeMagRefillLocked(HelixHeap *heap, uint32_t committed) {
#ifdef SCALANATIVE_GC_HELIX_NO_MMU
    (void)heap;
    (void)committed;
    return;
#else
    if (!helixHotFreeMagEligible(heap, committed)) {
        return;
    }
    HelixHotFreeMag *mag = &heap->hotFreeMag;
    if (atomic_load_explicit(&mag->draining, memory_order_acquire) != 0U) {
        return;
    }
    uint32_t effCap = 0U;
    uint32_t effBatch = 0U;
    helixHotFreeMagEffectiveLimits(committed, &effCap, &effBatch);
    uint32_t curMag = atomic_load_explicit(&mag->count, memory_order_acquire);
    if (curMag >= effBatch) {
        return;
    }
    uint32_t remFree =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    uint32_t effMin = HelixHeap_EffectiveMutatorMinFree(heap);
    if (remFree <= effMin + effBatch) {
        return;
    }
    uint32_t surplus = remFree - effMin - effBatch;
    uint32_t room = effCap - curMag;
    uint32_t want = effBatch;
    if (want > surplus) {
        want = surplus;
    }
    if (want > room) {
        want = room;
    }
    bool singleNuma = (heap->numaNodeCount <= 1U);
    uint32_t curTail = atomic_load_explicit(&mag->tail, memory_order_relaxed);
    uint32_t staged = 0U;
    for (uint32_t n = 0U; n < want; n++) {
        uint32_t dstIdx = 0U;
        if (!helixHotFreeMagFindEmptySlotLocked(mag, singleNuma, curTail,
                                                &dstIdx)) {
            break;
        }
        uint32_t sid = freeHotBitmapPopLowestLocked(heap, committed);
        if (sid == UINT32_MAX) {
            break;
        }
        HelixFreqSketch_Increment(&heap->decayChurnSketch, sid);
        atomic_store_explicit(&mag->slots[dstIdx], sid, memory_order_release);
        curTail = singleNuma ? (curTail + 1U) : (dstIdx + 1U);
        staged++;
    }
    if (staged > 0U) {
        // Publish all `staged` slots (`release`) and `tail` (`release`)
        // strictly BEFORE the single batch-doorbell `count += staged`
        // (`release`) so every lock-free consumer claiming a ticket observes
        // its published ring slot with zero per-slot atomic RMWs.
        atomic_store_explicit(&mag->tail, curTail, memory_order_release);
        atomic_fetch_add_explicit(&mag->count, staged, memory_order_release);
        atomic_fetch_add_explicit(&mag->refillBatches, 1ULL,
                                  memory_order_relaxed);
    }
#endif
}

void HelixHeap_ReleaseFreeRegionsBatchLocked(HelixHeap *heap,
                                             const uint32_t *ids,
                                             uint32_t count,
                                             bool allowDirectSupply) {
    if (ids == NULL || count == 0U) {
        return;
    }
#ifdef SCALANATIVE_GC_HELIX_NO_MMU
    (void)allowDirectSupply;
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t rId = ids[k];
        HelixRegion *r = &heap->regions[rId];
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        helixFreeBitmapAddLocked(heap, rId);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, count,
                              memory_order_release);
#else
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    HelixHotFreeMag *mag = &heap->hotFreeMag;
    bool canSupply =
        allowDirectSupply && helixHotFreeMagEligible(heap, committed) &&
        atomic_load_explicit(&mag->draining, memory_order_acquire) == 0U;

    uint32_t effCap = 0U;
    uint32_t effBatch = 0U;
    helixHotFreeMagEffectiveLimits(committed, &effCap, &effBatch);

    uint32_t directWant = 0U;
    if (canSupply) {
        uint32_t curMag =
            atomic_load_explicit(&mag->count, memory_order_acquire);
        uint32_t freeAfter =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire) +
            count;
        uint32_t effMin = HelixHeap_EffectiveMutatorMinFree(heap);
        if (curMag < effCap && freeAfter > effMin + effBatch) {
            uint32_t surplus = freeAfter - effMin - effBatch;
            uint32_t room = effCap - curMag;
            directWant = (room < surplus) ? room : surplus;
        }
    }

    if (directWant == 0U) {
        for (uint32_t k = 0U; k < count; k++) {
            uint32_t rId = ids[k];
            HelixRegion *r = &heap->regions[rId];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, rId);
        }
        atomic_fetch_add_explicit(&heap->freeRegionCount, count,
                                  memory_order_release);
        return;
    }

    // LAFF-preserving, quad-safe `PBUF_RING` direct reclaim supply:
    // 1. Mark all `count` regions `HELIX_REGION_FREE`, adding DIRTY bits to
    //    `freeHotBitmap` WITHOUT scheduling `decayWheel` yet.
    // 2. Publish `freeRegionCount += count` (`release`) STRICTLY BEFORE
    //    writing `mag->slots[]` and firing the single batch doorbell.
    // 3. Pop up to `directWant` strictly lowest-address, partial-quad-first
    //    DIRTY regions from `freeHotBitmap` into `hotFreeMag` with ONE batch
    //    doorbell `mag->count += staged` (zero `decayWheel` churn for supplied
    //    regions, 100% LAFF tail-shrink preservation, and 100%
    //    `HelixSuperRegionQuads` partial-quad preservation).
    // 4. Schedule `decayWheel` ONLY for reclaimed DIRTY regions still remaining
    //    in `freeHotBitmap`, sampling `helixMonotonicNowNs()` once per batch.
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t rId = ids[k];
        HelixRegion *r = &heap->regions[rId];
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        if (r->decayState == HELIX_REGION_DECAY_DIRTY) {
            uint32_t w = rId >> 6;
            uint64_t bit = 1ULL << (rId & 63U);
            bool wasMuzzy = (heap->freeMuzzyBitmap[w] & bit) != 0ULL;
            bool wasClean =
                ((heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w]) & bit) !=
                0ULL;
            heap->freeHotBitmap[w] |= bit;
            heap->freeMuzzyBitmap[w] &= ~bit;
            heap->freeColdBitmap[w] &= ~bit;
            if (wasMuzzy) {
                helixFreeCountAdjustMuzzyLocked(heap, -1);
            }
            if (wasClean) {
                helixFreeCountAdjustCleanLocked(heap, -1);
            }
        } else {
            helixFreeBitmapAddLocked(heap, rId);
        }
    }

    atomic_fetch_add_explicit(&heap->freeRegionCount, count,
                              memory_order_release);

    bool singleNuma = (heap->numaNodeCount <= 1U);
    uint32_t curTail = atomic_load_explicit(&mag->tail, memory_order_relaxed);
    uint32_t staged = 0U;
    for (uint32_t n = 0U; n < directWant; n++) {
        uint32_t dstIdx = 0U;
        if (!helixHotFreeMagFindEmptySlotLocked(mag, singleNuma, curTail,
                                                &dstIdx)) {
            break;
        }
        uint32_t sid = freeHotBitmapPopLowestLocked(heap, committed);
        if (sid == UINT32_MAX) {
            break;
        }
        HelixFreqSketch_Increment(&heap->decayChurnSketch, sid);
        atomic_store_explicit(&mag->slots[dstIdx], sid, memory_order_release);
        curTail = singleNuma ? (curTail + 1U) : (dstIdx + 1U);
        staged++;
    }
    if (staged > 0U) {
        atomic_store_explicit(&mag->tail, curTail, memory_order_release);
        atomic_fetch_add_explicit(&mag->count, staged, memory_order_release);
        atomic_fetch_add_explicit(&mag->refillBatches, 1ULL,
                                  memory_order_relaxed);
        atomic_fetch_add_explicit(&mag->directSupplyCount, (uint64_t)staged,
                                  memory_order_relaxed);
    }

    if (heap->decayWheel.nodes != NULL) {
        uint64_t nowNs = helixMonotonicNowNs();
        uint64_t baseNs = (nowNs > heap->decayWheel.currentNs)
                              ? nowNs
                              : heap->decayWheel.currentNs;
        if (heap->decayWheel.scheduledCount == 0U &&
            baseNs > heap->decayWheel.currentNs) {
            heap->decayWheel.currentNs = baseNs;
        }
        for (uint32_t k = 0U; k < count; k++) {
            uint32_t rId = ids[k];
            if (heap->regions[rId].decayState != HELIX_REGION_DECAY_DIRTY) {
                continue;
            }
            if ((heap->freeHotBitmap[rId >> 6] & (1ULL << (rId & 63U))) ==
                0ULL) {
                continue;
            }
            uint8_t ticks = helixDecayGraceTicksLocked(heap, committed, rId);
            uint64_t delayNs = (uint64_t)ticks * HELIX_IDLE_DECAY_INTERVAL_NS;
            uint64_t expireNs = (delayNs > UINT64_MAX - baseNs)
                                    ? UINT64_MAX
                                    : (baseNs + delayNs);
            HelixDecayWheel_Schedule(&heap->decayWheel, rId, expireNs,
                                     ticks > 2U);
        }
    }
#endif
}

static HelixRegion *
helixTryAllocRegionFromHotMag(HelixHeap *heap, HelixActiveRegionPool *pool,
                              uint32_t stripeIdx, HelixRegionState newState,
                              uint8_t age, size_t minAvailBytes,
                              HelixReserveMode reserveMode, bool useLeaf) {
#ifdef SCALANATIVE_GC_HELIX_NO_MMU
    (void)heap;
    (void)pool;
    (void)stripeIdx;
    (void)newState;
    (void)age;
    (void)minAvailBytes;
    (void)reserveMode;
    (void)useLeaf;
    return NULL;
#else
    if (newState != HELIX_REGION_YOUNG &&
        newState != HELIX_REGION_YOUNG_SURVIVOR &&
        (newState != HELIX_REGION_OLD ||
         atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                              memory_order_relaxed) > 0ULL)) {
        return NULL;
    }
    if (reserveMode != HELIX_RESERVE_NONE &&
        !helixReserveModeIsGc(reserveMode)) {
        return NULL;
    }
    HelixHotFreeMag *mag = &heap->hotFreeMag;
    if (atomic_load_explicit(&mag->count, memory_order_acquire) == 0U ||
        atomic_load_explicit(&mag->draining, memory_order_acquire) != 0U ||
        atomic_load_explicit(&heap->nocacheEnabled, memory_order_acquire) ||
        atomic_load_explicit(&heap->quarantineCap, memory_order_acquire) !=
            0U) {
        return NULL;
    }

    uint32_t stripeBit = 0U;
    bool holdsStripeBit = false;
    uint32_t expectedSlot = UINT32_MAX;
    if (pool != NULL) {
        uint32_t curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        if (helixIsRegionEligibleForPoolEx(heap, curId, newState, age,
                                           useLeaf)) {
            HelixRegion *existing = &heap->regions[curId];
            uintptr_t curTop =
                atomic_load_explicit(&existing->top, memory_order_relaxed);
            uintptr_t curEnd =
                HelixRegion_End(heap->heapBase, heap->regionShift, curId);
            if (curEnd > curTop && (size_t)(curEnd - curTop) >= minAvailBytes) {
                return existing;
            }
        }
        stripeBit = (uint32_t)1U << (stripeIdx & 31U);
        uint32_t prevMask = atomic_fetch_or_explicit(
            &pool->stripeRefillMask, stripeBit, memory_order_acquire);
        if ((prevMask & stripeBit) != 0U) {
            // Peer thread is executing the ~40 ns lock-free install on this
            // exact stripe; spin briefly and reuse without touching regionLock.
            for (uint32_t spin = 0U; spin < 64U; spin++) {
                if ((atomic_load_explicit(&pool->stripeRefillMask,
                                          memory_order_acquire) &
                     stripeBit) == 0U) {
                    break;
                }
                Helix_CpuPause();
            }
            curId = atomic_load_explicit(&pool->slots[stripeIdx],
                                         memory_order_acquire);
            if (helixIsRegionEligibleForPoolEx(heap, curId, newState, age,
                                               useLeaf)) {
                HelixRegion *existing = &heap->regions[curId];
                uintptr_t curTop =
                    atomic_load_explicit(&existing->top, memory_order_relaxed);
                uintptr_t curEnd =
                    HelixRegion_End(heap->heapBase, heap->regionShift, curId);
                if (curEnd > curTop &&
                    (size_t)(curEnd - curTop) >= minAvailBytes) {
                    return existing;
                }
            }
            return NULL;
        }
        holdsStripeBit = true;
        curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        if (helixIsRegionEligibleForPoolEx(heap, curId, newState, age,
                                           useLeaf)) {
            HelixRegion *existing = &heap->regions[curId];
            uintptr_t curTop =
                atomic_load_explicit(&existing->top, memory_order_relaxed);
            uintptr_t curEnd =
                HelixRegion_End(heap->heapBase, heap->regionShift, curId);
            if (curEnd > curTop && (size_t)(curEnd - curTop) >= minAvailBytes) {
                atomic_fetch_and_explicit(&pool->stripeRefillMask, ~stripeBit,
                                          memory_order_release);
                return existing;
            }
        }
        expectedSlot = curId;
    }

    // Strict C11 `seq_cst` Dekker entry: publish `activePoppers++` BEFORE
    // checking `draining` so `HelixHeap_DrainHotFreeMagLocked` cannot overlap.
    atomic_fetch_add_explicit(&mag->activePoppers, 1U, memory_order_seq_cst);
    if (UNLIKELY(
            atomic_load_explicit(&mag->draining, memory_order_seq_cst) != 0U ||
            atomic_load_explicit(&heap->nocacheEnabled, memory_order_acquire) ||
            atomic_load_explicit(&heap->quarantineCap, memory_order_acquire) !=
                0U)) {
        atomic_fetch_sub_explicit(&mag->activePoppers, 1U,
                                  memory_order_seq_cst);
        if (holdsStripeBit) {
            atomic_fetch_and_explicit(&pool->stripeRefillMask, ~stripeBit,
                                      memory_order_release);
        }
        return NULL;
    }

    // Ticket-Before-Reserve: acquire 1 exclusive `mag->count` ticket BEFORE
    // decrementing `freeRegionCount` so total concurrent decrements across
    // bitmaps and magazine can never underflow `freeRegionCount`.
    uint32_t curMag = atomic_load_explicit(&mag->count, memory_order_acquire);
    bool gotTicket = false;
    while (curMag > 0U) {
        if (atomic_compare_exchange_weak_explicit(
                &mag->count, &curMag, curMag - 1U, memory_order_acq_rel,
                memory_order_acquire)) {
            gotTicket = true;
            break;
        }
    }
    if (!gotTicket) {
        atomic_fetch_sub_explicit(&mag->activePoppers, 1U,
                                  memory_order_seq_cst);
        if (holdsStripeBit) {
            atomic_fetch_and_explicit(&pool->stripeRefillMask, ~stripeBit,
                                      memory_order_release);
        }
        return NULL;
    }

    uint32_t minFree = helixReserveModeIsGc(reserveMode)
                           ? 0U
                           : HelixHeap_EffectiveMutatorMinFree(heap);
    uint32_t curFree =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_acquire);
    bool reservedFree = false;
    while (curFree > minFree) {
        if (atomic_compare_exchange_weak_explicit(
                &heap->freeRegionCount, &curFree, curFree - 1U,
                memory_order_acq_rel, memory_order_acquire)) {
            reservedFree = true;
            break;
        }
    }
    if (!reservedFree) {
        atomic_fetch_add_explicit(&mag->count, 1U, memory_order_release);
        atomic_fetch_sub_explicit(&mag->activePoppers, 1U,
                                  memory_order_seq_cst);
        if (holdsStripeBit) {
            atomic_fetch_and_explicit(&pool->stripeRefillMask, ~stripeBit,
                                      memory_order_release);
        }
        return NULL;
    }
    helixConsumeGcToSpaceReserve(heap, reserveMode, 1U);

    int preferredSlot = -1;
    uint32_t id = UINT32_MAX;
    if (LIKELY(heap->numaNodeCount <= 1U)) {
        // Single-NUMA wait-free O(1) `PBUF_RING` consumer pop:
        // Holding an exclusive `mag->count` ticket guarantees by the
        // Pigeonhole Principle over `mo(count)` & `mo(head)` (`acq_rel`) that
        // `slots[pos]` was published with `release` by the producer strictly
        // before our `fetch_add(&mag->head, 1U, acq_rel)`.
        uint32_t pos =
            atomic_fetch_add_explicit(&mag->head, 1U, memory_order_acq_rel) &
            HELIX_HOT_FREE_MAG_MASK;
        id = atomic_exchange_explicit(&mag->slots[pos], UINT32_MAX,
                                      memory_order_acq_rel);
        assert(id != UINT32_MAX &&
               "hotFreeMag single-NUMA ring slot empty despite valid ticket");
    } else {
        if (pool != NULL) {
            uint32_t curStripes =
                atomic_load_explicit(&pool->stripeCount, memory_order_relaxed);
            preferredSlot = (int)HelixPolicy_NumaSlotForStripe(
                stripeIdx, curStripes, heap->numaNodeCount);
        } else {
            preferredSlot =
                HelixHeap_CurrentNumaSlot(heap, (uintptr_t)&preferredSlot);
        }
        uint32_t startSlot =
            (uint32_t)(((uintptr_t)&startSlot >> 6) ^ ((uintptr_t)pool >> 7) ^
                       (stripeIdx * 7U)) &
            HELIX_HOT_FREE_MAG_MASK;
        if (preferredSlot >= 0) {
            uint32_t wantSlot = (uint32_t)preferredSlot % heap->numaNodeCount;
            for (uint32_t k = 0U; k < HELIX_HOT_FREE_MAG_CAP; k++) {
                uint32_t idx = (startSlot + k) & HELIX_HOT_FREE_MAG_MASK;
                uint32_t peek = atomic_load_explicit(&mag->slots[idx],
                                                     memory_order_acquire);
                if (peek != UINT32_MAX &&
                    HelixPolicy_NumaSlotForRegion(peek, heap->numaBlockShift,
                                                  heap->numaNodeCount) ==
                        wantSlot) {
                    if (atomic_compare_exchange_strong_explicit(
                            &mag->slots[idx], &peek, UINT32_MAX,
                            memory_order_acq_rel, memory_order_relaxed)) {
                        id = peek;
                        break;
                    }
                }
            }
        }
        // Guaranteed bounded convergence: holding a `mag->count` ticket while
        // `activePoppers >= 1` blocks `Drain`, and `Refill` publishes
        // `slots[s]` before incrementing `count`, so >= 1 occupied slot always
        // remains.
        while (id == UINT32_MAX) {
            for (uint32_t k = 0U; k < HELIX_HOT_FREE_MAG_CAP; k++) {
                uint32_t idx = (startSlot + k) & HELIX_HOT_FREE_MAG_MASK;
                if (atomic_load_explicit(&mag->slots[idx],
                                         memory_order_acquire) != UINT32_MAX) {
                    uint32_t got = atomic_exchange_explicit(
                        &mag->slots[idx], UINT32_MAX, memory_order_acq_rel);
                    if (got != UINT32_MAX) {
                        id = got;
                        break;
                    }
                }
            }
        }
    }
    helixAccountNumaPop(heap, preferredSlot, id);

    HelixRegion *r = &heap->regions[id];
    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, id);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_release);
    if (HelixHeap_HasOldMetadata(heap) &&
        heap->oldPhase4YoungLimitOff != NULL) {
        atomic_store_explicit(&heap->oldPhase4YoungLimitOff[id], 0U,
                              memory_order_release);
    }
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, age, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    uint32_t initFlags =
        useLeaf ? HELIX_REGION_FLAG_LEAF : HELIX_REGION_FLAG_NONE;
    HelixRegion_ResetLifecycleFlags(r, initFlags, memory_order_release);
    atomic_store_explicit(&r->bitmapState,
                          (newState == HELIX_REGION_YOUNG)
                              ? HELIX_BM_ANCHORS_ONLY
                              : HELIX_BM_FULL,
                          memory_order_relaxed);
    // Conservative superset order (Inactive -> Active): set summary bitmap bits
    // BEFORE publishing active `r->state`.
#ifdef GC_ASSERTIONS
    assert(atomic_load_explicit(&r->state, memory_order_relaxed) ==
           HELIX_REGION_FREE);
#endif
    helixUpdateRegionBitmaps(heap, id, newState, initFlags);
    atomic_store_explicit(&r->state, (int)newState, memory_order_release);
    HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE, newState);
    if (newState == HELIX_REGION_YOUNG) {
        atomic_fetch_add_explicit(&heap->youngAllocatedRegions, 1,
                                  memory_order_relaxed);
        if (atomic_load_explicit(&heap->youngBurstStartNs,
                                 memory_order_relaxed) == 0ULL) {
            uint64_t zeroNs = 0ULL;
            (void)atomic_compare_exchange_strong_explicit(
                &heap->youngBurstStartNs, &zeroNs, Time_current_nanos(),
                memory_order_release, memory_order_relaxed);
        }
    }

    atomic_fetch_sub_explicit(&mag->activePoppers, 1U, memory_order_seq_cst);
    if (holdsStripeBit) {
        (void)atomic_compare_exchange_strong_explicit(
            &pool->slots[stripeIdx], &expectedSlot, id, memory_order_acq_rel,
            memory_order_relaxed);
        atomic_fetch_and_explicit(&pool->stripeRefillMask, ~stripeBit,
                                  memory_order_release);
    }
    atomic_fetch_add_explicit(&mag->popHits, 1ULL, memory_order_relaxed);
    return r;
#endif
}

HelixRegion *helix_allocRegionForPoolModeEx(
    HelixHeap *heap, HelixActiveRegionPool *pool, uint32_t stripeIdx,
    HelixRegionState newState, uint8_t age, size_t minAvailBytes,
    HelixReserveMode reserveMode, bool allowGrow, bool isLeaf) {
    bool useLeaf = (isLeaf && (newState == HELIX_REGION_OLD ||
                               newState == HELIX_REGION_YOUNG));
    // Lock-free hot DIRTY magazine fast path: bypasses global `regionLock`
    // across 16-64 core TLAB/PLAB refills with per-stripe anti-orphan guard.
    HelixRegion *fastRegion =
        helixTryAllocRegionFromHotMag(heap, pool, stripeIdx, newState, age,
                                      minAvailBytes, reserveMode, useLeaf);
    if (LIKELY(fastRegion != NULL)) {
        return fastRegion;
    }
    int preferredSlot = -1;
    if (heap->numaNodeCount > 1U) {
        if (pool != NULL) {
            uint32_t curStripes =
                atomic_load_explicit(&pool->stripeCount, memory_order_relaxed);
            preferredSlot = (int)HelixPolicy_NumaSlotForStripe(
                stripeIdx, curStripes, heap->numaNodeCount);
        } else {
            preferredSlot =
                HelixHeap_CurrentNumaSlot(heap, (uintptr_t)&preferredSlot);
        }
    }
    bool kickOldAfterUnlock = false;
    uint32_t grownAdded = 0U;
    size_t grownNextBytes = 0U;
    uint32_t numaBindStart = 0U;
    uint32_t numaBindCount = 0U;
    bool waitedForYoung = false;
    bool retriedHotMagRace = false;
    bool fromReclaimSteal = false;
    uint32_t id = UINT32_MAX;
retry_alloc_region:
    grownAdded = 0U;
    grownNextBytes = 0U;
    numaBindStart = 0U;
    numaBindCount = 0U;
    fromReclaimSteal = false;
    mutex_lock(&heap->regionLock);
    // Anti-Orphan Region Race guard: re-check the target active stripe under
    // regionLock before consuming a fresh free region. If a peer thread just
    // installed a new region with room for `minAvailBytes`, reuse it instead
    // of stranding N freshly allocated regions during concurrent bursts.
    if (pool != NULL) {
        uint32_t curId =
            atomic_load_explicit(&pool->slots[stripeIdx], memory_order_acquire);
        if (helixIsRegionEligibleForPoolEx(heap, curId, newState, age,
                                           useLeaf)) {
            HelixRegion *existing = &heap->regions[curId];
            uintptr_t curTop =
                atomic_load_explicit(&existing->top, memory_order_relaxed);
            uintptr_t curEnd =
                HelixRegion_End(heap->heapBase, heap->regionShift, curId);
            if (curEnd > curTop && (size_t)(curEnd - curTop) >= minAvailBytes) {
                mutex_unlock(&heap->regionLock);
                return existing;
            }
        }
    }
    uint32_t freeCount =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    bool effectiveAllowReserve =
        helixReserveModeAllowedLocked(heap, reserveMode);
    uint32_t minFree =
        effectiveAllowReserve ? 0U : HelixHeap_EffectiveMutatorMinFree(heap);
    // Wave K2: On-demand single-region reclaim steal (lazy page-reclaim
    // design). Strictly gated to `Managed` mutator allocations
    // (`HELIX_RESERVE_NONE` / `HELIX_RESERVE_MUTATOR_DIP`) so `Unmanaged` or GC
    // worker callers never run `ClearRegionMetadata` / region activation
    // concurrently with STW. When `freeCount <= minFree` and deferred
    // RECLAIMING regions are queued, pop 1 hot region in O(1), clear its
    // metadata outside regionLock (~1-2 us, safepoint-free), and activate
    // directly into `newState` without growing committedRegions or waiting for
    // serial deferred reclaim. Strictly preserves GC To-Space reserve
    // (`freeCount + totalReclaimQueued > minFree`) and bypasses when quarantine
    // poisoning is enabled (`quarantineCap > 0`).
    MutatorThread *stealSelf = currentMutatorThread;
    bool callerIsManagedMutator =
        (stealSelf != NULL &&
         atomic_load_explicit(&stealSelf->state, memory_order_relaxed) ==
             GC_MutatorThreadState_Managed &&
         (reserveMode == HELIX_RESERVE_NONE ||
          reserveMode == HELIX_RESERVE_MUTATOR_DIP));
    bool canStealQueuedReclaim =
        callerIsManagedMutator &&
        !atomic_load_explicit(&HelixSynchronizer_stopThreads,
                              memory_order_relaxed) &&
        !atomic_load_explicit(&HelixSynchronizer_ttspActive,
                              memory_order_relaxed);
    uint32_t totalReclaimQueued =
        heap->reclaimYoungQueuedCount + heap->reclaimOldQueuedCount;
    if (canStealQueuedReclaim && freeCount <= minFree &&
        totalReclaimQueued > 0U &&
        (uint64_t)freeCount + (uint64_t)totalReclaimQueued >
            (uint64_t)minFree &&
        atomic_load_explicit(&heap->quarantineCap, memory_order_acquire) ==
            0U) {
        bool stealClearOld = false;
        uint32_t stealId =
            helixReclaimQueuePopAnyOneLocked(heap, &stealClearOld);
        if (stealId != HELIX_RECLAIM_POP_NONE) {
            assert(heap->reclaimingDeferredCount >= 1U);
            heap->reclaimingDeferredCount--;
            heap->reclaimingTransientCount++;
            atomic_fetch_add_explicit(&heap->reclaimStealsInFlight, 1U,
                                      memory_order_acq_rel);
            mutex_unlock(&heap->regionLock);

            HelixHeap_ClearRegionMetadata(heap, stealId, stealClearOld);

            mutex_lock(&heap->regionLock);
            assert(heap->reclaimingTransientCount >= 1U);
            heap->reclaimingTransientCount--;
            if (UNLIKELY(atomic_load_explicit(&heap->quarantineCap,
                                              memory_order_acquire) > 0U)) {
                // Quarantine was enabled concurrently while clearing metadata:
                // hand the region back to the quarantine ring instead of
                // bypassing quarantine poisoning.
                heap->reclaimingDeferredCount++;
                mutex_unlock(&heap->regionLock);
                HelixVerify_ReleaseOrQuarantineBatch(heap, &stealId, 1U);
                atomic_fetch_sub_explicit(&heap->reclaimStealsInFlight, 1U,
                                          memory_order_release);
                goto retry_alloc_region;
            }
            if (pool != NULL) {
                uint32_t curId = atomic_load_explicit(&pool->slots[stripeIdx],
                                                      memory_order_acquire);
                if (helixIsRegionEligibleForPoolEx(heap, curId, newState, age,
                                                   useLeaf)) {
                    HelixRegion *existing = &heap->regions[curId];
                    uintptr_t curTop = atomic_load_explicit(
                        &existing->top, memory_order_relaxed);
                    uintptr_t curEnd = HelixRegion_End(
                        heap->heapBase, heap->regionShift, curId);
                    if (curEnd > curTop &&
                        (size_t)(curEnd - curTop) >= minAvailBytes) {
                        atomic_store_explicit(&heap->regions[stealId].state,
                                              HELIX_REGION_FREE,
                                              memory_order_release);
                        helixFreeBitmapAddLocked(heap, stealId);
                        atomic_fetch_add_explicit(&heap->freeRegionCount, 1,
                                                  memory_order_release);
                        atomic_fetch_sub_explicit(&heap->reclaimStealsInFlight,
                                                  1U, memory_order_release);
                        atomic_fetch_add_explicit(&heap->reclaimOnDemandSteals,
                                                  1ULL, memory_order_relaxed);
                        mutex_unlock(&heap->regionLock);
                        return existing;
                    }
                }
            }
            id = stealId;
            fromReclaimSteal = true;
            atomic_fetch_add_explicit(&heap->reclaimOnDemandSteals, 1ULL,
                                      memory_order_relaxed);
            goto activate_region_locked;
        }
    }
    if (freeCount <= minFree) {
        if (UNLIKELY(heap->quarantineCount > 0U)) {
            mutex_unlock(&heap->regionLock);
            if (HelixVerify_FlushQuarantine(heap) > 0U) {
                goto retry_alloc_region;
            }
            mutex_lock(&heap->regionLock);
            freeCount = atomic_load_explicit(&heap->freeRegionCount,
                                             memory_order_relaxed);
        }
    }
    if (freeCount <= minFree) {
        if (!allowGrow) {
            mutex_unlock(&heap->regionLock);
            return NULL;
        }
        uint32_t curCommitted =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t minKeep = (uint32_t)(heap->minHeapSize >> heap->regionShift);
        // When a Young GC is already in flight (about to free dozens of regions
        // within a few ms), wait one bounded slice outside regionLock before
        // expanding committedRegions by +25% so burst churn (e.g. 1M+ virtual
        // threads) stays flat in RSS instead of ratcheting heap size upward:
        // - >= 2x initial heap: wait for ephemeral workloads (<35% survival).
        // - >= 4x initial heap: also wait for mixed-survival bursts (<65%
        //   survival) where the in-flight Young GC will reclaim >35% of CSet.
        uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
        uint64_t survEwma = atomic_load_explicit(&heap->youngSurvivalPermille,
                                                 memory_order_relaxed);
        bool epsMode = HelixMemoryControl_IsEpsilon(&heap->memCtrl);
        bool youngInFlight =
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
            (eagerLeafR >= 4U &&
             atomic_load_explicit(&heap->bgInitState, memory_order_acquire) ==
                 HELIX_BG_RUNNING &&
             (atomic_load_explicit(&heap->bgYoungRunning,
                                   memory_order_acquire) ||
              atomic_load_explicit(&heap->bgRequestYoung,
                                   memory_order_acquire)));
        bool shouldWaitForYoung =
            !epsMode && ((curCommitted >= minKeep && eagerLeafR >= 4U &&
                          survEwma < 350ULL) ||
                         (curCommitted >= minKeep * 2U && survEwma < 350ULL) ||
                         (curCommitted >= minKeep * 4U && survEwma < 650ULL));
        if (!waitedForYoung && reserveMode == HELIX_RESERVE_NONE &&
            currentMutatorThread != NULL && shouldWaitForYoung &&
            youngInFlight) {
            waitedForYoung = true;
            mutex_unlock(&heap->regionLock);
            helix_waitBgProgressSlice(heap, 5000000ULL);
            goto retry_alloc_region;
        }
        // Grow directly under regionLock so N concurrent mutators hitting an
        // empty free list perform a single coordinated step (logarithmic
        // startup burst up to softMaxCeiling, gentle +25% steady-state) instead
        // of a thundering-herd N-way exponential expansion.
        uint32_t rawOldR =
            atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
            atomic_load_explicit(&heap->humongousRegionCount,
                                 memory_order_relaxed);
        uint32_t oldR = rawOldR > eagerLeafR ? (rawOldR - eagerLeafR) : 0U;
        if (!epsMode && curCommitted >= minKeep * 4U &&
            oldR >= (curCommitted * 50U) / 100U &&
            !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire)) {
            kickOldAfterUnlock = true;
        }
        uint64_t growAllocRateBps = atomic_load_explicit(
            &heap->youngAllocRateBps, memory_order_relaxed);
        uint64_t growBurstStartNs = atomic_load_explicit(
            &heap->youngBurstStartNs, memory_order_relaxed);
        uint64_t growCurYAlloc = atomic_load_explicit(
            &heap->youngAllocatedRegions, memory_order_relaxed);
        uint64_t growPrevYAlloc = atomic_load_explicit(
            &heap->lastYoungAllocatedRegions, memory_order_relaxed);
        uint64_t growDeltaYR = growCurYAlloc > growPrevYAlloc
                                   ? (growCurYAlloc - growPrevYAlloc)
                                   : 0ULL;
        if (growBurstStartNs > 0ULL && growDeltaYR >= 4ULL) {
            uint64_t growNowNs = Time_current_nanos();
            // 1 ms floor avoids sub-ms noise on 4 rapid startup TLABs while
            // catching <1s post-idle bursts before Young GC #1 finishes.
            uint64_t liveWinNs = HelixPolicy_ActiveBurstElapsedNs(
                growNowNs, growBurstStartNs, growBurstStartNs, 1000000ULL);
            uint64_t liveBytes =
                (growDeltaYR <= (UINT64_MAX / (uint64_t)heap->regionSize))
                    ? (growDeltaYR * (uint64_t)heap->regionSize)
                    : UINT64_MAX;
            uint64_t liveRateBps =
                (liveBytes <= (UINT64_MAX / 1000000000ULL))
                    ? ((liveBytes * 1000000000ULL) / liveWinNs)
                    : ((liveBytes / liveWinNs) * 1000000000ULL);
            if (liveRateBps > growAllocRateBps) {
                growAllocRateBps = liveRateBps;
            }
        }
        HelixGrowInput gIn = {
            .curCommitted = curCommitted,
            .softMaxRegions = atomic_load_explicit(
                &heap->memCtrl.softMaxRegions, memory_order_relaxed),
            .softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(&heap->memCtrl),
            .maxRegions = heap->maxRegions,
            .regionSize = heap->regionSize,
            .youngGcCount =
                atomic_load_explicit(&heap->youngGcCount, memory_order_relaxed),
            .youngAllocRateBps = growAllocRateBps,
            .freeHostMemPermille = atomic_load_explicit(
                &heap->memCtrl.freeHostMemPermille, memory_order_relaxed),
            .epsilonMode = epsMode ? 1U : 0U,
        };
        uint32_t growBy = HelixMemoryControl_ComputeGrowRegions(&gIn);
        if (growBy == 0U ||
            !tryGrowLocked(heap, growBy, &grownAdded, &grownNextBytes,
                           &numaBindStart, &numaBindCount)) {
            mutex_unlock(&heap->regionLock);
            if (UNLIKELY(numaBindCount > 0U)) {
                helixNumaBindRegionSpan(heap, numaBindStart, numaBindCount);
            }
            if (kickOldAfterUnlock) {
                HelixHeap_RequestAsyncGC(heap, false, true);
            }
            return NULL;
        }
        if (pool != NULL && heap->numaNodeCount > 1U) {
            uint32_t curStripes =
                atomic_load_explicit(&pool->stripeCount, memory_order_relaxed);
            preferredSlot = (int)HelixPolicy_NumaSlotForStripe(
                stripeIdx, curStripes, heap->numaNodeCount);
        }
        freeCount =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        effectiveAllowReserve =
            helixReserveModeAllowedLocked(heap, reserveMode);
        minFree = effectiveAllowReserve
                      ? 0U
                      : HelixHeap_EffectiveMutatorMinFree(heap);
        if (freeCount <= minFree) {
            mutex_unlock(&heap->regionLock);
            if (UNLIKELY(numaBindCount > 0U)) {
                helixNumaBindRegionSpan(heap, numaBindStart, numaBindCount);
            }
            if (grownAdded > 0U) {
                helixLogHeapGrewDebugSafe(grownAdded, grownNextBytes);
            }
            if (kickOldAfterUnlock) {
                HelixHeap_RequestAsyncGC(heap, false, true);
            }
            return NULL;
        }
    }

    uint32_t curCommitted =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    id = freeBitmapPopForStateSlotLocked(heap, curCommitted, newState,
                                         preferredSlot);
    if (UNLIKELY(id == UINT32_MAX)) {
        if (!retriedHotMagRace) {
            retriedHotMagRace = true;
            mutex_unlock(&heap->regionLock);
            if (UNLIKELY(numaBindCount > 0U)) {
                helixNumaBindRegionSpan(heap, numaBindStart, numaBindCount);
            }
            if (grownAdded > 0U) {
                helixLogHeapGrewDebugSafe(grownAdded, grownNextBytes);
            }
            goto retry_alloc_region;
        }
        mutex_unlock(&heap->regionLock);
        if (UNLIKELY(numaBindCount > 0U)) {
            helixNumaBindRegionSpan(heap, numaBindStart, numaBindCount);
        }
        if (grownAdded > 0U) {
            helixLogHeapGrewDebugSafe(grownAdded, grownNextBytes);
        }
        if (kickOldAfterUnlock) {
            HelixHeap_RequestAsyncGC(heap, false, true);
        }
        return NULL;
    }
activate_region_locked:;
    HelixRegion *r = &heap->regions[id];
    if (r->decayState == HELIX_REGION_DECAY_CLEAN &&
        UNLIKELY(!helix_ensureCleanSpanCommitted(heap, id, 1U))) {
        if (fromReclaimSteal) {
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, id);
            atomic_fetch_add_explicit(&heap->freeRegionCount, 1,
                                      memory_order_release);
            atomic_fetch_sub_explicit(&heap->reclaimStealsInFlight, 1U,
                                      memory_order_release);
        } else {
            helixFreeBitmapAddLocked(heap, id);
        }
        mutex_unlock(&heap->regionLock);
        if (UNLIKELY(numaBindCount > 0U)) {
            helixNumaBindRegionSpan(heap, numaBindStart, numaBindCount);
        }
        return NULL;
    }
    HelixFreqSketch_Increment(&heap->decayChurnSketch, id);
    uint8_t prevDecay = r->decayState;
    r->decayState = HELIX_REGION_DECAY_DIRTY;
    if (!fromReclaimSteal) {
        atomic_fetch_sub_explicit(&heap->freeRegionCount, 1,
                                  memory_order_relaxed);
        helixConsumeGcToSpaceReserve(heap, reserveMode, 1U);
    }

    uintptr_t base = HelixRegion_Base(heap->heapBase, heap->regionShift, id);
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    // Allocate-black during concurrent old marking: TAMS = base so every object
    // allocated into this fresh region is >= TAMS and treated as live.
    atomic_store_explicit(&r->tams, base, memory_order_release);
    if (HelixHeap_HasOldMetadata(heap) &&
        heap->oldPhase4YoungLimitOff != NULL) {
        atomic_store_explicit(&heap->oldPhase4YoungLimitOff[id], 0U,
                              memory_order_release);
    }
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, age, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    uint32_t initFlags =
        useLeaf ? HELIX_REGION_FLAG_LEAF : HELIX_REGION_FLAG_NONE;
    HelixRegion_ResetLifecycleFlags(r, initFlags, memory_order_release);
    atomic_store_explicit(&r->bitmapState,
                          (newState == HELIX_REGION_YOUNG)
                              ? HELIX_BM_ANCHORS_ONLY
                              : HELIX_BM_FULL,
                          memory_order_relaxed);
    // Conservative superset order (Inactive -> Active): set summary bitmap bits
    // BEFORE publishing active `r->state` so concurrent Fast Gear scanners
    // never leap over a freshly activated region.
#ifdef GC_ASSERTIONS
    {
        HelixRegionState prevSt = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        assert(prevSt == HELIX_REGION_FREE ||
               prevSt == HELIX_REGION_RECLAIMING);
    }
#endif
    helixUpdateRegionBitmaps(heap, id, newState, initFlags);
    atomic_store_explicit(&r->state, (int)newState, memory_order_release);
    HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE, newState);
    if (newState == HELIX_REGION_YOUNG) {
        atomic_fetch_add_explicit(&heap->youngAllocatedRegions, 1,
                                  memory_order_relaxed);
        if (atomic_load_explicit(&heap->youngBurstStartNs,
                                 memory_order_relaxed) == 0ULL) {
            uint64_t zeroNs = 0ULL;
            (void)atomic_compare_exchange_strong_explicit(
                &heap->youngBurstStartNs, &zeroNs, Time_current_nanos(),
                memory_order_release, memory_order_relaxed);
        }
    }
    if (pool != NULL &&
        stripeIdx <
            atomic_load_explicit(&pool->stripeCount, memory_order_acquire)) {
        (void)atomic_exchange_explicit(&pool->slots[stripeIdx], id,
                                       memory_order_acq_rel);
    }
    if (fromReclaimSteal) {
        atomic_fetch_sub_explicit(&heap->reclaimStealsInFlight, 1U,
                                  memory_order_release);
    } else {
        helixHotFreeMagRefillLocked(
            heap, atomic_load_explicit(&heap->committedRegions,
                                       memory_order_relaxed));
    }

    mutex_unlock(&heap->regionLock);
    if (UNLIKELY(numaBindCount > 0U)) {
        helixNumaBindRegionSpan(heap, numaBindStart, numaBindCount);
    }
    if (UNLIKELY(grownAdded > 0U)) {
        helixLogHeapGrewDebugSafe(grownAdded, grownNextBytes);
    }
    if (UNLIKELY(kickOldAfterUnlock)) {
        HelixHeap_RequestAsyncGC(heap, false, true);
    }
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    if (reserveMode == HELIX_RESERVE_NONE &&
        UNLIKELY(atomic_load_explicit(&heap->redlineReliefLatched,
                                      memory_order_relaxed))) {
        if (atomic_exchange_explicit(&heap->redlineReliefLatched, false,
                                     memory_order_acq_rel) &&
            atomic_load_explicit(&heap->oldBgInitState, memory_order_acquire) ==
                HELIX_BG_RUNNING) {
            helix_mutex_lock(&heap->bgLock);
            helix_cond_signal(&heap->oldBgWakeCond);
            helix_mutex_unlock(&heap->bgLock);
        }
    }
#endif
#if defined(__APPLE__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (prevDecay == HELIX_REGION_DECAY_MUZZY &&
        (heap->backingStore == NULL ||
         heap->backingStore->supportsPageRelease)) {
        (void)madvise((void *)base, heap->regionSize, MADV_FREE_REUSE);
    }
#else
    (void)prevDecay;
#endif
    return r;
}

HelixRegion *helix_allocRegionModeEx(HelixHeap *heap, HelixRegionState newState,
                                     uint8_t age, HelixReserveMode reserveMode,
                                     bool allowGrow, bool isLeaf) {
    return helix_allocRegionForPoolModeEx(heap, NULL, 0U, newState, age, 0U,
                                          reserveMode, allowGrow, isLeaf);
}

HelixRegion *helix_allocRegionMode(HelixHeap *heap, HelixRegionState newState,
                                   uint8_t age, HelixReserveMode reserveMode,
                                   bool allowGrow) {
    return helix_allocRegionForPoolModeEx(heap, NULL, 0U, newState, age, 0U,
                                          reserveMode, allowGrow, false);
}

HelixRegion *HelixHeap_AllocRegion(HelixHeap *heap, HelixRegionState newState,
                                   uint8_t age, bool allowReserve) {
    return helix_allocRegionMode(
        heap, newState, age,
        allowReserve ? HELIX_RESERVE_GC : HELIX_RESERVE_NONE, true);
}

// Compute the minimal region growth and post-growth feasibility required to
// satisfy a contiguous `span` Humongous allocation plus reserve headroom,
// iterating reserve projection monotonically to exact fixed point as
// `committedRegions` scales up (clamped strictly to `growable`). Shared by
// `HelixHeap_HasContiguousFreeRunEx` and `helix_allocHumongousRegionsMode` for
// a given effective reserve policy (`effectiveAllowReserve`).
static uint32_t helixComputeHumongousGrowByLocked(
    const HelixHeap *heap, uint32_t committed, uint32_t freeCount,
    uint32_t span, uint32_t curMinFree, bool hasCommittedRun,
    uint32_t trailingFree, bool effectiveAllowReserve, bool *outFeasible) {
    uint32_t growable =
        heap->maxRegions > committed ? (heap->maxRegions - committed) : 0U;
    uint32_t postMinFree = curMinFree;
    uint32_t contigDeficit =
        hasCommittedRun ? 0U
                        : (span > trailingFree ? (span - trailingFree) : 0U);
    uint32_t growBy = span > 4U ? span : 4U;
    if (contigDeficit > growBy) {
        growBy = contigDeficit;
    }
    if (growBy > growable) {
        growBy = growable;
    }
    // `postMinFree` increases strictly on each non-terminating iteration and is
    // bounded above by `MinFreeReserveForCommitted(heap, heap->maxRegions)`, so
    // the loop always terminates at an exact fixed point where `growBy` matches
    // the final `postMinFree`.
    for (;;) {
        uint64_t needTotal = (uint64_t)span + (uint64_t)postMinFree;
        if (needTotal > (uint64_t)freeCount) {
            uint64_t headroomDeficit = needTotal - (uint64_t)freeCount;
            if (headroomDeficit > (uint64_t)growBy) {
                growBy = (headroomDeficit >= (uint64_t)growable)
                             ? growable
                             : (uint32_t)headroomDeficit;
            }
        }
        if (effectiveAllowReserve || growable == 0U) {
            break;
        }
        uint32_t projectedCommitted = committed + growBy;
        uint32_t scaledRes =
            HelixHeap_MinFreeReserveForCommitted(heap, projectedCommitted);
        if (scaledRes <= postMinFree) {
            break;
        }
        postMinFree = scaledRes;
    }
    if (outFeasible != NULL) {
        uint32_t totalFreeAfterGrow = freeCount + growBy;
        bool hasContigAfterGrow =
            hasCommittedRun || (trailingFree + growBy >= span);
        *outFeasible = growBy > 0U && hasContigAfterGrow &&
                       totalFreeAfterGrow >= span &&
                       (totalFreeAfterGrow - span) >= postMinFree;
    }
    return growBy;
}

bool HelixHeap_HasContiguousFreeRunEx(HelixHeap *heap, uint32_t span,
                                      bool allowReserve) {
    if (span == 0U || span > heap->maxRegions) {
        return false;
    }
    mutex_lock(&heap->regionLock);
    HelixHeap_DrainHotFreeMagLocked(heap);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t freeCount =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t minFree =
        allowReserve ? 0U : HelixHeap_EffectiveMutatorMinFree(heap);
    bool hasHeadroom = (freeCount >= span && (freeCount - span) >= minFree);
    uint32_t committedRun = freeBitmapFindRunLocked(heap, committed, span);
    bool found = hasHeadroom && (committedRun != UINT32_MAX);
    if (!found && committed < heap->maxRegions) {
        uint32_t trailingFree = 0U;
        if (committedRun == UINT32_MAX) {
            while (trailingFree < committed &&
                   atomic_load_explicit(
                       &heap->regions[committed - 1U - trailingFree].state,
                       memory_order_relaxed) == HELIX_REGION_FREE) {
                trailingFree++;
            }
        }
        bool feasible = false;
        (void)helixComputeHumongousGrowByLocked(
            heap, committed, freeCount, span, minFree,
            committedRun != UINT32_MAX, trailingFree, allowReserve, &feasible);
        found = feasible;
    }
    mutex_unlock(&heap->regionLock);
    return found;
}

bool HelixHeap_HasContiguousFreeRun(HelixHeap *heap, uint32_t span) {
    return HelixHeap_HasContiguousFreeRunEx(heap, span, true);
}

uint32_t HelixHeap_CountDisjointFreeRunsEx(HelixHeap *heap, uint32_t span,
                                           bool allowReserve) {
    if (span == 0U || span > heap->maxRegions) {
        return 0U;
    }
    mutex_lock(&heap->regionLock);
    HelixHeap_DrainHotFreeMagLocked(heap);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t freeCount =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t growable =
        heap->maxRegions > committed ? (heap->maxRegions - committed) : 0U;
    uint32_t minFree =
        allowReserve ? 0U : HelixHeap_EffectiveMutatorMinFree(heap);
    uint32_t totalFree = freeCount + growable;
    if (totalFree < span + minFree) {
        mutex_unlock(&heap->regionLock);
        return 0U;
    }
    uint32_t wordLimit = (committed + 63U) >> 6;
    uint32_t runs = 0U;
    uint32_t curLen = 0U;
    for (uint32_t w = 0U; w < wordLimit; w++) {
        uint64_t avail = heap->freeHotBitmap[w] | heap->freeColdBitmap[w];
        uint32_t bitsInWord = (w == wordLimit - 1U && (committed & 63U) != 0U)
                                  ? (committed & 63U)
                                  : 64U;
        if (bitsInWord < 64U) {
            avail &= ((1ULL << bitsInWord) - 1ULL);
        }
        if (avail == 0ULL) {
            curLen = 0U;
            continue;
        }
        if (bitsInWord == 64U && avail == ~0ULL) {
            curLen += 64U;
            runs += curLen / span;
            curLen %= span;
            continue;
        }
        uint32_t bit = 0U;
        while (bit < bitsInWord) {
            uint64_t shifted = avail >> bit;
            if ((shifted & 1ULL) != 0ULL) {
                uint64_t inv = ~shifted;
                uint32_t ones = (inv == 0ULL) ? (bitsInWord - bit)
                                              : (uint32_t)__builtin_ctzll(inv);
                if (bit + ones > bitsInWord) {
                    ones = bitsInWord - bit;
                }
                curLen += ones;
                runs += curLen / span;
                curLen %= span;
                bit += ones;
            } else {
                curLen = 0U;
                if (shifted == 0ULL) {
                    break;
                }
                bit += (uint32_t)__builtin_ctzll(shifted);
            }
        }
    }
    if (growable > 0U) {
        runs += (curLen + growable) / span;
    }
    uint32_t maxByHeadroom = (totalFree - minFree) / span;
    if (runs > maxByHeadroom) {
        runs = maxByHeadroom;
    }
    mutex_unlock(&heap->regionLock);
    return runs;
}

static NOINLINE void helixZeroHumongousSpanBody(HelixHeap *heap,
                                                uint32_t runStart,
                                                uint32_t span, bool anyMuzzy) {
#if defined(__APPLE__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (anyMuzzy && (heap->backingStore == NULL ||
                     heap->backingStore->supportsPageRelease)) {
        uintptr_t startBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, runStart);
        (void)madvise((void *)startBase, (size_t)span * heap->regionSize,
                      MADV_FREE_REUSE);
    }
#else
    (void)anyMuzzy;
#endif
    const size_t zeroChunkBytes = (size_t)256U << 10;
    for (uint32_t k = 0; k < span; k++) {
        HelixRegion *rk = &heap->regions[runStart + k];
        uintptr_t baseK =
            HelixRegion_Base(heap->heapBase, heap->regionShift, rk->id);
        uintptr_t dirtyK =
            atomic_load_explicit(&rk->dirtyLimit, memory_order_acquire);
        if (dirtyK > baseK) {
            size_t zeroBytes = (size_t)(dirtyK - baseK);
            if (zeroBytes > heap->regionSize) {
                zeroBytes = heap->regionSize;
            }
            for (size_t off = 0U; off < zeroBytes; off += zeroChunkBytes) {
                size_t len = zeroBytes - off;
                if (len > zeroChunkBytes) {
                    len = zeroChunkBytes;
                }
                memset((void *)(baseK + off), 0, len);
            }
        }
    }
}

// Level 2 of the Unmanaged Humongous zeroing stack boundary (mirroring
// HelixCollector.c `helixEnterMutatorGcBody`): stays live on the stack across
// the entire zeroing call so `frameTop` (`HELIX_CURRENT_FRAME_ADDRESS()`) lies
// strictly below Level 1's spilled callee-saved registers and strictly above
// Level 3's `helixZeroHumongousSpanBody` + `memset` frames (zero concurrent
// stack read/write race and zero `dirtyK` / `baseK` exposure to STW root
// scanning).
static NOINLINE NO_SANITIZE_ADDRESS void
helixZeroHumongousSpanBoundary(MutatorThread *selfT, HelixHeap *heap,
                               uint32_t runStart, uint32_t span,
                               bool anyMuzzy) {
    intptr_t frameTop = HELIX_CURRENT_FRAME_ADDRESS();
    assert((frameTop & HELIX_MUTATOR_ADMITTING_TAG) == 0);
    HelixMutatorThread_CaptureAsanFakeStack(selfT);
    atomic_store_explicit(&selfT->stackTop, frameTop, memory_order_release);
    atomic_store_explicit(&selfT->state, GC_MutatorThreadState_Unmanaged,
                          memory_order_release);
    atomic_thread_fence(memory_order_seq_cst);
    if (UNLIKELY(atomic_load_explicit(&HelixSynchronizer_ttspActive,
                                      memory_order_relaxed))) {
        HelixSynchronizer_NotifyMutatorSafepoint(selfT);
    }
    helixZeroHumongousSpanBody(heap, runStart, span, anyMuzzy);
    HelixMutatorThread_Admit(selfT);
    // Prevent sibling/tail-call optimization of `Admit` so Level 2's frame
    // stays live until `selfT->stackTop` is cleared back to Managed (0).
    atomic_signal_fence(memory_order_seq_cst);
}

// Level 1 of the Unmanaged Humongous zeroing stack boundary: captures hardware
// callee-saved registers into `selfT->registersBuffer` before invoking Level 2
// and scrubs `registersBuffer` strictly AFTER `Admit` returns to `Managed`
// state (preventing both concurrent STW root loss and tail-call collapse).
static NOINLINE void helixZeroHumongousSpanUnmanaged(HelixHeap *heap,
                                                     uint32_t runStart,
                                                     uint32_t span,
                                                     bool anyMuzzy) {
    MutatorThread *selfT = currentMutatorThread;
    if (selfT != NULL &&
        atomic_load_explicit(&selfT->state, memory_order_relaxed) ==
            GC_MutatorThreadState_Managed) {
        HelixMutatorThread_PreFlushBeforeUnmanaged(selfT);
        SpillCalleeSavedRegisters();
        RegistersCapture(selfT->registersBuffer);
        helixZeroHumongousSpanBoundary(selfT, heap, runStart, span, anyMuzzy);
        memset(&selfT->registersBuffer, 0, sizeof(selfT->registersBuffer));
    } else {
        helixZeroHumongousSpanBody(heap, runStart, span, anyMuzzy);
    }
}

HelixRegion *helix_allocHumongousRegionsModeEx(HelixHeap *heap, uint32_t span,
                                               HelixReserveMode reserveMode,
                                               bool isLeaf) {
    if (span == 0 || span > heap->maxRegions)
        return NULL;

    // Up to 3 growth rounds plus a guaranteed final post-grow pop attempt.
    bool flushedQuarantine = false;
    bool waitedForYoung = false;
    for (int attempt = 0; attempt < 4; attempt++) {
        mutex_lock(&heap->regionLock);
        HelixHeap_DrainHotFreeMagLocked(heap);
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t freeCount =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        bool effectiveAllowReserve =
            helixReserveModeAllowedLocked(heap, reserveMode);
        uint32_t minFree = effectiveAllowReserve
                               ? 0U
                               : HelixHeap_EffectiveMutatorMinFree(heap);
        bool hasReserveHeadroom =
            (freeCount >= span && (freeCount - span) >= minFree);
        int medNumaSlot =
            HelixHeap_CurrentNumaSlot(heap, (uintptr_t)&flushedQuarantine);
        uint32_t runStart = hasReserveHeadroom
                                ? freeBitmapFindRunSlotLocked(heap, committed,
                                                              span, medNumaSlot)
                                : UINT32_MAX;
        if (runStart != UINT32_MAX) {
            bool anyClean = false;
            for (uint32_t k = 0; k < span; k++) {
                if (heap->regions[runStart + k].decayState ==
                    HELIX_REGION_DECAY_CLEAN) {
                    anyClean = true;
                    break;
                }
            }
            if (anyClean && UNLIKELY(!helix_ensureCleanSpanCommitted(
                                heap, runStart, span))) {
                mutex_unlock(&heap->regionLock);
                return NULL;
            }
            helixFreeBitmapRemoveRangeLocked(heap, runStart, span);
            bool anyMuzzy = false;
            for (uint32_t k = 0; k < span; k++) {
                HelixRegion *r = &heap->regions[runStart + k];
                uint8_t prevDecay = r->decayState;
                if (prevDecay == HELIX_REGION_DECAY_MUZZY) {
                    anyMuzzy = true;
                }
                r->decayState = HELIX_REGION_DECAY_DIRTY;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
                HelixRegionState st = (k == 0) ? HELIX_REGION_HUMONGOUS_START
                                               : HELIX_REGION_HUMONGOUS_CONT;
                // Keep `top = base` until chunked zeroing finishes so any
                // concurrent Init/Final-Mark or Full-STW skips this
                // initializing Humongous span without prematurely reclaiming
                // it, while clearing the first 64 bytes eagerly when dirty.
                if (k == 0) {
                    bool headDirty =
                        (prevDecay != HELIX_REGION_DECAY_CLEAN) ||
                        (atomic_load_explicit(&r->dirtyLimit,
                                              memory_order_acquire) != base);
                    if (headDirty) {
                        memset((void *)base, 0, HELIX_CACHE_LINE_SIZE);
                    }
                }
                atomic_store_explicit(&r->top, base, memory_order_relaxed);
                atomic_store_explicit(&r->tams, base, memory_order_relaxed);
                atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
                atomic_store_explicit(&r->permanentPinCount, 0,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->transientPinCount, 0U,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
                atomic_store_explicit(&r->age, 0, memory_order_relaxed);
                atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
                r->idleCycles = 0;
                r->humongousSpan = (k == 0U) ? span : k;
                uint32_t initFlags =
                    isLeaf ? HELIX_REGION_FLAG_LEAF : HELIX_REGION_FLAG_NONE;
                HelixRegion_ResetLifecycleFlags(r, initFlags,
                                                memory_order_release);
                atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                                      memory_order_relaxed);
                helixUpdateRegionBitmaps(heap, r->id, st, initFlags);
                atomic_store_explicit(&r->state, (int)st, memory_order_release);
                HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE, st);
            }
            HelixRegion *head = &heap->regions[runStart];
            mutex_unlock(&heap->regionLock);
            if (span > HELIX_MEDIUM_SUPER_SPAN &&
                (size_t)span * heap->regionSize >= ((size_t)4U << 20) &&
                heap->numaPolicyMode == HELIX_NUMA_MODE_PREFERRED &&
                heap->numaHumongousInterleave != 0U &&
                helixNumaBindRangeInterleaved(
                    heap,
                    (void *)HelixRegion_Base(heap->heapBase, heap->regionShift,
                                             runStart),
                    (size_t)span * heap->regionSize)) {
                for (uint32_t k = 0U; k < span; k++) {
                    HelixRegion_SetFlag(&heap->regions[runStart + k],
                                        HELIX_REGION_FLAG_NUMA_INTERLEAVED);
                }
            }
            // Switch to Unmanaged via a 3-level NOINLINE stack boundary across
            // MADV_FREE_REUSE + zeroing of recycled dirty prefixes (`r->top ==
            // base` shields this initializing span from every STW phase):
            // 1. Zero TTSP stall even while zeroing 16-64 MiB Humongous spans;
            // 2. Level 3's zeroing frame + `memset` lie strictly below Level
            //    2's published `selfT->stackTop`, eliminating both concurrent
            //    stack read/write races and exposure of `dirtyK`/`baseK`
            //    (`base(region R+1)`) to conservative STW root scanning.
            helixZeroHumongousSpanUnmanaged(heap, runStart, span, anyMuzzy);
            // Strictly after returning to Managed state (`Admit` inside
            // `helixZeroHumongousSpanUnmanaged`) so Init-Old-Mark STW cannot
            // race with stamping `HELIX_REGION_FLAG_YOUNG_EAGER`.
            bool markYoungEager = HelixPolicy_ShouldAllocateYoungEagerLeaf(
                isLeaf, reserveMode == HELIX_RESERVE_NONE,
                atomic_load_explicit(&heap->oldGcActive, memory_order_acquire),
                HelixMemoryControl_IsEpsilon(&heap->memCtrl),
                atomic_load_explicit(&heap->youngEagerLeafCooldownOldGcs,
                                     memory_order_acquire));
            if (markYoungEager) {
                for (uint32_t k = 0U; k < span; k++) {
                    uint32_t idK = runStart + k;
                    HelixRegion *rk = &heap->regions[idK];
                    HelixRegion_SetFlag(rk, HELIX_REGION_FLAG_YOUNG_EAGER);
                    if (LIKELY(heap->youngEagerLeafBitmap != NULL)) {
                        atomic_fetch_or_explicit(
                            &heap->youngEagerLeafBitmap[idK >> 6],
                            1ULL << (idK & 63U), memory_order_acq_rel);
                    }
                }
                atomic_fetch_add_explicit(&heap->youngEagerLeafRegionCount,
                                          span, memory_order_release);
                atomic_fetch_add_explicit(&heap->youngAllocatedRegions,
                                          (uint64_t)span, memory_order_relaxed);
                if (atomic_load_explicit(&heap->youngBurstStartNs,
                                         memory_order_relaxed) == 0ULL) {
                    uint64_t zeroNs = 0ULL;
                    (void)atomic_compare_exchange_strong_explicit(
                        &heap->youngBurstStartNs, &zeroNs, Time_current_nanos(),
                        memory_order_release, memory_order_relaxed);
                }
            }
            for (uint32_t k = 0; k < span; k++) {
                HelixRegion *rk = &heap->regions[runStart + k];
                uintptr_t baseK =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, rk->id);
                atomic_store_explicit(&rk->top, baseK + heap->regionSize,
                                      memory_order_release);
            }
            if (reserveMode == HELIX_RESERVE_NONE && !markYoungEager) {
                atomic_fetch_add_explicit(&heap->directOldAllocBytes,
                                          (uint64_t)span *
                                              (uint64_t)heap->regionSize,
                                          memory_order_relaxed);
                if (atomic_load_explicit(&heap->directOldBurstStartNs,
                                         memory_order_relaxed) == 0ULL) {
                    uint64_t zeroNs = 0ULL;
                    (void)atomic_compare_exchange_strong_explicit(
                        &heap->directOldBurstStartNs, &zeroNs,
                        Time_current_nanos(), memory_order_release,
                        memory_order_relaxed);
                }
            }
            return head;
        }
        if (UNLIKELY(!flushedQuarantine && heap->quarantineCount > 0U)) {
            mutex_unlock(&heap->regionLock);
            flushedQuarantine = true;
            if (HelixVerify_FlushQuarantine(heap) > 0U) {
                attempt--;
                continue;
            }
            mutex_lock(&heap->regionLock);
        }
        if (attempt == 3 || committed >= heap->maxRegions) {
            mutex_unlock(&heap->regionLock);
            return NULL;
        }
        if (!waitedForYoung && isLeaf && reserveMode == HELIX_RESERVE_NONE &&
            !HelixMemoryControl_IsEpsilon(&heap->memCtrl) &&
            currentMutatorThread != NULL) {
            uint32_t minKeep =
                (uint32_t)(heap->minHeapSize >> heap->regionShift);
            uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
            uint64_t survEwma = atomic_load_explicit(
                &heap->youngSurvivalPermille, memory_order_relaxed);
            bool bgRunning =
                atomic_load_explicit(&heap->bgInitState,
                                     memory_order_acquire) == HELIX_BG_RUNNING;
            bool youngInFlight =
                atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire) ||
                (bgRunning && (atomic_load_explicit(&heap->bgYoungRunning,
                                                    memory_order_acquire) ||
                               atomic_load_explicit(&heap->bgRequestYoung,
                                                    memory_order_acquire)));
            bool shouldWaitForYoung =
                (committed >= minKeep && eagerLeafR >= span &&
                 survEwma < 350ULL) ||
                ((uint64_t)committed >= (uint64_t)minKeep * 2ULL &&
                 survEwma < 350ULL) ||
                ((uint64_t)committed >= (uint64_t)minKeep * 4ULL &&
                 survEwma < 650ULL);
            if (youngInFlight && shouldWaitForYoung) {
                waitedForYoung = true;
                mutex_unlock(&heap->regionLock);
                helix_waitBgProgressSliceForSpan(heap, 5000000ULL, span);
                attempt--;
                continue;
            }
        }
        uint32_t committedRun =
            hasReserveHeadroom ? UINT32_MAX
                               : freeBitmapFindRunLocked(heap, committed, span);
        uint32_t trailingFree = 0U;
        if (committedRun == UINT32_MAX) {
            while (trailingFree < committed &&
                   atomic_load_explicit(
                       &heap->regions[committed - 1U - trailingFree].state,
                       memory_order_relaxed) == HELIX_REGION_FREE) {
                trailingFree++;
            }
        }
        bool feasible = false;
        uint32_t growBy = helixComputeHumongousGrowByLocked(
            heap, committed, freeCount, span, minFree,
            committedRun != UINT32_MAX, trailingFree, effectiveAllowReserve,
            &feasible);
        mutex_unlock(&heap->regionLock);

        if (!feasible || !HelixHeap_TryGrow(heap, growBy)) {
            return NULL;
        }
    }
    return NULL;
}

HelixRegion *helix_allocHumongousRegionsMode(HelixHeap *heap, uint32_t span,
                                             HelixReserveMode reserveMode) {
    return helix_allocHumongousRegionsModeEx(heap, span, reserveMode, false);
}

HelixRegion *HelixHeap_AllocHumongousRegionsEx(HelixHeap *heap, uint32_t span,
                                               bool allowReserve) {
    return helix_allocHumongousRegionsModeEx(
        heap, span, allowReserve ? HELIX_RESERVE_GC : HELIX_RESERVE_NONE,
        false);
}

HelixRegion *HelixHeap_AllocHumongousRegions(HelixHeap *heap, uint32_t span) {
    return HelixHeap_AllocHumongousRegionsEx(heap, span, true);
}

// =============================================================================
// 4x Logical Medium Super-Region Allocator (`(regionSize/2, 2*regionSize]`)
// =============================================================================
static void helixRaiseConstituentTops(HelixHeap *heap, uint32_t headId,
                                      uintptr_t ptr, uintptr_t end) {
    uintptr_t superBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, headId);
    uint32_t firstK = (uint32_t)((ptr - superBase) >> heap->regionShift);
    uint32_t lastK = (uint32_t)(((end - 1U) - superBase) >> heap->regionShift);
    if (lastK >= HELIX_MEDIUM_SUPER_SPAN) {
        lastK = HELIX_MEDIUM_SUPER_SPAN - 1U;
    }
    for (uint32_t k = firstK; k <= lastK; k++) {
        HelixRegion *rk = &heap->regions[headId + k];
        uintptr_t rEnd =
            HelixRegion_End(heap->heapBase, heap->regionShift, headId + k);
        uintptr_t wantTop = end < rEnd ? end : rEnd;
        uintptr_t curTop = atomic_load_explicit(&rk->top, memory_order_relaxed);
        while (wantTop > curTop) {
            if (atomic_compare_exchange_weak_explicit(
                    &rk->top, &curTop, wantTop, memory_order_release,
                    memory_order_relaxed)) {
                break;
            }
        }
    }
}

static void helix_returnUntouchedSuperRegion(HelixHeap *heap, uint32_t headId) {
    mutex_lock(&heap->regionLock);
    uint32_t eagerDec = 0U;
    for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
        uint32_t id = headId + k;
        HelixRegion *r = &heap->regions[id];
        if (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER)) {
            eagerDec++;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, id);
        uintptr_t curDirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
        r->decayState = (curDirty > base) ? HELIX_REGION_DECAY_DIRTY
                                          : HELIX_REGION_DECAY_CLEAN;
        r->humongousSpan = 1U;
        HelixRegion_ResetLifecycleFlags(r, HELIX_REGION_FLAG_NONE,
                                        memory_order_release);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_relaxed);
        atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                              memory_order_release);
        helixUpdateRegionBitmaps(heap, id, HELIX_REGION_FREE,
                                 HELIX_REGION_FLAG_NONE);
        HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_OLD,
                                           HELIX_REGION_FREE);
        helixFreeBitmapAddLocked(heap, id);
    }
    if (eagerDec > 0U) {
        atomic_fetch_sub_explicit(&heap->youngEagerLeafRegionCount, eagerDec,
                                  memory_order_release);
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, HELIX_MEDIUM_SUPER_SPAN,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
}

static HelixRegion *
helix_allocMediumSuperRegionMode(HelixHeap *heap, bool isLeaf,
                                 HelixReserveMode reserveMode, bool preZeroAll,
                                 bool allowUnmanagedZero) {
    const uint32_t span = HELIX_MEDIUM_SUPER_SPAN;
    if (heap->maxRegions < span * 4U) {
        return NULL;
    }
    bool flushedQuarantine = false;
    bool waitedForYoung = false;
    for (int attempt = 0; attempt < 4; attempt++) {
        mutex_lock(&heap->regionLock);
        HelixHeap_DrainHotFreeMagLocked(heap);
        uint32_t committed =
            atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
        uint32_t freeCount =
            atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
        bool effectiveAllowReserve =
            helixReserveModeAllowedLocked(heap, reserveMode);
        uint32_t minFree = effectiveAllowReserve
                               ? 0U
                               : HelixHeap_EffectiveMutatorMinFree(heap);
        bool hasReserveHeadroom =
            (freeCount >= span && (freeCount - span) >= minFree);
        // Ephemeral `YOUNG_EAGER_LEAF` 4x super-regions prefer the calling
        // mutator's local NUMA node on multi-socket servers (maximizing local
        // DRAM bandwidth without pinning the high-address tail because they
        // reclaim in Young GC); long-lived Old 4x super-regions stay strictly
        // global LAFF lowest-address first-fit (Invariant #7).
        bool preferNumaLocal = HelixPolicy_ShouldAllocateYoungEagerLeaf(
            isLeaf, reserveMode == HELIX_RESERVE_NONE,
            atomic_load_explicit(&heap->oldGcActive, memory_order_relaxed),
            HelixMemoryControl_IsEpsilon(&heap->memCtrl),
            atomic_load_explicit(&heap->youngEagerLeafCooldownOldGcs,
                                 memory_order_relaxed));
        int superNumaSlot =
            preferNumaLocal
                ? HelixHeap_CurrentNumaSlot(heap, (uintptr_t)&flushedQuarantine)
                : -1;
        uint32_t runStart = hasReserveHeadroom
                                ? freeBitmapFindRunSlotLocked(
                                      heap, committed, span, superNumaSlot)
                                : UINT32_MAX;
        if (runStart != UINT32_MAX) {
            bool anyClean = false;
            for (uint32_t k = 0U; k < span; k++) {
                if (heap->regions[runStart + k].decayState ==
                    HELIX_REGION_DECAY_CLEAN) {
                    anyClean = true;
                    break;
                }
            }
            if (anyClean && UNLIKELY(!helix_ensureCleanSpanCommitted(
                                heap, runStart, span))) {
                mutex_unlock(&heap->regionLock);
                return NULL;
            }
            helixFreeBitmapRemoveRangeLocked(heap, runStart, span);
            bool anyMuzzy = false;
            for (uint32_t k = 0U; k < span; k++) {
                HelixRegion *r = &heap->regions[runStart + k];
                HelixFreqSketch_Increment(&heap->decayChurnSketch,
                                          runStart + k);
                if (r->decayState == HELIX_REGION_DECAY_MUZZY) {
                    anyMuzzy = true;
                }
                r->decayState = HELIX_REGION_DECAY_DIRTY;
                uintptr_t base =
                    HelixRegion_Base(heap->heapBase, heap->regionShift, r->id);
                atomic_store_explicit(&r->top, base, memory_order_relaxed);
                atomic_store_explicit(&r->tams, base, memory_order_relaxed);
                atomic_store_explicit(&r->liveBytes, 0U, memory_order_relaxed);
                atomic_store_explicit(&r->permanentPinCount, 0U,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->transientPinCount, 0U,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->cyclePinned, 0U,
                                      memory_order_relaxed);
                atomic_store_explicit(&r->age, 0U, memory_order_relaxed);
                atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
                r->idleCycles = 0;
                r->humongousSpan = (k == 0U) ? span : k;
                uint32_t flags =
                    (k == 0U ? HELIX_REGION_FLAG_SUPER_HEAD
                             : HELIX_REGION_FLAG_SUPER_CONT) |
                    (isLeaf ? HELIX_REGION_FLAG_LEAF : HELIX_REGION_FLAG_NONE);
                HelixRegion_ResetLifecycleFlags(r, flags, memory_order_release);
                atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                                      memory_order_relaxed);
                // Hold state as HELIX_REGION_RECLAIMING while pre-zeroing
                // outside regionLock in Unmanaged state so no concurrent
                // Final-Mark / Full-STW / TryShrinkTail can reclaim or claim
                // this 4-region span mid-zeroing.
                atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                                      memory_order_release);
            }
            heap->reclaimingTransientCount += span;
            mutex_unlock(&heap->regionLock);

            // Direct mutator allocations (`preZeroAll == true`) pre-zero all 4
            // regions outside STW via the 3-level Unmanaged stack boundary
            // (0 ms TTSP) and clear `dirtyLimit = base` so subsequent mutator
            // bump allocations receive clean zeroed memory.
            // Small enough primitive arrays (`HELIX_MEDIUM_FILL_LAZY_ZERO`) are
            // zeroed one by one later, below the `dirtyLimit` preserved here.
            // Evacuation copies (`preZeroAll == false`, including Managed
            // mutator LVB slow-path calls from `evacuateObjectCore`) overwrite
            // 100% of `[ptr, ptr + size)` via `memcpy`, so skip the redundant
            // 4*regionSize `memset` completely (calling only `MADV_FREE_REUSE`
            // on macOS if any constituent region was `MUZZY`) and preserve
            // `dirtyLimit` — slashing Phase-4 medium DRAM traffic in half and
            // eliminating multi-ms Managed-state TTSP stalls on 2M-8M regions!
            if (preZeroAll) {
                if (allowUnmanagedZero) {
                    helixZeroHumongousSpanUnmanaged(heap, runStart, span,
                                                    anyMuzzy);
                } else {
                    helixZeroHumongousSpanBody(heap, runStart, span, anyMuzzy);
                }
                for (uint32_t k = 0U; k < span; k++) {
                    HelixRegion *rk = &heap->regions[runStart + k];
                    uintptr_t baseK = HelixRegion_Base(
                        heap->heapBase, heap->regionShift, rk->id);
                    atomic_store_explicit(&rk->dirtyLimit, baseK,
                                          memory_order_release);
                }
            } else {
#if defined(__APPLE__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
                if (anyMuzzy && (heap->backingStore == NULL ||
                                 heap->backingStore->supportsPageRelease)) {
                    uintptr_t startBase = HelixRegion_Base(
                        heap->heapBase, heap->regionShift, runStart);
                    (void)madvise((void *)startBase,
                                  (size_t)span * heap->regionSize,
                                  MADV_FREE_REUSE);
                }
#else
                (void)anyMuzzy;
#endif
                // For copies, defer raising `dirtyLimit` until this
                // super-region is actually installed into `pool` (not returned
                // untouched on lock contention), preserving `CLEAN` decay state
                // on unused spans.
            }

            mutex_lock(&heap->regionLock);
            assert(heap->reclaimingTransientCount >= span);
            heap->reclaimingTransientCount =
                (heap->reclaimingTransientCount >= span)
                    ? (heap->reclaimingTransientCount - span)
                    : 0U;
            // Strictly after returning to Managed state (`Admit` inside
            // `helixZeroHumongousSpanUnmanaged`) and inside `regionLock` so
            // Init-Old-Mark STW cannot overlap with `YOUNG_EAGER` publication.
            bool markYoungEager = HelixPolicy_ShouldAllocateYoungEagerLeaf(
                isLeaf, reserveMode == HELIX_RESERVE_NONE,
                atomic_load_explicit(&heap->oldGcActive, memory_order_acquire),
                HelixMemoryControl_IsEpsilon(&heap->memCtrl),
                atomic_load_explicit(&heap->youngEagerLeafCooldownOldGcs,
                                     memory_order_acquire));
            for (uint32_t k = 0U; k < span; k++) {
                HelixRegion *r = &heap->regions[runStart + k];
                if (markYoungEager) {
                    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER);
                }
                uint32_t flags =
                    atomic_load_explicit(&r->regionFlags, memory_order_relaxed);
#ifdef GC_ASSERTIONS
                assert(atomic_load_explicit(&r->state, memory_order_relaxed) ==
                       HELIX_REGION_RECLAIMING);
#endif
                helixUpdateRegionBitmaps(heap, r->id, HELIX_REGION_OLD, flags);
                atomic_store_explicit(&r->state, HELIX_REGION_OLD,
                                      memory_order_release);
                HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE,
                                                   HELIX_REGION_OLD);
            }
            if (markYoungEager) {
                atomic_fetch_add_explicit(&heap->youngEagerLeafRegionCount,
                                          span, memory_order_release);
                atomic_fetch_add_explicit(&heap->youngAllocatedRegions,
                                          (uint64_t)span, memory_order_relaxed);
                if (atomic_load_explicit(&heap->youngBurstStartNs,
                                         memory_order_relaxed) == 0ULL) {
                    uint64_t zeroNs = 0ULL;
                    (void)atomic_compare_exchange_strong_explicit(
                        &heap->youngBurstStartNs, &zeroNs, Time_current_nanos(),
                        memory_order_release, memory_order_relaxed);
                }
            }
            HelixRegion *head = &heap->regions[runStart];
            mutex_unlock(&heap->regionLock);
            return head;
        }
        if (UNLIKELY(!flushedQuarantine && heap->quarantineCount > 0U)) {
            mutex_unlock(&heap->regionLock);
            flushedQuarantine = true;
            if (HelixVerify_FlushQuarantine(heap) > 0U) {
                attempt--;
                continue;
            }
            mutex_lock(&heap->regionLock);
        }
        if (attempt == 3 || committed >= heap->maxRegions) {
            mutex_unlock(&heap->regionLock);
            return NULL;
        }
        if (!waitedForYoung && isLeaf && reserveMode == HELIX_RESERVE_NONE &&
            !HelixMemoryControl_IsEpsilon(&heap->memCtrl) &&
            currentMutatorThread != NULL) {
            uint32_t minKeep =
                (uint32_t)(heap->minHeapSize >> heap->regionShift);
            uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
            uint64_t survEwma = atomic_load_explicit(
                &heap->youngSurvivalPermille, memory_order_relaxed);
            bool bgRunning =
                atomic_load_explicit(&heap->bgInitState,
                                     memory_order_acquire) == HELIX_BG_RUNNING;
            bool youngInFlight =
                atomic_load_explicit(&heap->youngGcActive,
                                     memory_order_acquire) ||
                (bgRunning && (atomic_load_explicit(&heap->bgYoungRunning,
                                                    memory_order_acquire) ||
                               atomic_load_explicit(&heap->bgRequestYoung,
                                                    memory_order_acquire)));
            bool shouldWaitForYoung =
                (committed >= minKeep && eagerLeafR >= span &&
                 survEwma < 350ULL) ||
                ((uint64_t)committed >= (uint64_t)minKeep * 2ULL &&
                 survEwma < 350ULL) ||
                ((uint64_t)committed >= (uint64_t)minKeep * 4ULL &&
                 survEwma < 650ULL);
            if (youngInFlight && shouldWaitForYoung) {
                waitedForYoung = true;
                mutex_unlock(&heap->regionLock);
                helix_waitBgProgressSliceForSpan(heap, 5000000ULL, span);
                attempt--;
                continue;
            }
        }
        uint32_t committedRun =
            hasReserveHeadroom ? UINT32_MAX
                               : freeBitmapFindRunLocked(heap, committed, span);
        uint32_t trailingFree = 0U;
        if (committedRun == UINT32_MAX) {
            while (trailingFree < committed &&
                   atomic_load_explicit(
                       &heap->regions[committed - 1U - trailingFree].state,
                       memory_order_relaxed) == HELIX_REGION_FREE) {
                trailingFree++;
            }
        }
        bool feasible = false;
        uint32_t growBy = helixComputeHumongousGrowByLocked(
            heap, committed, freeCount, span, minFree,
            committedRun != UINT32_MAX, trailingFree, effectiveAllowReserve,
            &feasible);
        mutex_unlock(&heap->regionLock);

        if (!feasible || !HelixHeap_TryGrow(heap, growBy)) {
            return NULL;
        }
    }
    return NULL;
}

static bool helixIsMediumHeadActiveLocked(const HelixHeap *heap,
                                          uint32_t headId, bool isLeaf) {
    if (headId == UINT32_MAX ||
        headId + HELIX_MEDIUM_SUPER_SPAN > HelixHeap_CommittedRegions(heap)) {
        return false;
    }
    const HelixRegion *r = &heap->regions[headId];
    return atomic_load_explicit(&r->state, memory_order_acquire) ==
               HELIX_REGION_OLD &&
           HelixRegion_HasFlag(r, HELIX_REGION_FLAG_SUPER_HEAD) &&
           (HelixRegion_HasFlag(r, HELIX_REGION_FLAG_LEAF) == isLeaf) &&
           atomic_load_explicit(&r->groupId, memory_order_acquire) < 0 &&
           atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[headId],
                                memory_order_acquire) == HELIX_CSET_NONE;
}

// Scale usable best-fit pool slots to `heap->maxRegions` so low-region-count
// heaps (e.g. 128 MiB with 4 MiB regions = 32 regions) keep only 1 active 4x
// Super-Region slot instead of holding 4 x 4 = 16 regions (50% of the heap)
// simultaneously open as partially-filled tails.
static inline uint32_t helixMediumPoolActiveSlotLimit(const HelixHeap *heap) {
    if (heap->maxRegions < (HELIX_MEDIUM_SUPER_SPAN * 16U)) {
        return 1U;
    }
    if (heap->maxRegions < (HELIX_MEDIUM_SUPER_SPAN * 32U)) {
        return 2U;
    }
    return HELIX_MEDIUM_POOL_SLOTS;
}

// Scan active best-fit slots under `pool->lock` for the tightest remaining tail
// (`rem >= alignedSize` minimizing `rem`, jemalloc extent tail packing) and
// auto-retire any stale or dead-tail (`rem <= regionSize / 2`) slots.
static void *
helix_bumpBestFitLocked(HelixHeap *heap, HelixMediumSuperPool *pool,
                        size_t alignedSize, bool isLeaf, HelixMediumFill fill,
                        uint32_t *outEmptySlot, uint32_t *outEvictSlot) {
    const size_t minMediumTail = (heap->regionSize >> 1) + 1U;
    const uint32_t slotLimit = helixMediumPoolActiveSlotLimit(heap);
    uint32_t bestIdx = UINT32_MAX;
    size_t bestRem = SIZE_MAX;
    uint32_t emptyIdx = UINT32_MAX;
    uint32_t evictIdx = 0U;
    size_t evictRem = SIZE_MAX;
    uint32_t activeMask = 0U;

    for (uint32_t i = 0U; i < slotLimit; i++) {
        HelixMediumSuperSlot *slot = &pool->slots[i];
        uint32_t hId =
            atomic_load_explicit(&slot->headId, memory_order_relaxed);
        if (hId == UINT32_MAX) {
            if (emptyIdx == UINT32_MAX) {
                emptyIdx = i;
            }
            continue;
        }
        if (!helixIsMediumHeadActiveLocked(heap, hId, isLeaf) ||
            slot->limit <= slot->cursor ||
            (size_t)(slot->limit - slot->cursor) < minMediumTail) {
            atomic_store_explicit(&slot->headId, UINT32_MAX,
                                  memory_order_release);
            slot->fill = HELIX_MEDIUM_FILL_COPY;
            slot->cursor = 0U;
            slot->limit = 0U;
            if (emptyIdx == UINT32_MAX) {
                emptyIdx = i;
            }
            continue;
        }
        activeMask |= (1U << i);
        size_t rem = (size_t)(slot->limit - slot->cursor);
        if (slot->fill <= fill && rem >= alignedSize && rem < bestRem) {
            bestRem = rem;
            bestIdx = i;
        }
        if (rem < evictRem) {
            evictRem = rem;
            evictIdx = i;
        }
    }

    if (outEmptySlot != NULL) {
        *outEmptySlot = emptyIdx;
    }
    if (outEvictSlot != NULL) {
        *outEvictSlot = evictIdx;
    }

    if (bestIdx == UINT32_MAX) {
        atomic_store_explicit(&pool->activeMask, activeMask,
                              memory_order_release);
        return NULL;
    }

    HelixMediumSuperSlot *chosen = &pool->slots[bestIdx];
    uint32_t headId =
        atomic_load_explicit(&chosen->headId, memory_order_relaxed);
    uintptr_t ptr = chosen->cursor;
    uintptr_t end = ptr + alignedSize;
    chosen->cursor = end;
    helixRaiseConstituentTops(heap, headId, ptr, end);
    if (chosen->limit <= end || (size_t)(chosen->limit - end) < minMediumTail) {
        // Remaining tail can no longer fit any medium object (> regionSize/2):
        // retire immediately so this slot is ready for the next super-region.
        atomic_store_explicit(&chosen->headId, UINT32_MAX,
                              memory_order_release);
        chosen->fill = HELIX_MEDIUM_FILL_COPY;
        chosen->cursor = 0U;
        chosen->limit = 0U;
        activeMask &= ~(1U << bestIdx);
    }
    atomic_store_explicit(&pool->activeMask, activeMask, memory_order_release);
    return (void *)ptr;
}

static void *helix_tryBumpInMediumPool(HelixHeap *heap,
                                       HelixMediumSuperPool *pool,
                                       size_t alignedSize, bool isLeaf,
                                       HelixMediumFill fill) {
    if (atomic_load_explicit(&pool->activeMask, memory_order_acquire) == 0U) {
        return NULL;
    }
    mutex_lock(&pool->lock);
    void *result = helix_bumpBestFitLocked(heap, pool, alignedSize, isLeaf,
                                           fill, NULL, NULL);
    mutex_unlock(&pool->lock);
    if (result != NULL) {
        atomic_fetch_add_explicit(&heap->mediumSuperRegionAllocs, 1ULL,
                                  memory_order_relaxed);
    }
    return result;
}

static void *
helix_allocMediumObjectImpl(HelixHeap *heap, size_t alignedSize, bool isLeaf,
                            HelixReserveMode reserveMode, bool countDirectOld,
                            HelixMediumFill fill, bool allowUnmanagedZero) {
    const bool preZeroAll = fill == HELIX_MEDIUM_FILL_PREZERO;
    if (!HelixHeap_IsMediumSuperEligibleSize(heap, alignedSize)) {
        return NULL;
    }
    HelixMediumSuperPool *pool =
        isLeaf ? &heap->activeMediumLeafPool : &heap->activeMediumPool;
    void *fast =
        helix_tryBumpInMediumPool(heap, pool, alignedSize, isLeaf, fill);
    if (LIKELY(fast != NULL)) {
        if (countDirectOld &&
            !HelixRegion_HasFlag(
                &heap->regions[HelixHeap_RegionIndex(heap, (uintptr_t)fast)],
                HELIX_REGION_FLAG_YOUNG_EAGER)) {
            atomic_fetch_add_explicit(&heap->directOldAllocBytes,
                                      (uint64_t)alignedSize,
                                      memory_order_relaxed);
            if (atomic_load_explicit(&heap->directOldBurstStartNs,
                                     memory_order_relaxed) == 0ULL) {
                uint64_t zeroNs = 0ULL;
                (void)atomic_compare_exchange_strong_explicit(
                    &heap->directOldBurstStartNs, &zeroNs, Time_current_nanos(),
                    memory_order_release, memory_order_relaxed);
            }
        }
        return fast;
    }

    HelixRegion *freshHead = helix_allocMediumSuperRegionMode(
        heap, isLeaf, reserveMode, preZeroAll, allowUnmanagedZero);
    if (freshHead == NULL) {
        return NULL;
    }
    uint32_t freshId = freshHead->id;
    uintptr_t freshBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, freshId);
    uintptr_t freshLimit =
        freshBase + ((size_t)HELIX_MEDIUM_SUPER_SPAN << heap->regionShift);

    bool usedExisting = false;
    void *result = NULL;
    mutex_lock(&pool->lock);
    uint32_t emptyIdx = UINT32_MAX;
    uint32_t evictIdx = 0U;
    result = helix_bumpBestFitLocked(heap, pool, alignedSize, isLeaf, fill,
                                     &emptyIdx, &evictIdx);
    if (result != NULL) {
        usedExisting = true;
    } else {
        if (fill == HELIX_MEDIUM_FILL_COPY) {
            // Mark constituent regions dirty for future lazy-zeroing / decay
            // now that this evacuation span is committed to `pool` (every
            // copied object overwrites `[ptr, ptr + alignedSize)` via memcpy).
            for (uint32_t k = 0U; k < HELIX_MEDIUM_SUPER_SPAN; k++) {
                HelixRegion *rk = &heap->regions[freshId + k];
                uintptr_t endK =
                    HelixRegion_End(heap->heapBase, heap->regionShift, rk->id);
                atomic_store_explicit(&rk->dirtyLimit, endK,
                                      memory_order_release);
            }
        }
        uint32_t targetIdx = (emptyIdx != UINT32_MAX) ? emptyIdx : evictIdx;
        HelixMediumSuperSlot *slot = &pool->slots[targetIdx];
        slot->fill = fill;
        slot->cursor = freshBase + alignedSize;
        slot->limit = freshLimit;
        atomic_store_explicit(&slot->headId, freshId, memory_order_release);
        helixRaiseConstituentTops(heap, freshId, freshBase,
                                  freshBase + alignedSize);
        uint32_t curMask =
            atomic_load_explicit(&pool->activeMask, memory_order_relaxed);
        atomic_store_explicit(&pool->activeMask, curMask | (1U << targetIdx),
                              memory_order_release);
        result = (void *)freshBase;
    }
    mutex_unlock(&pool->lock);

    if (usedExisting) {
        helix_returnUntouchedSuperRegion(heap, freshId);
    } else {
        helixConsumeGcToSpaceReserve(heap, reserveMode,
                                     HELIX_MEDIUM_SUPER_SPAN);
        atomic_fetch_add_explicit(&heap->mediumSuperRegionsOpened, 1ULL,
                                  memory_order_relaxed);
    }
    atomic_fetch_add_explicit(&heap->mediumSuperRegionAllocs, 1ULL,
                              memory_order_relaxed);
    if (countDirectOld &&
        !HelixRegion_HasFlag(
            &heap->regions[HelixHeap_RegionIndex(heap, (uintptr_t)result)],
            HELIX_REGION_FLAG_YOUNG_EAGER)) {
        atomic_fetch_add_explicit(&heap->directOldAllocBytes,
                                  (uint64_t)alignedSize, memory_order_relaxed);
        if (atomic_load_explicit(&heap->directOldBurstStartNs,
                                 memory_order_relaxed) == 0ULL) {
            uint64_t zeroNs = 0ULL;
            (void)atomic_compare_exchange_strong_explicit(
                &heap->directOldBurstStartNs, &zeroNs, Time_current_nanos(),
                memory_order_release, memory_order_relaxed);
        }
    }
    return result;
}

// Zero the part of a medium object that lies below the dirty limit of the
// regions it covers (memory above it is still zero).
static void helixZeroMediumObject(HelixHeap *heap, uintptr_t ptr, size_t size) {
    uintptr_t end = ptr + size;
    uint32_t id = HelixHeap_RegionIndex(heap, ptr);
    for (uintptr_t cur = ptr; cur < end; id++) {
        uintptr_t regionEnd =
            HelixRegion_End(heap->heapBase, heap->regionShift, id);
        uintptr_t stop = end < regionEnd ? end : regionEnd;
        helixZeroClaimedRange(
            cur, stop,
            atomic_load_explicit(&heap->regions[id].dirtyLimit,
                                 memory_order_acquire));
        cur = stop;
    }
}

void *helix_allocMediumObjectMode(HelixHeap *heap, size_t alignedSize,
                                  bool isLeaf, HelixReserveMode reserveMode) {
    // Zero primitive arrays one by one, right before the program fills them.
    // Zeroing the whole 4-region span up front pushes the first objects of the
    // span out of the L2 cache again before they are used. The caller stays in
    // Managed state, so no STW phase sees the object before it is zeroed, and
    // leaf regions have no cards or references for a concurrent phase to read.
    const bool lazyZero =
        isLeaf && (heap->regionSize << 1) <= HELIX_MEDIUM_LAZY_ZERO_MAX;
    void *mem = helix_allocMediumObjectImpl(
        heap, alignedSize, isLeaf, reserveMode,
        reserveMode == HELIX_RESERVE_NONE,
        lazyZero ? HELIX_MEDIUM_FILL_LAZY_ZERO : HELIX_MEDIUM_FILL_PREZERO,
        true);
    if (lazyZero && mem != NULL) {
        helixZeroMediumObject(heap, (uintptr_t)mem, alignedSize);
    }
    return mem;
}

void *helix_allocMediumCopyMode(HelixHeap *heap, size_t alignedSize,
                                bool isLeaf, HelixReserveMode reserveMode) {
    return helix_allocMediumObjectImpl(heap, alignedSize, isLeaf, reserveMode,
                                       false, HELIX_MEDIUM_FILL_COPY, false);
}

void *HelixHeap_AllocMediumCopy(HelixHeap *heap, size_t alignedSize,
                                bool isLeaf, bool allowReserve) {
    return helix_allocMediumCopyMode(heap, alignedSize, isLeaf,
                                     allowReserve ? HELIX_RESERVE_GC
                                                  : HELIX_RESERVE_NONE);
}

void HelixHeap_ClearRegionMetadata(HelixHeap *heap, uint32_t regionId,
                                   bool clearOldTables) {
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    size_t startGranule = HelixHeap_GranuleIndex(heap, base);
    size_t granulesPerRegion =
        heap->regionSize >> HELIX_BITMAP_GRANULARITY_SHIFT;
    size_t startCard = HelixHeap_CardIndex(heap, base);
    size_t cardsPerRegion = heap->regionSize >> HELIX_CARD_SHIFT;

    HelixBitmap_ClearAlignedRange(&heap->allocBitmap, startGranule,
                                  startGranule + granulesPerRegion);
    if (UNLIKELY(HelixRegion_HasFlag(&heap->regions[regionId],
                                     HELIX_REGION_FLAG_PIN_BITMAP_DIRTY))) {
        HelixBitmap_ClearAlignedRange(&heap->pinBitmap, startGranule,
                                      startGranule + granulesPerRegion);
    }
    if (UNLIKELY(HelixRegion_HasFlag(&heap->regions[regionId],
                                     HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY)) &&
        heap->youngPinLiveBitmap.words != NULL) {
        HelixBitmap_ClearAlignedRange(&heap->youngPinLiveBitmap, startGranule,
                                      startGranule + granulesPerRegion);
    }
    if (UNLIKELY(HelixRegion_HasFlag(&heap->regions[regionId],
                                     HELIX_REGION_FLAG_YOUNG_EAGER))) {
        if (LIKELY(heap->youngEagerLeafBitmap != NULL)) {
            atomic_fetch_and_explicit(
                &heap->youngEagerLeafBitmap[regionId >> 6],
                ~(1ULL << (regionId & 63U)), memory_order_acq_rel);
        }
        atomic_fetch_sub_explicit(&heap->youngEagerLeafRegionCount, 1U,
                                  memory_order_release);
    }
    HelixRegion_ResetLifecycleFlags(
        &heap->regions[regionId], HELIX_REGION_FLAG_NONE, memory_order_release);
    if (UNLIKELY(HelixRegion_HasFlagRelaxed(
            &heap->regions[regionId], HELIX_REGION_FLAG_NUMA_INTERLEAVED))) {
        helixNumaRestoreRegionPreferred(heap, regionId);
    }
    uint8_t *activeCards = atomic_load_explicit(
        (_Atomic(uint8_t *) *)&heap->cardTable, memory_order_acquire);
    if (activeCards != NULL) {
#if defined(HELIX_SIMD_TSAN)
        for (size_t c = startCard; c < startCard + cardsPerRegion; c++) {
            if (atomic_load_explicit((_Atomic(uint8_t) *)&activeCards[c],
                                     memory_order_relaxed) != 0U) {
                atomic_store_explicit((_Atomic(uint8_t) *)&activeCards[c], 0U,
                                      memory_order_relaxed);
            }
        }
#else
        HelixSimd_ClearIfDirtyRange(&activeCards[startCard], cardsPerRegion);
#endif
    }
    // Every auxiliary card-table buffer must remain zero-invariant for a
    // reclaimed region: O(1) table swaps rotate these buffers into the active
    // cardTable, so clearing only the currently active buffer would let stale
    // dirty cards from a previous life resurface after a region is recycled.
    if (HelixHeap_HasYoungMetadata(heap)) {
        uint8_t *cardSnap = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&heap->cardSnapshot, memory_order_acquire);
        if (cardSnap != NULL) {
            HelixSimd_ClearIfDirtyRange(&cardSnap[startCard], cardsPerRegion);
        }
    }
    if (UNLIKELY(clearOldTables) && HelixHeap_HasOldMetadata(heap)) {
        uint8_t *drainCards = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&heap->oldGroupDrainCards,
            memory_order_acquire);
        if (drainCards != NULL) {
            HelixSimd_ClearIfDirtyRange(&drainCards[startCard], cardsPerRegion);
        }
        uint8_t *oldCardSnap = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&heap->oldGroupCardSnapshot,
            memory_order_acquire);
        if (oldCardSnap != NULL) {
            HelixSimd_ClearIfDirtyRange(&oldCardSnap[startCard],
                                        cardsPerRegion);
        }
        uint8_t *deltaCards = atomic_load_explicit(
            (_Atomic(uint8_t *) *)&heap->oldDeltaCards, memory_order_acquire);
        if (deltaCards != NULL) {
#if defined(HELIX_SIMD_TSAN)
            for (size_t c = startCard; c < startCard + cardsPerRegion; c++) {
                if (atomic_load_explicit((_Atomic(uint8_t) *)&deltaCards[c],
                                         memory_order_relaxed) != 0U) {
                    atomic_store_explicit((_Atomic(uint8_t) *)&deltaCards[c],
                                          0U, memory_order_relaxed);
                }
            }
#else
            HelixSimd_ClearIfDirtyRange(&deltaCards[startCard], cardsPerRegion);
#endif
        }
        uint8_t *deltaSnap =
            atomic_load_explicit((_Atomic(uint8_t *) *)&heap->oldGroupDeltaSnap,
                                 memory_order_acquire);
        if (deltaSnap != NULL) {
            HelixSimd_ClearIfDirtyRange(&deltaSnap[startCard], cardsPerRegion);
        }
        if (heap->liveBitmap.words != NULL) {
            HelixBitmap_ClearAlignedRange(&heap->liveBitmap, startGranule,
                                          startGranule + granulesPerRegion);
        }
        if (heap->scannedBitmap.words != NULL) {
            HelixBitmap_ClearAlignedRange(&heap->scannedBitmap, startGranule,
                                          startGranule + granulesPerRegion);
        }
        if (heap->spanQueueState != NULL) {
            size_t startSpan = HelixHeap_SpanIndex(heap, base);
            size_t spansPerRegion = heap->regionSize >> HELIX_SPAN_SHIFT;
#if defined(HELIX_SIMD_TSAN)
            for (size_t s = startSpan; s < startSpan + spansPerRegion; s++) {
                if (atomic_load_explicit(&heap->spanQueueState[s],
                                         memory_order_relaxed) != 0U) {
                    atomic_store_explicit(&heap->spanQueueState[s], 0U,
                                          memory_order_relaxed);
                }
            }
#else
            HelixSimd_ClearIfDirtyRange(
                (void *)(heap->spanQueueState + startSpan),
                spansPerRegion * sizeof(*heap->spanQueueState));
#endif
        }
        if (heap->crdt.entries != NULL) {
            HelixCRDT_ClearCardRange(&heap->crdt, startCard,
                                     startCard + cardsPerRegion);
        }
    }
}

void HelixHeap_DeferFreeRegionSTW(HelixHeap *heap, uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);

    atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                          HELIX_CSET_NONE, memory_order_release);

    HelixActivePool_ClearRegion(&heap->activeOldCopyPool, regionId);
    HelixActivePool_ClearRegion(&heap->activeOldLeafCopyPool, regionId);
    HelixActivePool_ClearRegion(&heap->activeSurvivorCopyPool, regionId);
    HelixMediumPool_ClearRegion(&heap->activeMediumPool, regionId);
    HelixMediumPool_ClearRegion(&heap->activeMediumLeafPool, regionId);
    HelixHeap_ClearSurvivorAgeRegion(heap, regionId);
    HelixActivePool_ClearRegion(&heap->activePinnedPool, regionId);
    HelixActivePool_ClearRegion(&heap->activeRawPtrPool, regionId);
    HelixActivePool_ClearRegion(&heap->activeYoungLeafPool, regionId);

    // Transition descriptor to HELIX_REGION_RECLAIMING in O(1) without any
    // synchronous bitmap/card memset inside STW; parallel workers clear the
    // metadata slices outside STW before returning the region to freeListHead.
    mutex_lock(&heap->regionLock);
    HelixRegionState prevState =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_relaxed);
    uintptr_t prevTop = atomic_load_explicit(&r->top, memory_order_relaxed);
    uintptr_t regEnd = base + heap->regionSize;
    if (prevTop > regEnd)
        prevTop = regEnd;
    helixRegionRaiseDirtyLimit(r, prevTop);
    uintptr_t curDirty =
        atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
    r->decayState =
        (curDirty > base) ? HELIX_REGION_DECAY_DIRTY : HELIX_REGION_DECAY_CLEAN;
    atomic_store_explicit(&r->top, base, memory_order_relaxed);
    atomic_store_explicit(&r->tams, base, memory_order_release);
    if (HelixHeap_HasOldMetadata(heap) &&
        heap->oldPhase4YoungLimitOff != NULL) {
        atomic_store_explicit(&heap->oldPhase4YoungLimitOff[regionId], 0U,
                              memory_order_release);
    }
    atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
    atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
    atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
    atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
    atomic_store_explicit(&r->age, 0, memory_order_relaxed);
    atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
    r->idleCycles = 0;
    r->humongousSpan = 1;
    // Clear active property/marking flags immediately while strictly preserving
    // `HELIX_REGION_FLAG_PIN_BITMAP_DIRTY` until
    // `HelixHeap_ClearRegionMetadata` clears `pinBitmap` outside STW.
    bool wasYoungEager = HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER);
    HelixRegion_ClearFlag(
        r, HELIX_REGION_FLAG_LEAF | HELIX_REGION_FLAG_LEAF_HIT |
               HELIX_REGION_FLAG_HAS_FORWARDED | HELIX_REGION_FLAG_SUPER_HEAD |
               HELIX_REGION_FLAG_SUPER_CONT | HELIX_REGION_FLAG_RAW_PTR |
               HELIX_REGION_FLAG_YOUNG_EAGER |
               HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN |
               HELIX_REGION_FLAG_YOUNG_PIN_TENURING |
               HELIX_REGION_FLAG_UNCOMPACTED_SURV);
    if (wasYoungEager) {
        atomic_fetch_sub_explicit(&heap->youngEagerLeafRegionCount, 1U,
                                  memory_order_release);
    }
    atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL, memory_order_relaxed);
    atomic_store_explicit(&heap->hasRecycledRegions, true,
                          memory_order_release);
    if (prevState == HELIX_REGION_OLD ||
        prevState == HELIX_REGION_HUMONGOUS_START ||
        prevState == HELIX_REGION_HUMONGOUS_CONT) {
        atomic_store_explicit(&heap->oldReclaimedEver, true,
                              memory_order_release);
    }
    atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                          memory_order_release);
    helixUpdateRegionBitmaps(heap, regionId, HELIX_REGION_RECLAIMING,
                             HELIX_REGION_FLAG_NONE);
    HelixHeap_AccountRegionStateChange(heap, prevState, HELIX_REGION_FREE);
    heap->reclaimingDeferredCount++;
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_DeferFreeYoungBatchSTW(HelixHeap *heap,
                                      const uint32_t *regionIds, uint32_t count,
                                      bool clearOldTables) {
    if (count == 0U || regionIds == NULL) {
        return;
    }
    // Batched Finish-Young STW transition (strictly single-region Young CSet
    // members, `humongousSpan == 1`, zero Old/Medium/Pinned active-pool
    // membership): acquires `regionLock` ONCE for the entire Young CSet instead
    // of per-region lock/unlock cycles, mirrors `DeferFreeRegionSTW` +
    // `AccountRegionStateChange` 1:1 (preserving `PIN_BITMAP_DIRTY` until
    // `HelixHeap_ClearRegionMetadata` scrubs bitmaps/cards/CRDT outside STW).
    uint32_t youngDec = 0U;
    uint32_t youngEagerDec = 0U;
    mutex_lock(&heap->regionLock);
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t regionId = regionIds[k];
        HelixRegion *r = &heap->regions[regionId];
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                              HELIX_CSET_NONE, memory_order_release);
        HelixRegionState prevState = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        bool wasYoungEager =
            HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER);
        uintptr_t prevTop = atomic_load_explicit(&r->top, memory_order_relaxed);
        uintptr_t regEnd = base + heap->regionSize;
        if (prevTop > regEnd) {
            prevTop = regEnd;
        }
        helixRegionRaiseDirtyLimit(r, prevTop);
        uintptr_t curDirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
        r->decayState = (curDirty > base) ? HELIX_REGION_DECAY_DIRTY
                                          : HELIX_REGION_DECAY_CLEAN;
        atomic_store_explicit(&r->top, base, memory_order_relaxed);
        atomic_store_explicit(&r->tams, base, memory_order_release);
        if (HelixHeap_HasOldMetadata(heap) &&
            heap->oldPhase4YoungLimitOff != NULL) {
            atomic_store_explicit(&heap->oldPhase4YoungLimitOff[regionId], 0U,
                                  memory_order_release);
        }
        atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
        atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
        atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
        atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
        atomic_store_explicit(&r->age, 0, memory_order_relaxed);
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        r->idleCycles = 0;
        r->humongousSpan = 1;
        HelixRegion_ClearFlag(
            r, HELIX_REGION_FLAG_LEAF | HELIX_REGION_FLAG_LEAF_HIT |
                   HELIX_REGION_FLAG_HAS_FORWARDED |
                   HELIX_REGION_FLAG_SUPER_HEAD | HELIX_REGION_FLAG_SUPER_CONT |
                   HELIX_REGION_FLAG_RAW_PTR | HELIX_REGION_FLAG_YOUNG_EAGER |
                   HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN |
                   HELIX_REGION_FLAG_YOUNG_PIN_TENURING |
                   HELIX_REGION_FLAG_UNCOMPACTED_SURV);
        if (wasYoungEager) {
            youngEagerDec++;
        }
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_relaxed);
        atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                              memory_order_release);
        helixUpdateRegionBitmaps(heap, regionId, HELIX_REGION_RECLAIMING,
                                 HELIX_REGION_FLAG_NONE);
        helixReclaimQueuePushLocked(heap, regionId, clearOldTables);
        if (LIKELY(prevState == HELIX_REGION_YOUNG ||
                   prevState == HELIX_REGION_YOUNG_SURVIVOR)) {
            youngDec++;
        } else {
            HelixHeap_AccountRegionStateChange(heap, prevState,
                                               HELIX_REGION_FREE);
        }
    }
    if (youngDec > 0U) {
        atomic_fetch_sub_explicit(&heap->youngRegionCount, youngDec,
                                  memory_order_relaxed);
    }
    if (youngEagerDec > 0U) {
        atomic_fetch_sub_explicit(&heap->youngEagerLeafRegionCount,
                                  youngEagerDec, memory_order_release);
    }
    atomic_store_explicit(&heap->hasRecycledRegions, true,
                          memory_order_release);
    heap->reclaimingDeferredCount += count;
    mutex_unlock(&heap->regionLock);
}

static uint64_t helixCollectActivePoolSlotMask(const HelixHeap *heap) {
    uint64_t mask = 0ULL;
    const HelixActiveRegionPool *pools[6] = {
        &heap->activeOldCopyPool,      &heap->activeOldLeafCopyPool,
        &heap->activeSurvivorCopyPool, &heap->activePinnedPool,
        &heap->activeRawPtrPool,       &heap->activeYoungLeafPool};
    for (uint32_t p = 0U; p < 6U; p++) {
        for (uint32_t s = 0U; s < HELIX_ACTIVE_REGION_STRIPES; s++) {
            uint32_t rid =
                atomic_load_explicit(&pools[p]->slots[s], memory_order_acquire);
            if (rid != UINT32_MAX) {
                mask |= HelixPolicy_RegionIdFilterBit(rid);
            }
        }
    }
    for (uint32_t a = 0U; a < HELIX_MAX_PROMOTION_AGE; a++) {
        uint32_t rid = atomic_load_explicit(&heap->activeSurvivorByAge[a],
                                            memory_order_acquire);
        if (rid != UINT32_MAX) {
            mask |= HelixPolicy_RegionIdFilterBit(rid);
        }
    }
    const HelixMediumSuperPool *medPools[2] = {&heap->activeMediumPool,
                                               &heap->activeMediumLeafPool};
    for (uint32_t p = 0U; p < 2U; p++) {
        if (atomic_load_explicit(&medPools[p]->activeMask,
                                 memory_order_acquire) == 0U) {
            continue;
        }
        for (uint32_t s = 0U; s < HELIX_MEDIUM_POOL_SLOTS; s++) {
            uint32_t headId = atomic_load_explicit(
                &medPools[p]->slots[s].headId, memory_order_acquire);
            if (headId != UINT32_MAX) {
                for (uint32_t off = 0U; off < HELIX_MEDIUM_SUPER_SPAN; off++) {
                    if (headId <= UINT32_MAX - off) {
                        mask |= HelixPolicy_RegionIdFilterBit(headId + off);
                    }
                }
            }
        }
    }
    return mask;
}

void HelixHeap_DeferFreeOldBatchSTW(HelixHeap *heap, const uint32_t *regionIds,
                                    uint32_t count) {
    if (count == 0U || regionIds == NULL) {
        return;
    }
    // Clear active copy/medium/pinned/raw-ptr pool slots BEFORE acquiring
    // `regionLock` (matching `HelixHeap_DeferFreeRegionSTW` lock ordering).
    // Pre-index currently occupied pool slots into a zero-false-negative
    // 64-bit filter so multi-hundred-region Final-Mark STW batches avoid
    // scanning all 8 pools per region.
    uint64_t activePoolMask =
        (count > 1U) ? helixCollectActivePoolSlotMask(heap) : ~0ULL;
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t regionId = regionIds[k];
        atomic_store_explicit((_Atomic(uint8_t) *)&heap->csetTable[regionId],
                              HELIX_CSET_NONE, memory_order_release);
        if (UNLIKELY(activePoolMask != 0ULL &&
                     (activePoolMask &
                      HelixPolicy_RegionIdFilterBit(regionId)) != 0ULL)) {
            HelixActivePool_ClearRegion(&heap->activeOldCopyPool, regionId);
            HelixActivePool_ClearRegion(&heap->activeOldLeafCopyPool, regionId);
            HelixActivePool_ClearRegion(&heap->activeSurvivorCopyPool,
                                        regionId);
            HelixMediumPool_ClearRegion(&heap->activeMediumPool, regionId);
            HelixMediumPool_ClearRegion(&heap->activeMediumLeafPool, regionId);
            HelixHeap_ClearSurvivorAgeRegion(heap, regionId);
            HelixActivePool_ClearRegion(&heap->activePinnedPool, regionId);
            HelixActivePool_ClearRegion(&heap->activeRawPtrPool, regionId);
            HelixActivePool_ClearRegion(&heap->activeYoungLeafPool, regionId);
        }
    }

    uint32_t oldDec = 0U;
    uint32_t humDec = 0U;
    uint32_t youngDec = 0U;
    uint32_t youngEagerDec = 0U;
    mutex_lock(&heap->regionLock);
    for (uint32_t k = 0U; k < count; k++) {
        uint32_t regionId = regionIds[k];
        HelixRegion *r = &heap->regions[regionId];
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
        HelixRegionState prevState = (HelixRegionState)atomic_load_explicit(
            &r->state, memory_order_relaxed);
        bool wasYoungEager =
            HelixRegion_HasFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER);
        uintptr_t prevTop = atomic_load_explicit(&r->top, memory_order_relaxed);
        uintptr_t regEnd = base + heap->regionSize;
        if (prevTop > regEnd) {
            prevTop = regEnd;
        }
        helixRegionRaiseDirtyLimit(r, prevTop);
        uintptr_t curDirty =
            atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
        r->decayState = (curDirty > base) ? HELIX_REGION_DECAY_DIRTY
                                          : HELIX_REGION_DECAY_CLEAN;
        atomic_store_explicit(&r->top, base, memory_order_relaxed);
        atomic_store_explicit(&r->tams, base, memory_order_release);
        if (HelixHeap_HasOldMetadata(heap) &&
            heap->oldPhase4YoungLimitOff != NULL) {
            atomic_store_explicit(&heap->oldPhase4YoungLimitOff[regionId], 0U,
                                  memory_order_release);
        }
        atomic_store_explicit(&r->liveBytes, 0, memory_order_relaxed);
        atomic_store_explicit(&r->permanentPinCount, 0, memory_order_relaxed);
        atomic_store_explicit(&r->transientPinCount, 0U, memory_order_relaxed);
        atomic_store_explicit(&r->cyclePinned, 0, memory_order_relaxed);
        atomic_store_explicit(&r->age, 0, memory_order_relaxed);
        atomic_store_explicit(&r->groupId, -1, memory_order_relaxed);
        r->idleCycles = 0;
        r->humongousSpan = 1;
        HelixRegion_ClearFlag(
            r, HELIX_REGION_FLAG_LEAF | HELIX_REGION_FLAG_LEAF_HIT |
                   HELIX_REGION_FLAG_HAS_FORWARDED |
                   HELIX_REGION_FLAG_SUPER_HEAD | HELIX_REGION_FLAG_SUPER_CONT |
                   HELIX_REGION_FLAG_RAW_PTR | HELIX_REGION_FLAG_YOUNG_EAGER |
                   HELIX_REGION_FLAG_YOUNG_CACHED_VT_PIN |
                   HELIX_REGION_FLAG_YOUNG_PIN_TENURING |
                   HELIX_REGION_FLAG_UNCOMPACTED_SURV);
        if (wasYoungEager) {
            youngEagerDec++;
        }
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_relaxed);
        atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                              memory_order_release);
        helixUpdateRegionBitmaps(heap, regionId, HELIX_REGION_RECLAIMING,
                                 HELIX_REGION_FLAG_NONE);
        if (prevState == HELIX_REGION_OLD) {
            oldDec++;
        } else if (prevState == HELIX_REGION_HUMONGOUS_START ||
                   prevState == HELIX_REGION_HUMONGOUS_CONT) {
            humDec++;
        } else if (prevState == HELIX_REGION_YOUNG ||
                   prevState == HELIX_REGION_YOUNG_SURVIVOR) {
            youngDec++;
        } else {
            HelixHeap_AccountRegionStateChange(heap, prevState,
                                               HELIX_REGION_FREE);
        }
    }
    if (oldDec > 0U) {
        atomic_fetch_sub_explicit(&heap->oldRegionCount, oldDec,
                                  memory_order_relaxed);
    }
    if (humDec > 0U) {
        atomic_fetch_sub_explicit(&heap->humongousRegionCount, humDec,
                                  memory_order_relaxed);
    }
    if (youngDec > 0U) {
        atomic_fetch_sub_explicit(&heap->youngRegionCount, youngDec,
                                  memory_order_relaxed);
    }
    if (youngEagerDec > 0U) {
        atomic_fetch_sub_explicit(&heap->youngEagerLeafRegionCount,
                                  youngEagerDec, memory_order_release);
    }
    atomic_store_explicit(&heap->hasRecycledRegions, true,
                          memory_order_release);
    if (oldDec > 0U || humDec > 0U) {
        atomic_store_explicit(&heap->oldReclaimedEver, true,
                              memory_order_release);
    }
    heap->reclaimingDeferredCount += count;
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_TenureAllYoungEagerLeafSTW(HelixHeap *heap) {
    memset(heap->activeMediumLeafLastCursor, 0,
           sizeof(heap->activeMediumLeafLastCursor));
    if (LIKELY(atomic_load_explicit(&heap->youngEagerLeafRegionCount,
                                    memory_order_acquire) == 0U)) {
        return;
    }
    if (heap->youngEagerLeafBitmap == NULL) {
        atomic_store_explicit(&heap->youngEagerLeafRegionCount, 0U,
                              memory_order_release);
        return;
    }
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t nWords = (committed + 63U) >> 6;
    for (uint32_t w = 0U; w < nWords; w++) {
        uint64_t bits = atomic_exchange_explicit(&heap->youngEagerLeafBitmap[w],
                                                 0ULL, memory_order_acq_rel);
        while (bits != 0ULL) {
            uint32_t id = (w << 6) + (uint32_t)HelixSwar_Ctz64(bits);
            bits = HelixSwar_ClearLowestBit64(bits);
            if (id >= committed) {
                break;
            }
            HelixRegion *r = &heap->regions[id];
            HelixRegion_ClearFlag(r, HELIX_REGION_FLAG_YOUNG_EAGER |
                                         HELIX_REGION_FLAG_LEAF_HIT);
        }
    }
    atomic_store_explicit(&heap->youngEagerLeafRegionCount, 0U,
                          memory_order_release);
}

void HelixHeap_WorkerReclaimRegions(HelixHeap *heap, int workerId) {
    const uint32_t *ids = heap->activeReclaimIds;
    size_t total = heap->activeReclaimCount;
    bool clearOld = heap->activeReclaimClearOld;
    if (ids == NULL || total == 0U)
        return;
    // Fine byte-balanced claim stride (~1 MiB per CAS claim, clamped to
    // [1..8] regions) so parallel metadata clearing balances smoothly across
    // all participating workers without tail skew.
    size_t batch = ((size_t)1U * 1024U * 1024U) >> heap->regionShift;
    if (batch < 1U)
        batch = 1U;
    if (batch > 8U)
        batch = 8U;
    uint64_t localRegions = 0ULL;
    for (;;) {
        HelixSynchronizer_YieldIfStopPending();
        size_t start = atomic_fetch_add_explicit(&heap->taskCursor, batch,
                                                 memory_order_relaxed);
        if (start >= total)
            break;
        size_t end = start + batch;
        if (end > total)
            end = total;
        for (size_t k = start; k < end; k++) {
            HelixHeap_ClearRegionMetadata(heap, ids[k], clearOld);
        }
        localRegions += (uint64_t)(end - start);
    }
    HelixHeap_RecordWorkerMetrics(heap, workerId, localRegions,
                                  localRegions * (uint64_t)heap->regionSize,
                                  0ULL);
}

static size_t helixReclaimMetaBytesPerRegion(HelixHeap *heap,
                                             bool clearOldTables) {
    size_t bmBytesPerR =
        (heap->regionSize >> (HELIX_BITMAP_GRANULARITY_SHIFT + 3U));
    size_t cardBytesPerR = heap->regionSize >> HELIX_CARD_SHIFT;
    size_t auxCards = 1U; // cardTable
    if (HelixHeap_HasYoungMetadata(heap) &&
        atomic_load_explicit((_Atomic(uint8_t *) *)&heap->cardSnapshot,
                             memory_order_acquire) != NULL)
        auxCards++;
    size_t metaBytesPerR = bmBytesPerR + auxCards * cardBytesPerR;
    if (clearOldTables && HelixHeap_HasOldMetadata(heap)) {
        size_t oldAuxCards = 0U;
        if (atomic_load_explicit(
                (_Atomic(uint8_t *) *)&heap->oldGroupDrainCards,
                memory_order_acquire) != NULL)
            oldAuxCards++;
        if (atomic_load_explicit(
                (_Atomic(uint8_t *) *)&heap->oldGroupCardSnapshot,
                memory_order_acquire) != NULL)
            oldAuxCards++;
        if (atomic_load_explicit((_Atomic(uint8_t *) *)&heap->oldDeltaCards,
                                 memory_order_acquire) != NULL)
            oldAuxCards++;
        if (atomic_load_explicit((_Atomic(uint8_t *) *)&heap->oldGroupDeltaSnap,
                                 memory_order_acquire) != NULL)
            oldAuxCards++;
        metaBytesPerR += oldAuxCards * cardBytesPerR;
        if (heap->liveBitmap.words != NULL)
            metaBytesPerR += bmBytesPerR;
        if (heap->scannedBitmap.words != NULL)
            metaBytesPerR += bmBytesPerR;
        if (heap->spanQueueState != NULL)
            metaBytesPerR += (heap->regionSize >> HELIX_SPAN_SHIFT) *
                             sizeof(*heap->spanQueueState);
        if (heap->crdt.entries != NULL)
            metaBytesPerR += cardBytesPerR * sizeof(uint32_t);
    }
    return metaBytesPerR;
}

void HelixHeap_DrainQueuedReclaim(HelixHeap *heap, bool clearOldTables) {
    size_t metaBytesPerR = helixReclaimMetaBytesPerRegion(heap, clearOldTables);
    // Young reclaim (`!clearOldTables`) clears mostly clean lines via read-only
    // SIMD `ClearIfDirtyRange` (~2x cheaper per byte than Old `clearOldTables`
    // writes), so scale its parallel-dispatch effective byte weight down by 2x
    // to avoid waking cold helpers on small batches while grouping large 48G+
    // Young reclaims into balanced `HELIX_RECLAIM_PARALLEL_BATCH` chunks.
    size_t effMetaBytesPerR =
        clearOldTables ? metaBytesPerR : (metaBytesPerR >> 1U);
    for (;;) {
        enum {
            HELIX_RECLAIM_BATCH_BUF_CAP = HELIX_RECLAIM_PARALLEL_BATCH + 3U
        };
        uint32_t batchIds[HELIX_RECLAIM_BATCH_BUF_CAP];
        uint32_t got = 0U;
        bool tryParallel = false;

        mutex_lock(&heap->regionLock);
        uint32_t *head =
            clearOldTables ? &heap->reclaimOldHead : &heap->reclaimYoungHead;
        if (*head == HELIX_RECLAIM_LIST_END) {
            mutex_unlock(&heap->regionLock);
            break;
        }
        uint32_t queued = clearOldTables ? heap->reclaimOldQueuedCount
                                         : heap->reclaimYoungQueuedCount;
        uint32_t want = HELIX_RECLAIM_STREAM_BATCH;
        if (queued >= 4U &&
            (uint64_t)queued * (uint64_t)effMetaBytesPerR >=
                (64ULL * 1024ULL * 1024ULL) &&
            heap->spawnedWorkerCount > 0) {
            want = HELIX_RECLAIM_PARALLEL_BATCH;
            tryParallel = true;
        }
        bool alignSuperQuads =
            clearOldTables &&
            (atomic_load_explicit(&heap->mediumSuperRegionsOpened,
                                  memory_order_relaxed) > 0ULL);
        got = helixReclaimQueuePopBatchLocked(
            heap, clearOldTables, batchIds, want,
            (uint32_t)HELIX_RECLAIM_BATCH_BUF_CAP, alignSuperQuads);
        if (got > 0U) {
            atomic_fetch_add_explicit(&heap->reclaimDrainsInFlight, 1U,
                                      memory_order_acq_rel);
        }
        mutex_unlock(&heap->regionLock);
        if (got == 0U) {
            break;
        }

        if (tryParallel && got >= 4U &&
            (uint64_t)got * (uint64_t)effMetaBytesPerR >=
                (32ULL * 1024ULL * 1024ULL) &&
            mutex_tryLock(&heap->taskDispatchLock)) {
            HelixTaskSkewWarn skewWarn = {0};
            heap->activeReclaimIds = batchIds;
            heap->activeReclaimCount = got;
            heap->activeReclaimClearOld = clearOldTables;
            heap->taskLimit = got;
            atomic_store_explicit(&heap->taskCursor, 0, memory_order_release);
            // `helix_dispatchTaskLocked` synchronously joins all helpers before
            // returning, so stack-local `batchIds` remains live for the task.
            helix_dispatchTaskLocked(heap, HELIX_TASK_RECLAIM_REGIONS, got,
                                     false, &skewWarn);
            heap->activeReclaimIds = NULL;
            heap->activeReclaimCount = 0U;
            mutex_unlock(&heap->taskDispatchLock);
            helix_emitTaskSkewWarnSafe(&skewWarn);
        } else {
            for (uint32_t k = 0U; k < got; k++) {
                HelixSynchronizer_YieldIfStopPending();
                HelixHeap_ClearRegionMetadata(heap, batchIds[k],
                                              clearOldTables);
            }
        }

        HelixVerify_ReleaseOrQuarantineBatch(heap, batchIds, got);
        atomic_fetch_sub_explicit(&heap->reclaimDrainsInFlight, 1U,
                                  memory_order_release);
        atomic_fetch_add_explicit(&heap->reclaimStreamBatches, 1ULL,
                                  memory_order_relaxed);
    }
    // Quiesce any concurrent `Managed` mutator on-demand steals AND any
    // concurrent peer drainer batches so zero `HelixHeap_ClearRegionMetadata`
    // writes remain in flight before the caller resumes Old Mark
    // (`HelixYoungGC.c`) or begins `OLD_UPDATE_REFS`.
    while (UNLIKELY(atomic_load_explicit(&heap->reclaimStealsInFlight,
                                         memory_order_acquire) != 0U ||
                    atomic_load_explicit(&heap->reclaimDrainsInFlight,
                                         memory_order_acquire) != 0U)) {
        HelixSynchronizer_YieldIfStopPending();
        HelixMutator_SafeYieldBackoff(currentMutatorThread != NULL);
    }
}

void HelixHeap_FinishDeferredReclaim(HelixHeap *heap, const uint32_t *regionIds,
                                     uint32_t count, bool clearOldTables) {
    if (count == 0U || regionIds == NULL)
        return;

    mutex_lock(&heap->regionLock);
    for (uint32_t k = 0U; k < count; k++) {
        helixReclaimQueuePushLocked(heap, regionIds[k], clearOldTables);
    }
    mutex_unlock(&heap->regionLock);

    HelixHeap_DrainQueuedReclaim(heap, clearOldTables);
}

HELIX_INTERNAL bool helix_holdFreeRegionSTW(HelixHeap *heap,
                                            uint32_t regionId) {
    mutex_lock(&heap->regionLock);
    HelixHeap_DrainHotFreeMagLocked(heap);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (regionId >= committed ||
        atomic_load_explicit(&heap->regions[regionId].state,
                             memory_order_relaxed) != HELIX_REGION_FREE) {
        mutex_unlock(&heap->regionLock);
        return false;
    }
    helixFreeBitmapRemoveRangeLocked(heap, regionId, 1U);
    atomic_store_explicit(&heap->regions[regionId].state, HELIX_REGION_RESERVED,
                          memory_order_release);
    HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_FREE,
                                       HELIX_REGION_RESERVED);
    mutex_unlock(&heap->regionLock);
    return true;
}

HELIX_INTERNAL void helix_releaseHeldFreeRegionSTW(HelixHeap *heap,
                                                   uint32_t regionId) {
    mutex_lock(&heap->regionLock);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    if (regionId < committed &&
        atomic_load_explicit(&heap->regions[regionId].state,
                             memory_order_relaxed) == HELIX_REGION_RESERVED) {
        atomic_store_explicit(&heap->regions[regionId].state, HELIX_REGION_FREE,
                              memory_order_release);
        HelixHeap_AccountRegionStateChange(heap, HELIX_REGION_RESERVED,
                                           HELIX_REGION_FREE);
        helixFreeBitmapAddLocked(heap, regionId);
        atomic_fetch_add_explicit(&heap->freeRegionCount, 1U,
                                  memory_order_release);
    }
    mutex_unlock(&heap->regionLock);
}

void HelixHeap_FreeRegion(HelixHeap *heap, uint32_t regionId) {
    HelixHeap_ClearRegionMetadata(
        heap, regionId,
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire));
    HelixHeap_DeferFreeRegionSTW(heap, regionId);
    HelixVerify_ReleaseOrQuarantineBatch(heap, &regionId, 1U);
}

void HelixHeap_FreeHumongous(HelixHeap *heap, uint32_t startRegionId) {
    uint32_t span = heap->regions[startRegionId].humongousSpan;
    if (span == 0)
        span = 1;
    for (uint32_t i = 0; i < span; i++) {
        HelixHeap_FreeRegion(heap, startRegionId + i);
    }
}

// =============================================================================
// Exact Object Lookup via AllocBitmap (supports conservative interior pointers)
// =============================================================================
static inline INLINE bool helixIsPlausibleRttiPtr(const HelixHeap *heap,
                                                  uintptr_t headerWord,
                                                  const Rtti *rtti) {
#ifdef USES_COMPACT_CLASS_REF
    int32_t classRef = (int32_t)(uint32_t)(headerWord >> 32);
    if (UNLIKELY(classRef == 0 || ((uint32_t)classRef & 7U) != 0U)) {
        return false;
    }
#else
    (void)headerWord;
#endif
    uintptr_t addr = (uintptr_t)rtti;
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (UNLIKELY(addr < 4096U)) {
        return false;
    }
#else
    if (UNLIKELY(addr == 0U)) {
        return false;
    }
#endif
    if (UNLIKELY((addr & (_Alignof(Rtti) - 1U)) != 0U ||
                 HelixHeap_ContainsAddr(heap, addr))) {
        return false;
    }
    const SNStaticSection *clsSec = scalanative_static_classinfo_section();
    if (clsSec != NULL && clsSec->start != NULL &&
        clsSec->end > clsSec->start &&
        (size_t)((uintptr_t)clsSec->end - (uintptr_t)clsSec->start) >=
            sizeof(Rtti)) {
        uintptr_t lo = (uintptr_t)clsSec->start;
        uintptr_t hi = (uintptr_t)clsSec->end;
        if (LIKELY(addr >= lo && addr <= hi - sizeof(Rtti))) {
            return true;
        }
        const void *rtStart = scalanative_runtime_class_pool();
        size_t rtSize = scalanative_runtime_class_pool_size();
        if (rtStart != NULL && rtSize >= sizeof(Rtti)) {
            uintptr_t rtLo = (uintptr_t)rtStart;
            if (addr >= rtLo && addr - rtLo <= rtSize - sizeof(Rtti)) {
                return true;
            }
        }
        return false;
    }
    return true;
}

static inline INLINE size_t helixSafeSizeFromHeader(const HelixHeap *heap,
                                                    const Object *obj,
                                                    uintptr_t h) {
    const Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (UNLIKELY(!helixIsPlausibleRttiPtr(heap, h, rtti))) {
        return 0U;
    }
    size_t rawSize;
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        const ArrayHeader *arrayHeader = (const ArrayHeader *)obj;
        if (UNLIKELY(arrayHeader->length < 0)) {
            return 0U;
        }
        size_t stride = Array_Stride(arrayHeader);
        size_t maxBody = heap->heapMaxBytes > sizeof(ArrayHeader)
                             ? (heap->heapMaxBytes - sizeof(ArrayHeader))
                             : 0U;
        if (stride > 0U &&
            UNLIKELY((size_t)arrayHeader->length > maxBody / stride)) {
            return 0U;
        }
        rawSize = sizeof(ArrayHeader) + (size_t)arrayHeader->length * stride;
    } else {
        if (UNLIKELY(rtti->size < 0 ||
                     (size_t)rtti->size > heap->heapMaxBytes)) {
            return 0U;
        }
        rawSize = (size_t)rtti->size;
    }
    if (rawSize < sizeof(ObjectHeader)) {
        rawSize = sizeof(ObjectHeader);
    }
    return Helix_AlignUp(rawSize, HELIX_ALLOC_ALIGNMENT);
}

static NOINLINE size_t helixSafeForwardedObjectSize(const HelixHeap *heap,
                                                    uintptr_t h) {
    Object *first = HelixObject_ForwardedAddr(h);
    if (UNLIKELY(!HelixHeap_ContainsPtr(heap, first))) {
        return 0U;
    }
    const Object *fwd = (const Object *)HelixObject_ResolveForwarded(first);
    if (UNLIKELY(!HelixHeap_ContainsPtr(heap, fwd))) {
        return 0U;
    }
    uintptr_t fh = HelixObject_LoadHeaderAcquire(fwd);
    if (UNLIKELY(fh == 0U || HelixObject_IsForwardedWord(fh))) {
        return 0U;
    }
    return helixSafeSizeFromHeader(heap, fwd, fh);
}

static inline INLINE size_t helixSafeAlignedObjectSize(const HelixHeap *heap,
                                                       const Object *obj,
                                                       uintptr_t h) {
    if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
        return helixSafeForwardedObjectSize(heap, h);
    }
    return helixSafeSizeFromHeader(heap, obj, h);
}

// Publish monotonic object-start bits into `allocBitmap` without triggering
// cross-core RFO write-invalidation traffic when sibling workers traverse
// overlapping TLAB prefixes whose bits are already materialized.
static inline INLINE void
helixPublishAllocBitmapWord(HelixHeap *heap, size_t wordIdx, uint64_t mask) {
    uint64_t prev = atomic_load_explicit(&heap->allocBitmap.words[wordIdx],
                                         memory_order_acquire);
    if ((prev & mask) != mask) {
        atomic_fetch_or_explicit(&heap->allocBitmap.words[wordIdx], mask,
                                 memory_order_release);
    }
}

static void materializeYoungRegionBitmapLocked(HelixHeap *heap,
                                               uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    if (top <= base)
        return;

    size_t gCur = HelixHeap_GranuleIndex(heap, base);
    size_t gTop = HelixHeap_GranuleIndex(heap, top);
    size_t anchorG = 0;
    while (gCur < gTop &&
           HelixBitmap_FindNextSet(&heap->allocBitmap, gCur, gTop, &anchorG)) {
        uintptr_t anchorAddr = HelixHeap_AddrForGranule(heap, anchorG);
        uintptr_t p = anchorAddr;
        size_t curWordIdx = SIZE_MAX;
        uint64_t curWordMask = 0ULL;

        while (p < top) {
            const Object *curObj = (const Object *)p;
            uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
            if (h == 0) {
                size_t zeroG = HelixHeap_GranuleIndex(heap, p);
                if (p == anchorAddr ||
                    HelixBitmap_Test(&heap->allocBitmap, zeroG)) {
                    // Empty TLAB/snapshot anchor with no object written; clear
                    // so subsequent HELIX_BM_FULL scans never read a zero
                    // header.
                    HelixBitmap_ClearBitAtomic(&heap->allocBitmap, zeroG);
                }
                break;
            }
            if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
                h = HelixObject_LoadHeaderAcquire(curObj);
            }
            size_t step = helixSafeAlignedObjectSize(heap, curObj, h);
            if (UNLIKELY(step == 0U)) {
                break;
            }
            size_t g = HelixHeap_GranuleIndex(heap, p);
            size_t wIdx = g >> 6;
            uint64_t bit = 1ULL << (g & 63U);
            if (wIdx == curWordIdx) {
                curWordMask |= bit;
            } else {
                if (curWordMask != 0ULL) {
                    helixPublishAllocBitmapWord(heap, curWordIdx, curWordMask);
                }
                curWordIdx = wIdx;
                curWordMask = bit;
            }
            p += step;
        }
        if (curWordMask != 0ULL) {
            helixPublishAllocBitmapWord(heap, curWordIdx, curWordMask);
        }
        if (p >= top)
            break;
        gCur = HelixHeap_GranuleIndex(heap, p) + 1U;
    }
}

bool HelixHeap_VerifyObjectStartInSlice(HelixHeap *heap, uint32_t regionId,
                                        const Object *obj) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    uintptr_t addr = (uintptr_t)obj;
    if (addr < base || addr >= top) {
        return false;
    }
    size_t minGranule = HelixHeap_GranuleIndex(heap, base);
    size_t targetGranule = HelixHeap_GranuleIndex(heap, addr);
    size_t foundGranule = 0;
    if (!HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule, targetGranule,
                                 &foundGranule)) {
        return false;
    }
    uintptr_t p = HelixHeap_AddrForGranule(heap, foundGranule);
    while (p <= addr && p < top) {
        const Object *curObj = (const Object *)p;
        uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
        if (h == 0) {
            return false;
        }
        if (p == addr) {
            return true;
        }
        if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
            h = HelixObject_LoadHeaderAcquire(curObj);
        }
        size_t step = helixSafeAlignedObjectSize(heap, curObj, h);
        if (UNLIKELY(step == 0U)) {
            return false;
        }
        p += step;
    }
    return false;
}

bool HelixHeap_VerifyAndMaterializeObjectStartInSlice(HelixHeap *heap,
                                                      uint32_t regionId,
                                                      const Object *obj) {
    HelixRegion *r = &heap->regions[regionId];
    uintptr_t base =
        HelixRegion_Base(heap->heapBase, heap->regionShift, regionId);
    uintptr_t top = atomic_load_explicit(&r->top, memory_order_acquire);
    uintptr_t addr = (uintptr_t)obj;
    if (addr < base || addr >= top) {
        return false;
    }
    size_t targetGranule = HelixHeap_GranuleIndex(heap, addr);
    if (LIKELY(HelixBitmap_Test(&heap->allocBitmap, targetGranule))) {
        return true;
    }
    size_t minGranule = HelixHeap_GranuleIndex(heap, base);
    size_t foundGranule = 0;
    if (!HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule, targetGranule,
                                 &foundGranule)) {
        return false;
    }

    // Walk ONLY the local TLAB slice containing `obj` plus an 8 KB lookahead
    // window, publishing valid object starts into `allocBitmap` so sibling
    // objects in the same surviving graph hit O(1) without materializing dead
    // TLAB slices across 2-128 MB Young regions.
    uintptr_t p = HelixHeap_AddrForGranule(heap, foundGranule);
    uintptr_t lookaheadEnd = addr + (size_t)8192U;
    if (lookaheadEnd < addr || lookaheadEnd > top) {
        lookaheadEnd = top;
    }
    bool matched = false;
    size_t curWordIdx = SIZE_MAX;
    uint64_t curWordMask = 0ULL;

    while (p < lookaheadEnd) {
        const Object *curObj = (const Object *)p;
        uintptr_t h = HelixObject_LoadHeaderRelaxed(curObj);
        if (h == 0) {
            break;
        }
        if (UNLIKELY(HelixObject_IsForwardedWord(h))) {
            h = HelixObject_LoadHeaderAcquire(curObj);
        }
        size_t step = helixSafeAlignedObjectSize(heap, curObj, h);
        if (UNLIKELY(step == 0U)) {
            break;
        }
        if (p == addr) {
            matched = true;
        }
        size_t g = HelixHeap_GranuleIndex(heap, p);
        size_t wIdx = g >> 6;
        uint64_t bit = 1ULL << (g & 63U);
        if (wIdx == curWordIdx) {
            curWordMask |= bit;
        } else {
            if (curWordMask != 0ULL) {
                helixPublishAllocBitmapWord(heap, curWordIdx, curWordMask);
            }
            curWordIdx = wIdx;
            curWordMask = bit;
        }
        p += step;
        if (!matched && p > addr) {
            break;
        }
    }
    if (curWordMask != 0ULL) {
        helixPublishAllocBitmapWord(heap, curWordIdx, curWordMask);
    }
    return matched;
}

bool HelixHeap_TryEnsureRegionBitmapMaterialized(HelixHeap *heap,
                                                 uint32_t regionId) {
    HelixRegion *r = &heap->regions[regionId];
    if (LIKELY(atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
               HELIX_BM_FULL)) {
        return true;
    }
    uint8_t expected = HELIX_BM_ANCHORS_ONLY;
    if (atomic_compare_exchange_strong_explicit(
            &r->bitmapState, &expected, HELIX_BM_MATERIALIZING,
            memory_order_acq_rel, memory_order_acquire)) {
        HelixActivePool_ClearRegion(&heap->activeYoungPool, regionId);
        HelixActivePool_ClearRegion(&heap->activeYoungLeafPool, regionId);
        materializeYoungRegionBitmapLocked(heap, regionId);
        atomic_store_explicit(&r->bitmapState, HELIX_BM_FULL,
                              memory_order_release);
        return true;
    }
    return atomic_load_explicit(&r->bitmapState, memory_order_acquire) ==
           HELIX_BM_FULL;
}

void HelixHeap_EnsureRegionBitmapMaterialized(HelixHeap *heap,
                                              uint32_t regionId) {
    if (LIKELY(HelixHeap_TryEnsureRegionBitmapMaterialized(heap, regionId))) {
        return;
    }
    HelixRegion *r = &heap->regions[regionId];
    while (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
           HELIX_BM_FULL) {
        Helix_CpuPause();
    }
}

Object *HelixHeap_FindObjectContainingEx(HelixHeap *heap, uintptr_t addr,
                                         bool allowAnchorBackfill) {
    if (!HelixHeap_ContainsAddr(heap, addr))
        return NULL;

    uint32_t rIdx = HelixHeap_RegionIndex(heap, addr);
    if (rIdx >= HelixHeap_CommittedRegions(heap))
        return NULL;

    HelixRegion *r = &heap->regions[rIdx];
    HelixRegionState st =
        (HelixRegionState)atomic_load_explicit(&r->state, memory_order_acquire);
    if (HelixRegion_IsInactiveState(st)) {
        return NULL;
    }

    if (st == HELIX_REGION_HUMONGOUS_START ||
        st == HELIX_REGION_HUMONGOUS_CONT) {
        uint32_t startIdx = rIdx;
        while (startIdx > 0 &&
               atomic_load_explicit(&heap->regions[startIdx].state,
                                    memory_order_acquire) ==
                   HELIX_REGION_HUMONGOUS_CONT) {
            startIdx--;
        }
        if (atomic_load_explicit(&heap->regions[startIdx].state,
                                 memory_order_acquire) !=
            HELIX_REGION_HUMONGOUS_START) {
            return NULL;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, startIdx);
        size_t g = HelixHeap_GranuleIndex(heap, base);
        if (!HelixBitmap_Test(&heap->allocBitmap, g))
            return NULL;
        Object *obj = (Object *)base;
        uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
        if (HelixObject_IsForwardedWord(h))
            return obj;
        size_t size = helixSafeSizeFromHeader(heap, obj, h);
        return (addr < base + size) ? obj : NULL;
    }

    uintptr_t regionBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, rIdx);
    uintptr_t regionTop = atomic_load_explicit(&r->top, memory_order_acquire);
    if (addr < regionBase || addr >= regionTop) {
        return NULL;
    }

    uintptr_t alignedAddr = addr & HELIX_ALLOC_ALIGNMENT_MASK;
    uint32_t minRegionId = HelixHeap_SuperHeadId(heap, rIdx);
    uintptr_t minBase =
        HelixRegion_Base(heap->heapBase, heap->regionShift, minRegionId);
    size_t minGranule = HelixHeap_GranuleIndex(heap, minBase);
    size_t startGranule = HelixHeap_GranuleIndex(heap, alignedAddr);
    size_t foundGranule = 0;

    if (addr == alignedAddr &&
        HelixBitmap_Test(&heap->allocBitmap, startGranule)) {
        foundGranule = startGranule;
    } else if (!HelixBitmap_FindPrevSet(&heap->allocBitmap, minGranule,
                                        startGranule, &foundGranule)) {
        return NULL;
    }

    if (atomic_load_explicit(&r->bitmapState, memory_order_acquire) !=
        HELIX_BM_FULL) {
        uintptr_t p = HelixHeap_AddrForGranule(heap, foundGranule);
        size_t lastWord = foundGranule >> 6;
        while (p <= alignedAddr && p < regionTop) {
            const Object *curObj = (const Object *)p;
            uintptr_t h = HelixObject_LoadHeaderAcquire(curObj);
            if (h == 0) {
                return NULL;
            }
            size_t sz = helixSafeAlignedObjectSize(heap, curObj, h);
            if (UNLIKELY(sz == 0U)) {
                return NULL;
            }
            size_t g = HelixHeap_GranuleIndex(heap, p);
            size_t wIdx = g >> 6;
            // Cache one valid object-start anchor per 512B bitmap word crossed
            // and the matched object start itself so subsequent conservative
            // scans hit O(1) instead of re-walking the whole TLAB slice.
            if (allowAnchorBackfill && wIdx != lastWord) {
                HelixBitmap_SetAtomic(&heap->allocBitmap, g);
                lastWord = wIdx;
            }
            if (addr < p + sz) {
                if (allowAnchorBackfill && g != foundGranule) {
                    HelixBitmap_SetAtomic(&heap->allocBitmap, g);
                }
                return (Object *)curObj;
            }
            p += sz;
        }
        return NULL;
    }

    uintptr_t objAddr = HelixHeap_AddrForGranule(heap, foundGranule);
    Object *obj = (Object *)objAddr;
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0)) {
        return NULL;
    }
    size_t size = helixSafeAlignedObjectSize(heap, obj, h);

    return (addr < objAddr + size) ? obj : NULL;
}

#define HELIX_SPECIAL_HASH_TOMBSTONE UINT32_MAX

static inline size_t helixSpecialPtrHash(const Object *obj, size_t mask) {
    return (size_t)HelixSwar_MixPtr((const void *)obj) & mask;
}

static void helixRebuildSpecialHashForMinCapLocked(HelixHeap *heap,
                                                   size_t minEntries) {
    size_t count = heap->specialObjectCount;
    size_t baseEntries = count > minEntries ? count : minEntries;
    size_t targetCap = 64U;
    size_t wantCap =
        (baseEntries <= SIZE_MAX / 4U) ? (baseEntries * 4U) : (SIZE_MAX / 2U);
    while (targetCap < wantCap && targetCap <= SIZE_MAX / 2U) {
        targetCap <<= 1;
    }
    if (heap->specialObjectHash == NULL ||
        heap->specialObjectHashCap < targetCap ||
        (minEntries == 0U && heap->specialObjectHashCap > 1024U &&
         targetCap * 4U <= heap->specialObjectHashCap)) {
        uint32_t *newTbl = (uint32_t *)HelixFootprint_Calloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, targetCap, sizeof(uint32_t));
        if (newTbl == NULL) {
            // OOM fallback: disable hash index gracefully (linear fallback).
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                                heap->specialObjectHash,
                                heap->specialObjectHashCap * sizeof(uint32_t));
            heap->specialObjectHash = NULL;
            heap->specialObjectHashCap = 0U;
            heap->specialObjectHashTombstones = 0U;
            heap->specialObjectHashSynced = SIZE_MAX;
            return;
        }
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                            heap->specialObjectHash,
                            heap->specialObjectHashCap * sizeof(uint32_t));
        heap->specialObjectHash = newTbl;
        heap->specialObjectHashCap = targetCap;
    } else {
        memset(heap->specialObjectHash, 0,
               heap->specialObjectHashCap * sizeof(uint32_t));
    }
    heap->specialObjectHashTombstones = 0;
    size_t mask = heap->specialObjectHashCap - 1U;
    size_t oldPrefix = heap->specialOldPrefix;
    if (oldPrefix > count) {
        oldPrefix = count;
    }
    size_t outIdx = 0U;
    size_t newOldPrefix = 0U;
    for (size_t i = 0U; i < count; i++) {
        HelixSpecialEntry entry = heap->specialObjects[i];
        Object *obj = entry.obj;
        if (obj == NULL)
            continue;
        size_t pos = helixSpecialPtrHash(obj, mask);
        bool dup = false;
        while (heap->specialObjectHash[pos] != 0U) {
            size_t existingIdx = (size_t)(heap->specialObjectHash[pos] - 1U);
            if (existingIdx < outIdx &&
                heap->specialObjects[existingIdx].obj == obj) {
                // Conservative dedup merge: clear mutable caches while
                // preserving verified `HELIX_SPECIAL_IMMUTABLE_YOUNG_CLEAN`.
                HelixSpecialEntry_ClearMutableCaches(
                    &heap->specialObjects[existingIdx]);
                dup = true;
                break;
            }
            pos = (pos + 1U) & mask;
        }
        if (dup)
            continue;
        if (outIdx != i) {
            heap->specialObjects[outIdx] = entry;
        }
        heap->specialObjectHash[pos] = (uint32_t)(outIdx + 1U);
        outIdx++;
        if (i < oldPrefix) {
            newOldPrefix = outIdx;
        }
    }
    heap->specialOldPrefix = newOldPrefix;
    heap->specialObjectCount = outIdx;
    atomic_store_explicit(&heap->specialObjectCountHint, outIdx,
                          memory_order_relaxed);
    heap->specialObjectHashSynced = outIdx;
    atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, false,
                          memory_order_release);
}

void HelixHeap_RebuildSpecialHashLocked(HelixHeap *heap) {
    helixRebuildSpecialHashForMinCapLocked(heap, 0U);
}

void HelixHeap_RebuildSpecialHashIfNeeded(HelixHeap *heap) {
    if (heap == NULL ||
        LIKELY(!atomic_load_explicit(&heap->specialObjectHashNeedsRebuild,
                                     memory_order_acquire))) {
        return;
    }
    helix_mutex_lock(&heap->specialObjectsLock);
    HelixHeap_ShrinkSpecialObjectsLocked(heap);
    if (heap->specialObjectCount > 0U &&
        (heap->specialObjectHash == NULL ||
         heap->specialObjectHashSynced != heap->specialObjectCount)) {
        HelixHeap_RebuildSpecialHashLocked(heap);
    } else {
        atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, false,
                              memory_order_release);
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
}

void HelixHeap_SpecialHashDeleteLocked(HelixHeap *heap, Object *obj) {
    if (obj == NULL || heap->specialObjectHash == NULL ||
        heap->specialObjectHashCap == 0U ||
        heap->specialObjectHashSynced != heap->specialObjectCount) {
        return;
    }
    size_t mask = heap->specialObjectHashCap - 1U;
    size_t pos = helixSpecialPtrHash(obj, mask);
    for (size_t probes = 0U; probes < heap->specialObjectHashCap; probes++) {
        uint32_t slot = heap->specialObjectHash[pos];
        if (slot == 0U) {
            return;
        }
        if (slot != HELIX_SPECIAL_HASH_TOMBSTONE) {
            size_t idx = (size_t)(slot - 1U);
            if (idx < heap->specialObjectCount &&
                heap->specialObjects[idx].obj == obj) {
                heap->specialObjectHash[pos] = HELIX_SPECIAL_HASH_TOMBSTONE;
                heap->specialObjectHashTombstones++;
                return;
            }
        }
        pos = (pos + 1U) & mask;
    }
}

// Caller must hold `specialObjectsLock` and have pre-verified load factor
// `(maxCount + tombstones + 1) * 2 <= specialObjectHashCap` so no rehash can
// ever occur mid-loop. Returns true if inserted, false if duplicate.
bool HelixHeap_SpecialHashInsertIfAbsentNoRehashLocked(HelixHeap *heap,
                                                       Object *obj,
                                                       size_t idx) {
    if (obj == NULL || heap->specialObjectHash == NULL ||
        heap->specialObjectHashCap == 0U) {
        return true;
    }
    size_t mask = heap->specialObjectHashCap - 1U;
    size_t pos = helixSpecialPtrHash(obj, mask);
    size_t firstTomb = SIZE_MAX;
    for (size_t probes = 0U; probes < heap->specialObjectHashCap; probes++) {
        uint32_t slot = heap->specialObjectHash[pos];
        if (slot == 0U) {
            size_t dst = (firstTomb != SIZE_MAX) ? firstTomb : pos;
            if (firstTomb != SIZE_MAX &&
                heap->specialObjectHashTombstones > 0U) {
                heap->specialObjectHashTombstones--;
            }
            heap->specialObjectHash[dst] = (uint32_t)(idx + 1U);
            return true;
        }
        if (slot == HELIX_SPECIAL_HASH_TOMBSTONE) {
            if (firstTomb == SIZE_MAX)
                firstTomb = pos;
        } else {
            size_t curIdx = (size_t)(slot - 1U);
            if (curIdx < heap->specialObjectCount &&
                heap->specialObjects[curIdx].obj == obj) {
                HelixSpecialEntry_ClearMutableCaches(
                    &heap->specialObjects[curIdx]);
                atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                                      memory_order_relaxed);
                return false;
            }
        }
        pos = (pos + 1U) & mask;
    }
    return true;
}

static NOINLINE HELIX_CALLS_CHECKED bool
helixRegisterSpecialObjectUniqueLocked(HelixHeap *heap, Object *obj) {
    if (heap->specialObjectHash == NULL ||
        heap->specialObjectHashSynced != heap->specialObjectCount ||
        (heap->specialObjectCount + heap->specialObjectHashTombstones + 1U) *
                2U >
            heap->specialObjectHashCap) {
        HelixHeap_RebuildSpecialHashLocked(heap);
    }

    if (LIKELY(heap->specialObjectHash != NULL &&
               heap->specialObjectHashCap > 0U)) {
        size_t mask = heap->specialObjectHashCap - 1U;
        size_t pos = helixSpecialPtrHash(obj, mask);
        size_t firstTomb = SIZE_MAX;
        for (size_t probes = 0U; probes < heap->specialObjectHashCap;
             probes++) {
            uint32_t slot = heap->specialObjectHash[pos];
            if (slot == 0U) {
                if (heap->specialObjectCount == heap->specialObjectCap) {
                    size_t newCap = heap->specialObjectCap == 0
                                        ? 32
                                        : heap->specialObjectCap * 2;
                    HelixSpecialEntry *items =
                        (HelixSpecialEntry *)HelixFootprint_Realloc(
                            HELIX_FOOTPRINT_RUNTIME_BUFFERS,
                            heap->specialObjects,
                            heap->specialObjectCap * sizeof(HelixSpecialEntry),
                            newCap * sizeof(HelixSpecialEntry));
                    if (items == NULL) {
                        GC_LOG_ERROR(
                            "Helix GC: OOM growing specialObjects to %zu "
                            "entries",
                            newCap);
                        return false;
                    }
                    heap->specialObjects = items;
                    heap->specialObjectCap = newCap;
                }
                size_t newIdx = heap->specialObjectCount;
                heap->specialObjects[newIdx].obj = obj;
                HelixSpecialEntry_ClearAllCaches(&heap->specialObjects[newIdx]);
                heap->specialObjectCount = newIdx + 1U;
                atomic_store_explicit(&heap->specialObjectCountHint,
                                      heap->specialObjectCount,
                                      memory_order_relaxed);
                size_t dst = (firstTomb != SIZE_MAX) ? firstTomb : pos;
                if (firstTomb != SIZE_MAX &&
                    heap->specialObjectHashTombstones > 0U) {
                    heap->specialObjectHashTombstones--;
                }
                heap->specialObjectHash[dst] = (uint32_t)(newIdx + 1U);
                heap->specialObjectHashSynced = heap->specialObjectCount;
                atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                                      memory_order_relaxed);
                return true;
            }
            if (slot == HELIX_SPECIAL_HASH_TOMBSTONE) {
                if (firstTomb == SIZE_MAX)
                    firstTomb = pos;
            } else {
                size_t idx = (size_t)(slot - 1U);
                if (idx < heap->specialObjectCount &&
                    heap->specialObjects[idx].obj == obj) {
                    HelixSpecialEntry_ClearMutableCaches(
                        &heap->specialObjects[idx]);
                    atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                                          memory_order_relaxed);
                    return true;
                }
            }
            pos = (pos + 1U) & mask;
        }
    }

    // OOM fallback linear scan (only reached if hash calloc failed).
    for (size_t i = 0; i < heap->specialObjectCount; i++) {
        if (heap->specialObjects[i].obj == obj) {
            HelixSpecialEntry_ClearMutableCaches(&heap->specialObjects[i]);
            atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                                  memory_order_relaxed);
            return true;
        }
    }
    if (heap->specialObjectCount == heap->specialObjectCap) {
        size_t newCap =
            heap->specialObjectCap == 0 ? 32 : heap->specialObjectCap * 2;
        HelixSpecialEntry *items = (HelixSpecialEntry *)HelixFootprint_Realloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->specialObjects,
            heap->specialObjectCap * sizeof(HelixSpecialEntry),
            newCap * sizeof(HelixSpecialEntry));
        if (items == NULL) {
            GC_LOG_ERROR("Helix GC: OOM growing specialObjects to %zu entries",
                         newCap);
            return false;
        }
        heap->specialObjects = items;
        heap->specialObjectCap = newCap;
    }
    heap->specialObjects[heap->specialObjectCount].obj = obj;
    HelixSpecialEntry_ClearAllCaches(
        &heap->specialObjects[heap->specialObjectCount]);
    heap->specialObjectCount++;
    atomic_store_explicit(&heap->specialObjectCountHint,
                          heap->specialObjectCount, memory_order_relaxed);
    atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                          memory_order_relaxed);
    return true;
}

static bool helixEnsureSpecialArrayCapLocked(HelixHeap *heap,
                                             size_t additionalItems)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    if (additionalItems == 0U) {
        return true;
    }
    if (additionalItems > SIZE_MAX - heap->specialObjectCount) {
        return false;
    }
    size_t maxCount = heap->specialObjectCount + additionalItems;
    if (maxCount > heap->specialObjectCap) {
        size_t newCap =
            heap->specialObjectCap == 0U ? 64U : heap->specialObjectCap;
        while (newCap < maxCount) {
            if (newCap > SIZE_MAX / 2U) {
                return false;
            }
            newCap <<= 1;
        }
        if (newCap > SIZE_MAX / sizeof(HelixSpecialEntry)) {
            return false;
        }
        HelixSpecialEntry *items = (HelixSpecialEntry *)HelixFootprint_Realloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->specialObjects,
            heap->specialObjectCap * sizeof(HelixSpecialEntry),
            newCap * sizeof(HelixSpecialEntry));
        if (items == NULL) {
            GC_LOG_ERROR("Helix GC: OOM growing specialObjects to %zu entries",
                         newCap);
            return false;
        }
        heap->specialObjects = items;
        heap->specialObjectCap = newCap;
    }
    return true;
}

static bool helixSpecialHashFitsLocked(const HelixHeap *heap,
                                       size_t additionalItems)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    if (heap->specialObjectHash == NULL || heap->specialObjectHashCap == 0U ||
        heap->specialObjectHashSynced != heap->specialObjectCount) {
        return false;
    }
    if (additionalItems > SIZE_MAX - heap->specialObjectCount) {
        return false;
    }
    size_t maxAfter = heap->specialObjectCount + additionalItems;
    size_t halfCap = heap->specialObjectHashCap >> 1;
    return maxAfter <= halfCap &&
           heap->specialObjectHashTombstones <= halfCap - maxAfter;
}

static bool helixEnsureSpecialBatchCapLocked(HelixHeap *heap,
                                             size_t additionalItems)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    if (!helixEnsureSpecialArrayCapLocked(heap, additionalItems)) {
        return false;
    }
    if (additionalItems == 0U) {
        return true;
    }
    size_t maxCount = heap->specialObjectCount + additionalItems;
    if (!helixSpecialHashFitsLocked(heap, additionalItems)) {
        helixRebuildSpecialHashForMinCapLocked(heap, maxCount);
    }
    return true;
}

static void helixAppendSpecialArrayRawLocked(HelixHeap *heap, Object **objs,
                                             size_t count, bool dropResumed)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    bool anyMutated = false;
    for (size_t i = 0U; i < count; i++) {
        if (i + 8U < count && objs[i + 8U] != NULL) {
            HelixSwar_PrefetchReadL1(objs[i + 8U]);
        }
        Object *obj = objs[i];
        if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
            continue;
        obj = HelixObject_ResolveForwarded(obj);
        if (dropResumed && (HelixObject_IsResumedTracerOwner(obj) ||
                            HelixObject_IsPermanentOffHeapImmutableRawPtr(
                                heap->heapBase, heap->heapMaxBytes, obj)))
            continue;
        size_t newIdx = heap->specialObjectCount;
        heap->specialObjects[newIdx].obj = obj;
        HelixSpecialEntry_ClearAllCaches(&heap->specialObjects[newIdx]);
        heap->specialObjectCount = newIdx + 1U;
        anyMutated = true;
    }
    if (anyMutated) {
        heap->specialObjectHashSynced = SIZE_MAX;
        atomic_store_explicit(&heap->specialObjectHashNeedsRebuild, true,
                              memory_order_release);
        atomic_store_explicit(&heap->specialObjectCountHint,
                              heap->specialObjectCount, memory_order_relaxed);
        atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                              memory_order_relaxed);
    }
}

static bool helixInsertSpecialArrayFastLocked(HelixHeap *heap, Object **objs,
                                              size_t count, bool dropResumed,
                                              bool hashPreChecked)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    if (hashPreChecked && heap->specialObjectHash != NULL &&
        heap->specialObjectHashCap > 0U &&
        heap->specialObjectHashSynced == heap->specialObjectCount) {
        bool anyMutated = false;
        for (size_t i = 0U; i < count; i++) {
            if (i + 8U < count && objs[i + 8U] != NULL) {
                HelixSwar_PrefetchReadL1(objs[i + 8U]);
            }
            Object *obj = objs[i];
            if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
                continue;
            obj = HelixObject_ResolveForwarded(obj);
            if (dropResumed && (HelixObject_IsResumedTracerOwner(obj) ||
                                HelixObject_IsPermanentOffHeapImmutableRawPtr(
                                    heap->heapBase, heap->heapMaxBytes, obj)))
                continue;
            size_t newIdx = heap->specialObjectCount;
            if (HelixHeap_SpecialHashInsertIfAbsentNoRehashLocked(heap, obj,
                                                                  newIdx)) {
                heap->specialObjects[newIdx].obj = obj;
                HelixSpecialEntry_ClearAllCaches(&heap->specialObjects[newIdx]);
                heap->specialObjectCount = newIdx + 1U;
                heap->specialObjectHashSynced = heap->specialObjectCount;
                anyMutated = true;
            }
        }
        if (anyMutated) {
            atomic_store_explicit(&heap->specialObjectCountHint,
                                  heap->specialObjectCount,
                                  memory_order_relaxed);
            atomic_store_explicit(&heap->lastStwRootScanBytes, 0U,
                                  memory_order_relaxed);
        }
        return true;
    }
    for (size_t i = 0U; i < count; i++) {
        if (i + 8U < count && objs[i + 8U] != NULL) {
            HelixSwar_PrefetchReadL1(objs[i + 8U]);
        }
        Object *obj = objs[i];
        if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
            continue;
        obj = HelixObject_ResolveForwarded(obj);
        if (dropResumed && (HelixObject_IsResumedTracerOwner(obj) ||
                            HelixObject_IsPermanentOffHeapImmutableRawPtr(
                                heap->heapBase, heap->heapMaxBytes, obj)))
            continue;
        if (!helixRegisterSpecialObjectUniqueLocked(heap, obj)) {
            return false;
        }
    }
    return true;
}

static bool helixConsumeSpecialChunksLockedEx(HelixHeap *heap,
                                              HelixSpecialChunk *list,
                                              HelixSpecialChunk **outToFree,
                                              size_t *outConsumedCount,
                                              bool deferHashRebuild)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    size_t totalItems = 0U;
    bool countOverflow = false;
    for (HelixSpecialChunk *c = list; c != NULL; c = c->next) {
        size_t n = c->count;
        if (n > HELIX_SPECIAL_CHUNK_CAP) {
            n = HELIX_SPECIAL_CHUNK_CAP;
        }
        if (n > SIZE_MAX - totalItems) {
            countOverflow = true;
            break;
        }
        totalItems += n;
    }
    if (outConsumedCount != NULL && !countOverflow) {
        *outConsumedCount += totalItems;
    }
    bool deferRaw = deferHashRebuild && !countOverflow &&
                    !helixSpecialHashFitsLocked(heap, totalItems);
    bool ok = !countOverflow &&
              (deferRaw ? helixEnsureSpecialArrayCapLocked(heap, totalItems)
                        : helixEnsureSpecialBatchCapLocked(heap, totalItems));
    bool canFastHash =
        ok && !deferRaw && helixSpecialHashFitsLocked(heap, totalItems) &&
        (heap->specialObjectCount + totalItems <= heap->specialObjectCap);
    HelixSpecialChunk *cur = list;
    while (cur != NULL) {
        HelixSpecialChunk *next = cur->next;
        if (ok) {
            size_t n = cur->count;
            if (n > HELIX_SPECIAL_CHUNK_CAP) {
                n = HELIX_SPECIAL_CHUNK_CAP;
            }
            bool dropResumed =
                (cur->flags & HELIX_SPECIAL_CHUNK_FLAG_DROP_RESUMED) != 0U;
            if (deferRaw) {
                helixAppendSpecialArrayRawLocked(heap, cur->items, n,
                                                 dropResumed);
            } else if (!helixInsertSpecialArrayFastLocked(
                           heap, cur->items, n, dropResumed, canFastHash)) {
                ok = false;
            }
        }
        cur->next = *outToFree;
        *outToFree = cur;
        cur = next;
    }
    return ok;
}

static bool helixConsumeSpecialChunksLocked(HelixHeap *heap,
                                            HelixSpecialChunk *list,
                                            HelixSpecialChunk **outToFree,
                                            size_t *outConsumedCount)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    return helixConsumeSpecialChunksLockedEx(heap, list, outToFree,
                                             outConsumedCount, false);
}

static void helixReleaseSpecialChunks(HelixSpecialChunk *list,
                                      HelixSpecialChunk **outReuse) {
    while (list != NULL) {
        HelixSpecialChunk *next = list->next;
        if (outReuse != NULL && *outReuse == NULL) {
            list->count = 0U;
            list->flags = 0U;
            list->next = NULL;
            *outReuse = list;
        } else {
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, list,
                                sizeof(HelixSpecialChunk));
        }
        list = next;
    }
}

// Blocking drain helper for STW / synchronous callers that already hold
// `specialObjectsLock` without owning the async `specialDrainStatus` token.
static bool helixDrainPendingSpecialChunksLockedEx(
    HelixHeap *heap, HelixSpecialChunk **outToFree, size_t *outConsumedCount,
    bool deferHashRebuild) HELIX_REQUIRES(&heap->specialObjectsLock) {
    bool ok = true;
    for (;;) {
        HelixSpecialChunk *stolen = atomic_exchange_explicit(
            &heap->specialPendingHead, NULL, memory_order_seq_cst);
        if (stolen == NULL) {
            break;
        }
        if (!helixConsumeSpecialChunksLockedEx(
                heap, stolen, outToFree, outConsumedCount, deferHashRebuild)) {
            ok = false;
        }
    }
    return ok;
}

static bool helixDrainPendingSpecialChunksLocked(HelixHeap *heap,
                                                 HelixSpecialChunk **outToFree,
                                                 size_t *outConsumedCount)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    return helixDrainPendingSpecialChunksLockedEx(heap, outToFree,
                                                  outConsumedCount, false);
}

// Caffeine-inspired flat-combining Drain-by-Winner (`BoundedLocalCache.java`
// adapted to C11 RC11/ARMv8):
//   1. Lock-free ABA-free MPSC Treiber push onto `specialPendingHead` (seq_cst)
//   2. Atomic 3-state `specialDrainStatus` election (`IDLE -> PROCESSING <->
//      PROCESSING_MORE`): at most ONE async thread wins `IDLE -> PROCESSING`
//      and acquires `specialObjectsLock`; all concurrent peers signal
//      `PROCESSING_MORE` (or observe it) and return immediately with zero lock
//      contention!
//   3. Proven 100% lossless / zero-stranded-chunks under RC11 & ARMv8 by
//      GenMC microkernel #21 (`caffeine_mpsc_drain_dpor.c`).
static void helixSubmitSpecialChunkAsync(HelixHeap *heap,
                                         HelixSpecialChunk *chunk,
                                         HelixSpecialChunk **outReuse) {
    if (chunk == NULL || chunk->count == 0U) {
        if (chunk != NULL) {
            helixReleaseSpecialChunks(chunk, outReuse);
        }
        return;
    }
    atomic_fetch_add_explicit(&heap->specialMpscSubmissions, 1ULL,
                              memory_order_relaxed);
    HelixSpecialChunk *oldHead =
        atomic_load_explicit(&heap->specialPendingHead, memory_order_relaxed);
    do {
        chunk->next = oldHead;
    } while (!atomic_compare_exchange_weak_explicit(
        &heap->specialPendingHead, &oldHead, chunk, memory_order_seq_cst,
        memory_order_relaxed));

    bool becameWinner = false;
    int st =
        atomic_load_explicit(&heap->specialDrainStatus, memory_order_seq_cst);
    for (;;) {
        if (st == HELIX_SPECIAL_DRAIN_IDLE) {
            if (atomic_compare_exchange_weak_explicit(
                    &heap->specialDrainStatus, &st,
                    HELIX_SPECIAL_DRAIN_PROCESSING, memory_order_seq_cst,
                    memory_order_seq_cst)) {
                becameWinner = true;
                break;
            }
        } else if (st == HELIX_SPECIAL_DRAIN_PROCESSING) {
            if (atomic_compare_exchange_weak_explicit(
                    &heap->specialDrainStatus, &st,
                    HELIX_SPECIAL_DRAIN_PROCESSING_MORE, memory_order_seq_cst,
                    memory_order_seq_cst)) {
                break;
            }
        } else {
            // Already PROCESSING_MORE: active winner's seq_cst reset to
            // PROCESSING + subsequent seq_cst exchange(NULL) is ordered after
            // our push.
            break;
        }
    }
    if (!becameWinner) {
        return;
    }

    HelixSpecialChunk *toFree = NULL;
    bool ok = true;
    helix_mutex_lock(&heap->specialObjectsLock);
    for (;;) {
        HelixSpecialChunk *stolen = atomic_exchange_explicit(
            &heap->specialPendingHead, NULL, memory_order_seq_cst);
        if (stolen != NULL) {
            if (!helixConsumeSpecialChunksLocked(heap, stolen, &toFree, NULL)) {
                ok = false;
            }
        }
        int expected = HELIX_SPECIAL_DRAIN_PROCESSING;
        if (atomic_compare_exchange_strong_explicit(
                &heap->specialDrainStatus, &expected, HELIX_SPECIAL_DRAIN_IDLE,
                memory_order_seq_cst, memory_order_seq_cst)) {
            break;
        }
        // Peer transitioned PROCESSING -> PROCESSING_MORE: reset to PROCESSING
        // before re-stealing `specialPendingHead`.
        atomic_store_explicit(&heap->specialDrainStatus,
                              HELIX_SPECIAL_DRAIN_PROCESSING,
                              memory_order_seq_cst);
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
    helixReleaseSpecialChunks(toFree, outReuse);
    if (UNLIKELY(!ok)) {
        GC_LOG_ERROR("Helix GC: fatal OOM draining pending specialChunks");
        abort();
    }
}

void HelixHeap_DrainPendingSpecialChunks(HelixHeap *heap) {
    if (atomic_load_explicit(&heap->specialPendingHead, memory_order_acquire) ==
            NULL &&
        atomic_load_explicit(&heap->specialDrainStatus, memory_order_acquire) ==
            HELIX_SPECIAL_DRAIN_IDLE) {
        return;
    }
    HelixSpecialChunk *toFree = NULL;
    helix_mutex_lock(&heap->specialObjectsLock);
    bool ok = helixDrainPendingSpecialChunksLocked(heap, &toFree, NULL);
    helix_mutex_unlock(&heap->specialObjectsLock);
    helixReleaseSpecialChunks(toFree, NULL);
    if (UNLIKELY(!ok)) {
        GC_LOG_ERROR("Helix GC: fatal OOM draining pending specialChunks");
        abort();
    }
}

HELIX_CALLS_CHECKED bool HelixHeap_RegisterSpecialObject(HelixHeap *heap,
                                                         Object *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return false;
    HelixSpecialChunk *toFree = NULL;
    helix_mutex_lock(&heap->specialObjectsLock);
    bool ok = true;
    // Opportunistically absorb at most one pending chain without spinning
    // unboundedly under continuous async producers (the elected async winner
    // guarantees any later pushes are drained).
    if (UNLIKELY(atomic_load_explicit(&heap->specialPendingHead,
                                      memory_order_relaxed) != NULL)) {
        HelixSpecialChunk *stolen = atomic_exchange_explicit(
            &heap->specialPendingHead, NULL, memory_order_seq_cst);
        if (stolen != NULL) {
            ok = helixConsumeSpecialChunksLocked(heap, stolen, &toFree, NULL);
        }
    }
    if (ok) {
        ok = helixRegisterSpecialObjectUniqueLocked(heap, obj);
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
    helixReleaseSpecialChunks(toFree, NULL);
    return ok;
}

bool HelixHeap_RegisterSpecialObjectUnique(HelixHeap *heap, Object *obj) {
    return HelixHeap_RegisterSpecialObject(heap, obj);
}

bool HelixHeap_RegisterSpecialObjectBatch(HelixHeap *heap, Object **objs,
                                          size_t count, bool dropResumed) {
    if (objs == NULL || count == 0U)
        return true;
    HelixSpecialChunk *toFree = NULL;
    helix_mutex_lock(&heap->specialObjectsLock);
    bool ok = true;
    if (UNLIKELY(atomic_load_explicit(&heap->specialPendingHead,
                                      memory_order_relaxed) != NULL)) {
        HelixSpecialChunk *stolen = atomic_exchange_explicit(
            &heap->specialPendingHead, NULL, memory_order_seq_cst);
        if (stolen != NULL) {
            ok = helixConsumeSpecialChunksLocked(heap, stolen, &toFree, NULL);
        }
    }
    if (ok) {
        ok = helixEnsureSpecialBatchCapLocked(heap, count);
        size_t halfCap = heap->specialObjectHashCap >> 1;
        size_t maxAfter = ok ? (heap->specialObjectCount + count) : 0U;
        bool canFastHash =
            ok && heap->specialObjectHash != NULL &&
            heap->specialObjectHashCap > 0U &&
            heap->specialObjectHashSynced == heap->specialObjectCount &&
            maxAfter <= heap->specialObjectCap && maxAfter <= halfCap &&
            heap->specialObjectHashTombstones <= halfCap - maxAfter;
        if (ok) {
            ok = helixInsertSpecialArrayFastLocked(heap, objs, count,
                                                   dropResumed, canFastHash);
        }
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
    helixReleaseSpecialChunks(toFree, NULL);
    return ok;
}

HELIX_CALLS_CHECKED void
HelixHeap_PushSpecialBatchSlow(HelixHeap *heap, HelixSpecialBatchBuf *batch,
                               Object *obj) {
    HelixSpecialChunk *c = batch->chunk;
    if (c != NULL && c->count >= HELIX_SPECIAL_CHUNK_CAP) {
        if (c->items[c->count - 1U] == obj) {
            return;
        }
        batch->chunk = NULL;
        helixSubmitSpecialChunkAsync(heap, c, &batch->chunk);
    }
    if (batch->chunk == NULL) {
        HelixSpecialChunk *fresh = (HelixSpecialChunk *)HelixFootprint_Malloc(
            HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixSpecialChunk));
        if (UNLIKELY(fresh == NULL)) {
            if (!HelixHeap_RegisterSpecialObject(heap, obj)) {
                GC_LOG_ERROR(
                    "Helix GC: fatal OOM registering worker special object");
                abort();
            }
            return;
        }
        fresh->count = 0U;
        fresh->flags = 0U;
        fresh->next = NULL;
        batch->chunk = fresh;
    }
    batch->chunk->items[batch->chunk->count++] = obj;
}

void HelixHeap_FlushSpecialBatch(HelixHeap *heap, HelixSpecialBatchBuf *batch) {
    if (batch == NULL || batch->chunk == NULL) {
        return;
    }
    HelixSpecialChunk *c = batch->chunk;
    batch->chunk = NULL;
    if (c->count == 0U) {
        HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, c,
                            sizeof(HelixSpecialChunk));
        return;
    }
    helixSubmitSpecialChunkAsync(heap, c, NULL);
}

HELIX_CALLS_CHECKED void HelixHeap_RegisterSpecialObjectFast(
    HelixHeap *heap, struct HelixMutatorThread *self, Object *obj) {
    if (obj == NULL || !HelixHeap_ContainsPtr(heap, obj))
        return;
    if (UNLIKELY(!HelixMutatorThread_CanUseThreadLocalGcBuffers(self))) {
        if (!HelixHeap_RegisterSpecialObjectUnique(heap, obj)) {
            GC_LOG_ERROR("Helix GC: fatal OOM registering special object");
            abort();
        }
        return;
    }
    if (self->specialBufCount > 0U &&
        self->specialBuf[self->specialBufCount - 1U] == obj) {
        return;
    }
    if (UNLIKELY(self->specialBufCount >= HELIX_MUTATOR_SPECIAL_BUF_CAP)) {
        // Lock-free L1 compaction: active ping-pong virtual threads resume
        // within microseconds and clear `fields[0] = NULL`; drop already-
        // resumed entries and deduplicate `obj` locally without touching
        // `specialObjectsLock`.
        uint32_t w = 0U;
        bool alreadyPresent = false;
        for (uint32_t i = 0U; i < self->specialBufCount; i++) {
            Object *e = self->specialBuf[i];
            if (e == NULL || !HelixHeap_ContainsPtr(heap, e))
                continue;
            e = HelixObject_ResolveForwarded(e);
            if (e == obj) {
                if (alreadyPresent)
                    continue;
                alreadyPresent = true;
                self->specialBuf[w++] = e;
                continue;
            }
            if (HelixObject_IsResumedTracerOwner(e) ||
                HelixObject_IsPermanentOffHeapImmutableRawPtr(
                    heap->heapBase, heap->heapMaxBytes, e))
                continue;
            self->specialBuf[w++] = e;
        }
        self->specialBufCount = w;
        if (self->specialBufCount >= (HELIX_MUTATOR_SPECIAL_BUF_CAP / 2U)) {
            uint32_t cnt = self->specialBufCount;
            HelixSpecialChunk *chunk = self->specialSpareChunk;
            if (chunk != NULL) {
                self->specialSpareChunk = NULL;
            } else {
                chunk = (HelixSpecialChunk *)HelixFootprint_Malloc(
                    HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixSpecialChunk));
            }
            if (LIKELY(chunk != NULL)) {
                _Static_assert(HELIX_MUTATOR_SPECIAL_BUF_CAP <=
                                   HELIX_SPECIAL_CHUNK_CAP,
                               "mutator specialBuf must fit inside one "
                               "HelixSpecialChunk");
                memcpy(chunk->items, self->specialBuf, cnt * sizeof(Object *));
                chunk->count = (uint16_t)cnt;
                chunk->flags = 0U;
                chunk->next = NULL;
                self->specialBufCount = 0U;
                helixSubmitSpecialChunkAsync(heap, chunk,
                                             &self->specialSpareChunk);
            } else {
                if (!HelixHeap_RegisterSpecialObjectBatch(
                        heap, self->specialBuf, cnt, false)) {
                    GC_LOG_ERROR(
                        "Helix GC: fatal OOM flushing mutator specialBuf");
                    abort();
                }
                self->specialBufCount = 0U;
            }
        }
        if (alreadyPresent) {
            return;
        }
    }
    self->specialBuf[self->specialBufCount++] = obj;
}

static bool helixFlushSpecialArrayLocked(HelixHeap *heap, Object **objs,
                                         size_t count, bool dropResumed,
                                         bool deferHashRebuild)
    HELIX_REQUIRES(&heap->specialObjectsLock) {
    if (objs == NULL || count == 0U) {
        return true;
    }
    bool deferRaw =
        deferHashRebuild && !helixSpecialHashFitsLocked(heap, count);
    if (deferRaw) {
        if (!helixEnsureSpecialArrayCapLocked(heap, count)) {
            return false;
        }
        helixAppendSpecialArrayRawLocked(heap, objs, count, dropResumed);
        return true;
    }
    if (!helixEnsureSpecialBatchCapLocked(heap, count)) {
        return false;
    }
    bool canFastHash =
        helixSpecialHashFitsLocked(heap, count) &&
        (heap->specialObjectCount + count <= heap->specialObjectCap);
    return helixInsertSpecialArrayFastLocked(heap, objs, count, dropResumed,
                                             canFastHash);
}

size_t HelixHeap_FlushAllMutatorSpecialBufsSTWEx(HelixHeap *heap,
                                                 bool deferHashRebuild) {
    // Runs strictly inside STW while all mutators are parked at safepoints.
    // Acquire `specialObjectsLock` once across pending MPSC chunks, post-fork
    // threads, and live mutator buffers; when `deferHashRebuild` is true and
    // `specialObjectHash` would require a resize/rehash, append raw entries in
    // O(N) L1 time and defer `calloc` + rehash to concurrent
    // `HelixHeap_RebuildSpecialHashIfNeeded` outside STW.
    size_t flushed = 0U;
    HelixSpecialChunk *toFree = NULL;
    bool hasPending = (atomic_load_explicit(&heap->specialPendingHead,
                                            memory_order_acquire) != NULL ||
                       atomic_load_explicit(&heap->specialDrainStatus,
                                            memory_order_acquire) !=
                           HELIX_SPECIAL_DRAIN_IDLE);
    bool hasForkPending = (heap->forkPendingSpecialThreads != NULL);
    bool hasAnyMutator = false;
    HelixMutatorThreads_ForEach(t) {
        if (t->specialBufCount > 0U) {
            hasAnyMutator = true;
            break;
        }
    }
    if (!hasPending && !hasForkPending && !hasAnyMutator) {
        return 0U;
    }

    bool ok = true;
    helix_mutex_lock(&heap->specialObjectsLock);
    if (hasPending) {
        if (!helixDrainPendingSpecialChunksLockedEx(heap, &toFree, &flushed,
                                                    deferHashRebuild)) {
            ok = false;
        }
    }
    if (ok && UNLIKELY(heap->forkPendingSpecialThreads != NULL)) {
        MutatorThread *t = heap->forkPendingSpecialThreads;
        heap->forkPendingSpecialThreads = NULL;
        while (t != NULL) {
            MutatorThread *next = t->next;
            uint32_t cnt = t->specialBufCount;
            if (cnt > HELIX_MUTATOR_SPECIAL_BUF_CAP) {
                cnt = HELIX_MUTATOR_SPECIAL_BUF_CAP;
            }
            if (cnt > 0U) {
                if (!helixFlushSpecialArrayLocked(heap, t->specialBuf, cnt,
                                                  false, deferHashRebuild)) {
                    ok = false;
                    break;
                }
                flushed += cnt;
                t->specialBufCount = 0U;
            }
            t = next;
        }
    }
    if (ok && hasAnyMutator) {
        HelixMutatorThreads_ForEach(t) {
            if (t->specialBufCount > 0U) {
                uint32_t cnt = t->specialBufCount;
                if (!helixFlushSpecialArrayLocked(heap, t->specialBuf, cnt,
                                                  true, deferHashRebuild)) {
                    ok = false;
                    break;
                }
                flushed += cnt;
                t->specialBufCount = 0U;
            }
        }
    }
    helix_mutex_unlock(&heap->specialObjectsLock);
    helixReleaseSpecialChunks(toFree, NULL);
    if (UNLIKELY(!ok)) {
        GC_LOG_ERROR("Helix GC: fatal OOM flushing specialBufs during STW");
        abort();
    }
    return flushed;
}

size_t HelixHeap_FlushAllMutatorSpecialBufsSTW(HelixHeap *heap) {
    return HelixHeap_FlushAllMutatorSpecialBufsSTWEx(heap, false);
}

void HelixHeap_ShrinkSpecialObjectsLocked(HelixHeap *heap) {
    if (heap->specialObjectCap > 256U &&
        heap->specialObjectCount * 4U <= heap->specialObjectCap) {
        size_t targetCap = 256U;
        while (targetCap < heap->specialObjectCount * 2U) {
            targetCap *= 2U;
        }
        if (targetCap < heap->specialObjectCap) {
            HelixSpecialEntry *shrunk =
                (HelixSpecialEntry *)HelixFootprint_Realloc(
                    HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->specialObjects,
                    heap->specialObjectCap * sizeof(HelixSpecialEntry),
                    targetCap * sizeof(HelixSpecialEntry));
            if (shrunk != NULL) {
                heap->specialObjects = shrunk;
                heap->specialObjectCap = targetCap;
            }
        }
    }
}

// =============================================================================
// Custom Roots, WeakSlots, ObjectTracer, and MemoryPools (JMX)
// =============================================================================
bool HelixHeap_AddCustomRootsWithFlags(HelixHeap *heap, void *low, void *high,
                                       uint32_t flags) {
    HelixRootNode *node = (HelixRootNode *)HelixFootprint_Malloc(
        HELIX_FOOTPRINT_RUNTIME_BUFFERS, sizeof(HelixRootNode));
    if (node == NULL)
        return false;
    node->low = low;
    node->high = high;
    node->flags = flags;
    mutex_lock(&heap->customRoots.lock);
    node->next = heap->customRoots.head;
    heap->customRoots.head = node;
    mutex_unlock(&heap->customRoots.lock);
    return true;
}

bool HelixHeap_AddCustomRoots(HelixHeap *heap, void *low, void *high) {
    return HelixHeap_AddCustomRootsWithFlags(heap, low, high, 0U);
}

void HelixHeap_RemoveCustomRoots(HelixHeap *heap, void *low, void *high) {
    mutex_lock(&heap->customRoots.lock);
    HelixRootNode **link = &heap->customRoots.head;
    while (*link != NULL) {
        HelixRootNode *cur = *link;
        if ((uintptr_t)cur->low >= (uintptr_t)low &&
            (uintptr_t)cur->high <= (uintptr_t)high) {
            *link = cur->next;
            HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, cur,
                                sizeof(HelixRootNode));
        } else {
            link = &cur->next;
        }
    }
    mutex_unlock(&heap->customRoots.lock);
}

static inline void lockWeakSlots(HelixHeap *heap) {
    uint32_t spins = 0U;
    while (atomic_flag_test_and_set_explicit(&heap->weakSlotsLock,
                                             memory_order_acquire)) {
        if (++spins < 256U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

static inline void unlockWeakSlots(HelixHeap *heap) {
    atomic_flag_clear_explicit(&heap->weakSlotsLock, memory_order_release);
}

bool HelixHeap_RegisterWeakSlots(HelixHeap *heap, void **slots, size_t count) {
    lockWeakSlots(heap);
    if (heap->weakSlotRegionCount == heap->weakSlotRegionCap) {
        size_t newCap =
            heap->weakSlotRegionCap == 0 ? 4 : heap->weakSlotRegionCap * 2;
        HelixWeakSlotRegion *items =
            (HelixWeakSlotRegion *)HelixFootprint_Realloc(
                HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->weakSlotRegions,
                heap->weakSlotRegionCap * sizeof(HelixWeakSlotRegion),
                newCap * sizeof(HelixWeakSlotRegion));
        if (items == NULL) {
            unlockWeakSlots(heap);
            return false;
        }
        heap->weakSlotRegions = items;
        heap->weakSlotRegionCap = newCap;
    }
    heap->weakSlotRegions[heap->weakSlotRegionCount++] =
        (HelixWeakSlotRegion){slots, count};
    unlockWeakSlots(heap);
    return true;
}

void HelixHeap_UnregisterWeakSlots(HelixHeap *heap, void **slots) {
    lockWeakSlots(heap);
    for (size_t i = 0; i < heap->weakSlotRegionCount; i++) {
        if (heap->weakSlotRegions[i].slots == slots) {
            heap->weakSlotRegions[i] =
                heap->weakSlotRegions[--heap->weakSlotRegionCount];
            break;
        }
    }
    if (heap->weakSlotRegionCap > 16U &&
        heap->weakSlotRegionCount * 4U <= heap->weakSlotRegionCap) {
        size_t newCap = heap->weakSlotRegionCap / 2U;
        if (newCap < 16U)
            newCap = 16U;
        HelixWeakSlotRegion *shrunk =
            (HelixWeakSlotRegion *)HelixFootprint_Realloc(
                HELIX_FOOTPRINT_RUNTIME_BUFFERS, heap->weakSlotRegions,
                heap->weakSlotRegionCap * sizeof(HelixWeakSlotRegion),
                newCap * sizeof(HelixWeakSlotRegion));
        if (shrunk != NULL) {
            heap->weakSlotRegions = shrunk;
            heap->weakSlotRegionCap = newCap;
        }
    }
    unlockWeakSlots(heap);
}

void **scalanative_GC_trace_owned(void *owner, GC_ObjectTracerFn *ownerTracer,
                                  GC_ObjectTracerFn *anchorTracer) {
    (void)anchorTracer;
    if (owner != NULL && HelixHeap_ContainsPtr(&helixHeap, owner)) {
        owner = (void *)HelixObject_ResolveForwarded((Object *)owner);
        HelixBitmap_SetAtomic(
            &helixHeap.allocBitmap,
            HelixHeap_GranuleIndex(&helixHeap, (uintptr_t)owner));
    }
    if (!Rtti_HasFlag(HelixObject_SafeRtti((Object *)owner),
                      RTTI_FLAG_HAS_OBJECT_TRACER)) {
        fprintf(stderr, "Helix GC: class of owner is not flagged for tracer\n");
        abort();
    }
    if (UNLIKELY(atomic_load_explicit(&helixHeap.objectTracer,
                                      memory_order_acquire) != ownerTracer)) {
        GC_ObjectTracerFn *cur = NULL;
        if (!atomic_compare_exchange_strong(&helixHeap.objectTracer, &cur,
                                            ownerTracer) &&
            cur != ownerTracer) {
            fprintf(stderr, "Helix GC: only one object tracer is supported\n");
            abort();
        }
    }
    atomic_store_explicit(&helixHeap.hasCacheableTracerSpecials, true,
                          memory_order_relaxed);
    HelixHeap_RegisterSpecialObjectFast(&helixHeap, currentMutatorThread,
                                        (Object *)owner);
    return NULL;
}

void scalanative_helix_set_handle_prefetcher(HelixPrefetchHandlesFn *prefetch) {
    atomic_store_explicit(&helixHeap.handlePrefetcher, prefetch,
                          memory_order_release);
}

void scalanative_helix_set_slot_prefetcher(HelixPrefetchHandlesFn *prefetch) {
    atomic_store_explicit(&helixHeap.slotPrefetcher, prefetch,
                          memory_order_release);
}

int MemoryPools_count(void) { return 2; }

const char *MemoryPools_name(int pool) {
    switch (pool) {
    case 0:
        return "Helix Young Generation";
    case 1:
        return "Helix Old Generation";
    default:
        return NULL;
    }
}

void MemoryPools_measure(PoolUsage *usage, bool lock) {
    (void)lock;
    uint64_t youngRegions =
        atomic_load_explicit(&helixHeap.youngRegionCount, memory_order_relaxed);
    uint64_t oldRegions =
        atomic_load_explicit(&helixHeap.oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&helixHeap.humongousRegionCount,
                             memory_order_relaxed);
    uint64_t freeRegions =
        atomic_load_explicit(&helixHeap.freeRegionCount, memory_order_relaxed) +
        (atomic_load_explicit(&helixHeap.emergencyRegionId,
                              memory_order_relaxed) != UINT32_MAX
             ? 1U
             : 0U);

    usage[0].used = youngRegions * helixHeap.regionSize;
    usage[0].committed =
        (youngRegions + freeRegions / 2) * helixHeap.regionSize;
    usage[1].used = oldRegions * helixHeap.regionSize;
    usage[1].committed =
        (oldRegions + (freeRegions - freeRegions / 2)) * helixHeap.regionSize;
}

void MemoryPools_startCollection(void) {}
void MemoryPools_endCollection(void) {}

void MemoryPools_collectionUsage(PoolUsage *usage) {
    MemoryPools_measure(usage, false);
}

#endif // defined(SCALANATIVE_GC_HELIX)
