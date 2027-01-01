#ifndef HELIX_TRACE_H
#define HELIX_TRACE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Keep HelixTrace.h independent of HelixConstants.h/ThreadUtil.h so
// HelixTrace.c can include both HelixTrace.h and <os/signpost.h> without
// colliding with <mach/mach.h>'s thread_t/semaphore_t typedefs.
#ifndef HELIX_INTERNAL
#if defined(__GNUC__) || defined(__clang__)
#define HELIX_INTERNAL __attribute__((visibility("hidden")))
#else
#define HELIX_INTERNAL
#endif
#endif

#ifndef HELIX_COLD
#if defined(__GNUC__) || defined(__clang__)
#define HELIX_COLD __attribute__((cold))
#else
#define HELIX_COLD
#endif
#endif

typedef enum HelixTraceConcPhase {
    HELIX_TRACE_CONC_OLD_MARK = 1,
    HELIX_TRACE_CONC_OLD_EVAC = 2,
    HELIX_TRACE_CONC_WEAK_REF = 3,
    HELIX_TRACE_CONC_ASSIST = 4,
} HelixTraceConcPhase;

// Zero-I/O OS-level & in-memory Perfetto STW / concurrent GC phase probes:
//   - Apple (macOS/iOS/tvOS/watchOS, 64-bit & 32-bit ILP32): `os_signpost`
//     (three-state `GC_HELIX_SIGNPOST` / `SCALANATIVE_GC_CONFIG_SIGNPOST` /
//     auto-on on `TARGET_OS_IPHONE`, default off on macOS desktop/CLI)
//   - Linux (64-bit & 32-bit MMU): Perfetto/Systrace-compatible `ftrace`
//     `trace_marker` with `B|`/`E|`/`I|`/`C|` records (opt-in via
//     `GC_HELIX_FTRACE=1` or `GC_HELIX_FTRACE_PATH=<file>`)
//   - Linux & macOS 64-bit (MMU): lock-free Perfetto / Chrome Trace Event JSON
//     ring (opt-in via `GC_HELIX_PERFETTO=1`, `GC_HELIX_PERFETTO_PATH=<file>`,
//     or `scalanative_GC_set_perfetto_trace_enabled(true)`)
//   - NO_MMU / Playdate / Windows: zero-overhead inline no-ops.
#if defined(SCALANATIVE_GC_HELIX) && !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&  \
    (defined(__APPLE__) || defined(__linux__))
HELIX_INTERNAL void HelixTrace_Init(void);
HELIX_INTERNAL void HelixTrace_Shutdown(void);
HELIX_INTERNAL void HelixTrace_FlushAutoOnExit(void);
HELIX_INTERNAL bool HelixTrace_HasPendingAutoDump(void);
HELIX_INTERNAL void HelixTrace_AfterForkChild(void);
HELIX_INTERNAL bool HelixTrace_IsEnabled(void);
HELIX_INTERNAL bool HelixTrace_IsRecording(void);
HELIX_INTERNAL uint64_t HelixTrace_NextId(void);
HELIX_INTERNAL uint64_t HelixTrace_StragglerThresholdNs(void);
HELIX_INTERNAL void HelixTrace_StwBegin(const char *phaseName, uint64_t sid);
HELIX_INTERNAL void HelixTrace_StwStopped(const char *phaseName, uint64_t sid);
HELIX_INTERNAL void
HelixTrace_TtspStraggler(uint64_t sid, const char *phaseName, uint64_t ttspNs,
                         uint64_t maxTargetWaitNs, uintptr_t threadHandle,
                         uint32_t firstActive, uint32_t mutatorCount);
HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid, const char *phaseName,
                                      uint64_t ttspNs, uint64_t workNs,
                                      uint32_t freeRegions,
                                      uint32_t committedRegions,
                                      uint32_t pinnedRegions);
HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid);
HELIX_INTERNAL void HelixTrace_ConcEnd(HelixTraceConcPhase phase, uint64_t sid);
HELIX_INTERNAL void HelixTrace_RecordHeapCounters(uint64_t usedBytes,
                                                  uint64_t freeBytes,
                                                  uint64_t committedBytes,
                                                  uint64_t pinnedRegions);
HELIX_INTERNAL void HelixTrace_RecordNativeMemoryCounters(
    uint64_t metaTotalBytes, uint64_t runtimeBufBytes, uint64_t diagBufBytes,
    uint64_t freeMuzzyBytes, uint64_t freeCleanBytes);
HELIX_INTERNAL void HelixTrace_RecordAllocSample(const char *className,
                                                 size_t objBytes,
                                                 uint64_t weightBytes);
HELIX_INTERNAL void HelixTrace_RecordAllocStall(const char *cause,
                                                uint64_t startNs,
                                                uint64_t wallNs, uint64_t cpuNs,
                                                uint64_t assistNs,
                                                uint32_t minRegionsNeeded);
HELIX_INTERNAL bool HelixTrace_SetPerfettoEnabled(bool enabled);
HELIX_INTERNAL bool HelixTrace_IsPerfettoEnabled(void);
HELIX_INTERNAL bool HelixTrace_DumpPerfetto(const char *path);
#else
static inline void HelixTrace_Init(void) {}
static inline void HelixTrace_Shutdown(void) {}
static inline void HelixTrace_FlushAutoOnExit(void) {}
static inline bool HelixTrace_HasPendingAutoDump(void) { return false; }
static inline void HelixTrace_AfterForkChild(void) {}
static inline bool HelixTrace_IsEnabled(void) { return false; }
static inline bool HelixTrace_IsRecording(void) { return false; }
static inline uint64_t HelixTrace_NextId(void) { return 0ULL; }
static inline uint64_t HelixTrace_StragglerThresholdNs(void) { return 0ULL; }
static inline void HelixTrace_StwBegin(const char *phaseName, uint64_t sid) {
    (void)phaseName;
    (void)sid;
}
static inline void HelixTrace_StwStopped(const char *phaseName, uint64_t sid) {
    (void)phaseName;
    (void)sid;
}
static inline void
HelixTrace_TtspStraggler(uint64_t sid, const char *phaseName, uint64_t ttspNs,
                         uint64_t maxTargetWaitNs, uintptr_t threadHandle,
                         uint32_t firstActive, uint32_t mutatorCount) {
    (void)sid;
    (void)phaseName;
    (void)ttspNs;
    (void)maxTargetWaitNs;
    (void)threadHandle;
    (void)firstActive;
    (void)mutatorCount;
}
static inline void HelixTrace_StwEnd(uint64_t sid, const char *phaseName,
                                     uint64_t ttspNs, uint64_t workNs,
                                     uint32_t freeRegions,
                                     uint32_t committedRegions,
                                     uint32_t pinnedRegions) {
    (void)sid;
    (void)phaseName;
    (void)ttspNs;
    (void)workNs;
    (void)freeRegions;
    (void)committedRegions;
    (void)pinnedRegions;
}
static inline void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                        uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_ConcEnd(HelixTraceConcPhase phase, uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_RecordHeapCounters(uint64_t usedBytes,
                                                 uint64_t freeBytes,
                                                 uint64_t committedBytes,
                                                 uint64_t pinnedRegions) {
    (void)usedBytes;
    (void)freeBytes;
    (void)committedBytes;
    (void)pinnedRegions;
}
static inline void HelixTrace_RecordNativeMemoryCounters(
    uint64_t metaTotalBytes, uint64_t runtimeBufBytes, uint64_t diagBufBytes,
    uint64_t freeMuzzyBytes, uint64_t freeCleanBytes) {
    (void)metaTotalBytes;
    (void)runtimeBufBytes;
    (void)diagBufBytes;
    (void)freeMuzzyBytes;
    (void)freeCleanBytes;
}
static inline void HelixTrace_RecordAllocSample(const char *className,
                                                size_t objBytes,
                                                uint64_t weightBytes) {
    (void)className;
    (void)objBytes;
    (void)weightBytes;
}
static inline void HelixTrace_RecordAllocStall(const char *cause,
                                               uint64_t startNs,
                                               uint64_t wallNs, uint64_t cpuNs,
                                               uint64_t assistNs,
                                               uint32_t minRegionsNeeded) {
    (void)cause;
    (void)startNs;
    (void)wallNs;
    (void)cpuNs;
    (void)assistNs;
    (void)minRegionsNeeded;
}
static inline bool HelixTrace_SetPerfettoEnabled(bool enabled) {
    (void)enabled;
    return false;
}
static inline bool HelixTrace_IsPerfettoEnabled(void) { return false; }
static inline bool HelixTrace_DumpPerfetto(const char *path) {
    (void)path;
    return false;
}
#endif

#endif // HELIX_TRACE_H
