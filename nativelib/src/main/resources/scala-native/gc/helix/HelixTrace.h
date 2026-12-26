#ifndef HELIX_TRACE_H
#define HELIX_TRACE_H

#include <stdbool.h>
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

typedef enum HelixTraceConcPhase {
    HELIX_TRACE_CONC_OLD_MARK = 1,
    HELIX_TRACE_CONC_OLD_EVAC = 2,
    HELIX_TRACE_CONC_WEAK_REF = 3,
    HELIX_TRACE_CONC_ASSIST = 4,
} HelixTraceConcPhase;

// Zero-I/O OS-level STW & concurrent GC phase probes:
//   - macOS 64-bit: `os_signpost` (opt-in via `GC_HELIX_SIGNPOST=1`)
//   - Linux 64-bit (MMU): Perfetto/Systrace-compatible `ftrace` `trace_marker`
//     (opt-in via `GC_HELIX_FTRACE=1` or `GC_HELIX_FTRACE_PATH=<file>`)
//   - NO_MMU / Playdate / 32-bit / Windows: zero-overhead inline no-ops.
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) &&                                   \
    (defined(__APPLE__) || defined(__linux__))
HELIX_INTERNAL void HelixTrace_Init(void);
HELIX_INTERNAL void HelixTrace_Shutdown(void);
HELIX_INTERNAL void HelixTrace_AfterForkChild(void);
HELIX_INTERNAL bool HelixTrace_IsEnabled(void);
HELIX_INTERNAL uint64_t HelixTrace_NextId(void);
HELIX_INTERNAL void HelixTrace_StwBegin(int phase, uint64_t sid);
HELIX_INTERNAL void HelixTrace_StwStopped(int phase, uint64_t sid);
HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid);
HELIX_INTERNAL void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                         uint64_t sid);
HELIX_INTERNAL void HelixTrace_ConcEnd(HelixTraceConcPhase phase, uint64_t sid);
#else
static inline void HelixTrace_Init(void) {}
static inline void HelixTrace_Shutdown(void) {}
static inline void HelixTrace_AfterForkChild(void) {}
static inline bool HelixTrace_IsEnabled(void) { return false; }
static inline uint64_t HelixTrace_NextId(void) { return 0ULL; }
static inline void HelixTrace_StwBegin(int phase, uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_StwStopped(int phase, uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_StwEnd(uint64_t sid) { (void)sid; }
static inline void HelixTrace_ConcBegin(HelixTraceConcPhase phase,
                                        uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_ConcEnd(HelixTraceConcPhase phase, uint64_t sid) {
    (void)phase;
    (void)sid;
}
#endif

#endif // HELIX_TRACE_H
