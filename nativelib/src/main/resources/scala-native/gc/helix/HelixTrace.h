#ifndef HELIX_TRACE_H
#define HELIX_TRACE_H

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

// Zero-I/O OS-level pause probes (Kotlin/Native-inspired os_signpost on macOS,
// compiled in isolated HelixTrace.c to keep <mach/mach.h> out of ThreadUtil.h
// TUs; zero-overhead no-ops on Linux/Windows/32-bit).
#if defined(__APPLE__) && defined(SCALANATIVE_GC_HELIX) &&                     \
    (UINTPTR_MAX == UINT64_MAX)
HELIX_INTERNAL void HelixTrace_Init(void);
HELIX_INTERNAL void HelixTrace_AfterForkChild(void);
HELIX_INTERNAL void HelixTrace_StwBegin(int phase, uint64_t sid);
HELIX_INTERNAL void HelixTrace_StwStopped(int phase, uint64_t sid);
HELIX_INTERNAL void HelixTrace_StwEnd(uint64_t sid);
#else
static inline void HelixTrace_Init(void) {}
static inline void HelixTrace_AfterForkChild(void) {}
static inline void HelixTrace_StwBegin(int phase, uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_StwStopped(int phase, uint64_t sid) {
    (void)phase;
    (void)sid;
}
static inline void HelixTrace_StwEnd(uint64_t sid) { (void)sid; }
#endif

#endif // HELIX_TRACE_H
