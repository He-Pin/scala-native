#ifndef HELIX_ALLOC_PROFILE_H
#define HELIX_ALLOC_PROFILE_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "shared/GCTypes.h"
#include "objectHeader.h"

#ifndef HELIX_INTERNAL
#if defined(__GNUC__) || defined(__clang__)
#define HELIX_INTERNAL __attribute__((visibility("hidden")))
#else
#define HELIX_INTERNAL
#endif
#endif

struct HelixHeap;
struct HelixMutatorThread;

// Zero-fast-path-overhead TLAB-boundary geometric allocation profiler:
//   - When disabled (`g_helixAllocSampleMeanBytes == 0`, default), adds zero
//     instructions to fast-path TLAB bumps and allocates zero memory.
//   - When enabled (`GC_HELIX_ALLOC_SAMPLE_BYTES=<bytes>`,
//     `GC_HELIX_ALLOC_PROFILE_PATH=<file>`, or
//     `scalanative_GC_set_alloc_sample_rate(meanBytes)`), clamps each mutator's
//     `tlab.limit` to the next Poisson/geometric sample boundary while storing
//     the true carved slice end in cold-tail `self->tlabSampleEnd`.
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)

extern _Atomic(size_t) g_helixAllocSampleMeanBytes;

static inline bool HelixAllocProfile_IsEnabled(void) {
    return __builtin_expect(atomic_load_explicit(&g_helixAllocSampleMeanBytes,
                                                 memory_order_relaxed) != 0U,
                            0);
}

HELIX_INTERNAL void HelixAllocProfile_InitFromEnv(void);
HELIX_INTERNAL void HelixAllocProfile_Shutdown(void);
HELIX_INTERNAL void HelixAllocProfile_FlushAutoOnExit(void);
HELIX_INTERNAL bool HelixAllocProfile_HasPendingAutoDump(void);
HELIX_INTERNAL void HelixAllocProfile_AfterForkChild(void);
HELIX_INTERNAL bool HelixAllocProfile_SetSampleRate(size_t meanBytes);
HELIX_INTERNAL size_t HelixAllocProfile_GetSampleRate(void);
HELIX_INTERNAL bool HelixAllocProfile_Dump(const char *path);

HELIX_INTERNAL uint32_t HelixAllocProfile_CaptureStack(
    struct HelixMutatorThread *self, uintptr_t *outFrames, uint32_t maxFrames);

HELIX_INTERNAL void
HelixAllocProfile_AccountTlabProgress(struct HelixMutatorThread *self,
                                      uintptr_t cur);

HELIX_INTERNAL void
HelixAllocProfile_ClampFreshTlab(struct HelixMutatorThread *self);

HELIX_INTERNAL void *
HelixAllocProfile_TryAdvanceClampedTlab(struct HelixHeap *heap,
                                        struct HelixMutatorThread *self,
                                        size_t alignedSize);

HELIX_INTERNAL void
HelixAllocProfile_OnSlowAlloc(struct HelixMutatorThread *self, Object *obj,
                              Rtti *rtti, size_t alignedSize, bool usedTlab);

#else

static inline bool HelixAllocProfile_IsEnabled(void) { return false; }
static inline void HelixAllocProfile_InitFromEnv(void) {}
static inline void HelixAllocProfile_Shutdown(void) {}
static inline void HelixAllocProfile_FlushAutoOnExit(void) {}
static inline bool HelixAllocProfile_HasPendingAutoDump(void) { return false; }
static inline void HelixAllocProfile_AfterForkChild(void) {}
static inline bool HelixAllocProfile_SetSampleRate(size_t meanBytes) {
    (void)meanBytes;
    return false;
}
static inline size_t HelixAllocProfile_GetSampleRate(void) { return 0U; }
static inline bool HelixAllocProfile_Dump(const char *path) {
    (void)path;
    return false;
}
static inline uint32_t
HelixAllocProfile_CaptureStack(struct HelixMutatorThread *self,
                               uintptr_t *outFrames, uint32_t maxFrames) {
    (void)self;
    (void)outFrames;
    (void)maxFrames;
    return 0U;
}
static inline void
HelixAllocProfile_AccountTlabProgress(struct HelixMutatorThread *self,
                                      uintptr_t cur) {
    (void)self;
    (void)cur;
}
static inline void
HelixAllocProfile_ClampFreshTlab(struct HelixMutatorThread *self) {
    (void)self;
}
static inline void *
HelixAllocProfile_TryAdvanceClampedTlab(struct HelixHeap *heap,
                                        struct HelixMutatorThread *self,
                                        size_t alignedSize) {
    (void)heap;
    (void)self;
    (void)alignedSize;
    return NULL;
}
static inline void
HelixAllocProfile_OnSlowAlloc(struct HelixMutatorThread *self, Object *obj,
                              Rtti *rtti, size_t alignedSize, bool usedTlab) {
    (void)self;
    (void)obj;
    (void)rtti;
    (void)alignedSize;
    (void)usedTlab;
}

#endif

#endif // HELIX_ALLOC_PROFILE_H
