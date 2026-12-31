#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)

#include "HelixAllocProfile.h"
#include "HelixFootprint.h"
#include "HelixHeap.h"
#include "HelixMutator.h"
#include "HelixObject.h"
#include "HelixRoots.h"
#include "HelixSwar.h"
#include "HelixTrace.h"
#include "shared/Parsing.h"
#include "shared/Time.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _MSC_VER
#include <intrin.h>
#endif
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <time.h>
#include <unistd.h>
#endif
#if defined(__linux__) || defined(__APPLE__)
#include <dlfcn.h>
#endif
#if defined(__linux__)
#include <link.h>
#endif

#define HELIX_ALLOC_PROFILE_CAP 4096U
#define HELIX_ALLOC_PROFILE_MAX_PROBE 32U
#define HELIX_ALLOC_PROFILE_MAX_FRAMES 12U
#define HELIX_ALLOC_PROFILE_MIN_MEAN_BYTES 512U
#define HELIX_ALLOC_PROFILE_DEFAULT_MEAN_BYTES (512U * 1024U)

typedef struct HelixAllocProfileEntry {
    _Atomic(uint64_t) keyHash; // 0 = empty, 1 = initializing, >= 2 = published
    Rtti *rtti;
    uint32_t frameCount;
    uintptr_t frames[HELIX_ALLOC_PROFILE_MAX_FRAMES];
    _Atomic(uint64_t) sampleCount;
    _Atomic(uint64_t) sampledObjBytes;
    _Atomic(uint64_t) estimatedBytes;
} HelixAllocProfileEntry;

typedef struct HelixAllocProfileRow {
    Rtti *rtti;
    uint32_t frameCount;
    uintptr_t frames[HELIX_ALLOC_PROFILE_MAX_FRAMES];
    uint64_t sampleCount;
    uint64_t sampledObjBytes;
    uint64_t estimatedBytes;
} HelixAllocProfileRow;

_Atomic(size_t) g_helixAllocSampleMeanBytes = 0U;

static _Atomic(uint32_t) g_allocProfileLock = 0U;
static _Atomic(uintptr_t) g_allocProfileTable = 0U;
static _Atomic(uint64_t) g_allocProfileTotalSamples = 0ULL;
static _Atomic(uint64_t) g_allocProfileTotalEstBytes = 0ULL;
static _Atomic(uint64_t) g_allocProfileDroppedSamples = 0ULL;
static _Atomic(uint64_t) g_allocProfileFallbackRng = 0xD1B54A32D192ED03ULL;
static _Atomic(bool) g_allocProfileHasAutoPath = false;
static char g_allocProfileAutoPath[1024];

static void helixAllocProfileLock(void) {
    uint32_t spins = 0U;
    while (atomic_exchange_explicit(&g_allocProfileLock, 1U,
                                    memory_order_acquire) != 0U) {
        if (spins < 64U) {
            spins++;
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

static void helixAllocProfileShortSleep(void) {
#ifdef _WIN32
    Sleep(1);
#else
    struct timespec ts;
    ts.tv_sec = 0;
    ts.tv_nsec = 100000L; // 100 us
    (void)nanosleep(&ts, NULL);
#endif
}

static bool helixAllocProfileTryLockTimeout(uint64_t timeoutMs) {
    uint32_t spins = 0U;
    uint32_t clockFallbackIters = 0U;
#ifdef _WIN32
    uint64_t fallbackCap = timeoutMs > 0ULL ? timeoutMs : 1ULL;
#else
    uint64_t fallbackCap = timeoutMs > 0ULL ? (timeoutMs * 10ULL) : 1ULL;
#endif
    uint64_t startMs = (uint64_t)Time_current_millis();
    while (atomic_load_explicit(&g_allocProfileLock, memory_order_relaxed) !=
               0U ||
           atomic_exchange_explicit(&g_allocProfileLock, 1U,
                                    memory_order_acquire) != 0U) {
        if (spins < 64U) {
            spins++;
            Helix_CpuPause();
        } else {
            uint64_t nowMs = (uint64_t)Time_current_millis();
            if (startMs != 0ULL && nowMs >= startMs) {
                if ((nowMs - startMs) >= timeoutMs) {
                    return false;
                }
            } else if ((uint64_t)(++clockFallbackIters) >= fallbackCap) {
                return false;
            }
            helixAllocProfileShortSleep();
        }
    }
    return true;
}

static void helixAllocProfileUnlock(void) {
    atomic_store_explicit(&g_allocProfileLock, 0U, memory_order_release);
}

static inline uint64_t helixAllocNextRand64(uint64_t *state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30U)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27U)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31U);
}

// Pure IEEE-754 exponential variate `-ln(U) * meanBytes` with zero libm link
// dependency (< 2 ppm relative error across U in [2^-53, 1]).
static uint64_t helixAllocNextGeometricBytes(uint64_t *rngState,
                                             size_t meanBytes) {
    if (meanBytes == 0U) {
        return UINT64_MAX;
    }
    uint64_t r = helixAllocNextRand64(rngState);
    double u = (double)((r >> 11U) + 1ULL) * (1.0 / 9007199254740992.0);
    uint64_t bits = 0ULL;
    memcpy(&bits, &u, sizeof(bits));
    int exp2 = (int)((bits >> 52U) & 0x7FFULL) - 1023;
    uint64_t mBits = (bits & 0x000FFFFFFFFFFFFFULL) | 0x3FF0000000000000ULL;
    double m = 1.0;
    memcpy(&m, &mBits, sizeof(m));
    double y = (m - 1.0) / (m + 1.0);
    double y2 = y * y;
    double y4 = y2 * y2;
    double lnM =
        2.0 * y *
        (1.0 + y2 * (1.0 / 3.0) + y4 * (1.0 / 5.0) + (y4 * y2) * (1.0 / 7.0));
    double negLnU = -((double)exp2 * 0.6931471805599453 + lnM);
    if (negLnU < 0.0) {
        negLnU = 0.0;
    }
    double raw = negLnU * (double)meanBytes;
    if (raw < 1.0) {
        return 1ULL;
    }
    const double maxStep = (double)(1ULL << 50U);
    if (raw >= maxStep) {
        return (1ULL << 50U);
    }
    return (uint64_t)(raw + 0.5);
}

static void helixAllocEnsureThreadRng(MutatorThread *self, size_t meanBytes) {
    if (self == NULL) {
        return;
    }
    if (self->allocSampleRng == 0ULL) {
        uint64_t seed = (uint64_t)(uintptr_t)self ^
                        (uint64_t)Time_current_nanos() ^ 0x9E3779B97F4A7C15ULL;
        self->allocSampleRng = seed != 0ULL ? seed : 0xCAFEBABE12345678ULL;
    }
    if (self->allocSampleRemBytes == 0ULL && meanBytes > 0U) {
        self->allocSampleRemBytes =
            helixAllocNextGeometricBytes(&self->allocSampleRng, meanBytes);
    }
}

static void helixFormatRttiName(const Rtti *rtti, char *buf, size_t cap) {
    if (cap == 0U) {
        return;
    }
    if (rtti == NULL) {
        snprintf(buf, cap, "<null-rtti>");
        return;
    }
    const StringObject *name = rtti->rt.name;
    if (name != NULL && name->value != NULL && name->count > 0 &&
        name->offset >= 0 && name->value->length >= 0 &&
        (size_t)name->offset + (size_t)name->count <=
            (size_t)name->value->length) {
        size_t outLen = (size_t)name->count;
        if (outLen >= cap) {
            outLen = cap - 1U;
        }
        if (name->coder == STRING_CODER_LATIN1) {
            const uint8_t *bytes = ((const ByteArray *)name->value)->values;
            for (size_t i = 0U; i < outLen; i++) {
                uint8_t ch = bytes[(size_t)name->offset + i];
                buf[i] =
                    (ch >= 0x20U && ch <= 0x7EU && ch != ';') ? (char)ch : '?';
            }
        } else {
            const uint16_t *chars = ((const CharArray *)name->value)->values;
            for (size_t i = 0U; i < outLen; i++) {
                uint16_t ch = chars[(size_t)name->offset + i];
                buf[i] =
                    (ch >= 0x20U && ch <= 0x7EU && ch != ';') ? (char)ch : '?';
            }
        }
        buf[outLen] = '\0';
        if (outLen > 0U) {
            return;
        }
    }
    snprintf(buf, cap, "rtti@0x%llx", (unsigned long long)(uintptr_t)rtti);
}

#if defined(__GNUC__) || defined(__clang__)
static inline NO_SANITIZE uintptr_t helixAllocStripPac(uintptr_t addr) {
#if defined(__aarch64__)
    register uintptr_t x30 __asm__("x30") = addr;
    __asm__ volatile("hint #7" : "+r"(x30)); // xpaclri
    return x30;
#else
    return addr;
#endif
}
#endif

NOINLINE NO_SANITIZE uint32_t HelixAllocProfile_CaptureStack(
    MutatorThread *self, uintptr_t *outFrames, uint32_t maxFrames) {
    if (outFrames == NULL || maxFrames == 0U) {
        return 0U;
    }
    if (maxFrames > HELIX_ALLOC_PROFILE_MAX_FRAMES) {
        maxFrames = HELIX_ALLOC_PROFILE_MAX_FRAMES;
    }
    uint32_t count = 0U;
#if (UINTPTR_MAX == UINT64_MAX)
    scalanative_helix_on_stack_switch(); // puts the return addresses back
#endif
#if defined(_MSC_VER)
    uintptr_t ret0 = (uintptr_t)_ReturnAddress();
    if (ret0 != 0U) {
        outFrames[count++] = ret0;
    }
#elif defined(__GNUC__) || defined(__clang__)
    uintptr_t ret0 = helixAllocStripPac((uintptr_t)__builtin_return_address(0));
    if (ret0 >= 4096U) {
        outFrames[count++] = ret0;
    }
#if defined(SCALANATIVE_FRAME_POINTERS) || defined(__aarch64__) ||             \
    defined(__APPLE__) || !defined(__OPTIMIZE__)
    uintptr_t highBound = (self != NULL && self->stackBottom != NULL)
                              ? (uintptr_t)self->stackBottom
                              : (uintptr_t)currentThreadInfo.stackBottom;
    uintptr_t fp = (uintptr_t)__builtin_frame_address(0);
    if (fp != 0U && highBound > fp && (highBound - fp) <= (8U << 20U)) {
        uintptr_t maxWalk = fp + (256U << 10U);
        if (highBound > maxWalk) {
            highBound = maxWalk;
        }
        uintptr_t minFp = fp;
        while (count < maxFrames) {
            if (fp < minFp || fp > highBound ||
                (highBound - fp) < (2U * sizeof(uintptr_t)) ||
                (fp & (sizeof(uintptr_t) - 1U)) != 0U) {
                break;
            }
            uintptr_t pair[2];
            HELIX_NOSAN_LOAD_WORDS(pair, (const void *)fp, 2U);
            uintptr_t nextFp = pair[0];
            uintptr_t retAddr = helixAllocStripPac(pair[1]);
            if (retAddr < 4096U || (retAddr >= fp && retAddr <= highBound)) {
                break;
            }
            if (count == 0U || outFrames[count - 1U] != retAddr) {
                outFrames[count++] = retAddr;
            }
            if (nextFp <= fp || (nextFp - fp) > 65536U) {
                break;
            }
            minFp = fp + 1U;
            fp = nextFp;
        }
    }
#else
    (void)self;
#endif
#else
    (void)self;
#endif
    return count;
}

static uint64_t helixAllocHashSampleKey(const Rtti *rtti,
                                        const uintptr_t *frames,
                                        uint32_t frameCount) {
    uint64_t h = 14695981039346656037ULL;
    h ^= (uint64_t)(uintptr_t)rtti;
    h *= 1099511628211ULL;
    for (uint32_t i = 0U; i < frameCount; i++) {
        h ^= (uint64_t)frames[i];
        h *= 1099511628211ULL;
    }
    return (h < 2ULL) ? (h + 2ULL) : h;
}

static void helixAllocRecordSample(MutatorThread *self, Rtti *rtti,
                                   size_t objBytes, uint64_t hits,
                                   uint64_t estWeightBytes) {
    atomic_fetch_add_explicit(&g_allocProfileTotalSamples, hits,
                              memory_order_relaxed);
    atomic_fetch_add_explicit(&g_allocProfileTotalEstBytes, estWeightBytes,
                              memory_order_relaxed);

    if (UNLIKELY(HelixTrace_IsPerfettoEnabled())) {
        char clsName[48];
        helixFormatRttiName(rtti, clsName, sizeof(clsName));
        HelixTrace_RecordAllocSample(clsName, objBytes, estWeightBytes);
    }

    HelixAllocProfileEntry *table =
        (HelixAllocProfileEntry *)atomic_load_explicit(&g_allocProfileTable,
                                                       memory_order_acquire);
    if (table == NULL) {
        atomic_fetch_add_explicit(&g_allocProfileDroppedSamples, hits,
                                  memory_order_relaxed);
        return;
    }

    uintptr_t frames[HELIX_ALLOC_PROFILE_MAX_FRAMES];
    uint32_t frameCount = HelixAllocProfile_CaptureStack(
        self, frames, HELIX_ALLOC_PROFILE_MAX_FRAMES);
    uint64_t keyHash = helixAllocHashSampleKey(rtti, frames, frameCount);
    uint32_t mask = HELIX_ALLOC_PROFILE_CAP - 1U;
    uint32_t base = (uint32_t)((keyHash ^ (keyHash >> 32U)) & mask);

    for (uint32_t p = 0U; p < HELIX_ALLOC_PROFILE_MAX_PROBE; p++) {
        HelixAllocProfileEntry *e = &table[(base + p) & mask];
        uint64_t cur = atomic_load_explicit(&e->keyHash, memory_order_acquire);
        if (cur == 0ULL) {
            uint64_t expected = 0ULL;
            if (atomic_compare_exchange_strong_explicit(
                    &e->keyHash, &expected, 1ULL, memory_order_acq_rel,
                    memory_order_acquire)) {
                e->rtti = rtti;
                e->frameCount = frameCount;
                for (uint32_t i = 0U; i < frameCount; i++) {
                    e->frames[i] = frames[i];
                }
                atomic_store_explicit(&e->sampleCount, hits,
                                      memory_order_relaxed);
                atomic_store_explicit(&e->sampledObjBytes,
                                      (uint64_t)objBytes * hits,
                                      memory_order_relaxed);
                atomic_store_explicit(&e->estimatedBytes, estWeightBytes,
                                      memory_order_relaxed);
                atomic_store_explicit(&e->keyHash, keyHash,
                                      memory_order_release);
                return;
            }
            cur = expected;
        }
        if (cur == 1ULL) {
            for (uint32_t spin = 0U; spin < 32U && cur == 1ULL; spin++) {
                Helix_CpuPause();
                cur = atomic_load_explicit(&e->keyHash, memory_order_acquire);
            }
        }
        if (cur == keyHash && e->rtti == rtti && e->frameCount == frameCount) {
            bool same = true;
            for (uint32_t i = 0U; i < frameCount; i++) {
                if (e->frames[i] != frames[i]) {
                    same = false;
                    break;
                }
            }
            if (same) {
                atomic_fetch_add_explicit(&e->sampleCount, hits,
                                          memory_order_relaxed);
                atomic_fetch_add_explicit(&e->sampledObjBytes,
                                          (uint64_t)objBytes * hits,
                                          memory_order_relaxed);
                atomic_fetch_add_explicit(&e->estimatedBytes, estWeightBytes,
                                          memory_order_relaxed);
                return;
            }
        }
    }
    atomic_fetch_add_explicit(&g_allocProfileDroppedSamples, hits,
                              memory_order_relaxed);
}

HELIX_INTERNAL void HelixAllocProfile_AccountTlabProgress(MutatorThread *self,
                                                          uintptr_t cur) {
    if (self == NULL) {
        return;
    }
    uintptr_t last = self->tlabSampleLastCursor;
    if (last != 0U && cur > last) {
        uint64_t delta = (uint64_t)(cur - last);
        if (self->allocSampleRemBytes > delta) {
            self->allocSampleRemBytes -= delta;
        } else {
            self->allocSampleRemBytes = 1ULL;
        }
    }
    self->tlabSampleLastCursor = cur;
}

HELIX_INTERNAL void HelixAllocProfile_ClampFreshTlab(MutatorThread *self) {
    if (self == NULL) {
        return;
    }
    size_t meanBytes = atomic_load_explicit(&g_helixAllocSampleMeanBytes,
                                            memory_order_relaxed);
    if (meanBytes == 0U) {
        if (self->tlabSampleEnd > self->tlab.limit) {
            self->tlab.limit = self->tlabSampleEnd;
        }
        self->tlabSampleEnd = 0U;
        self->tlabSampleLastCursor = 0U;
        return;
    }
    uintptr_t cur = __atomic_load_n(&self->tlab.cursor, __ATOMIC_RELAXED);
    uintptr_t realEnd = self->tlabSampleEnd > self->tlab.limit
                            ? self->tlabSampleEnd
                            : self->tlab.limit;
    if (cur == 0U || realEnd <= cur) {
        self->tlabSampleEnd = 0U;
        self->tlabSampleLastCursor = cur;
        return;
    }
    helixAllocEnsureThreadRng(self, meanBytes);
    self->tlabSampleLastCursor = cur;
    uint64_t rem = self->allocSampleRemBytes;
    if (rem == 0ULL) {
        rem = 1ULL;
        self->allocSampleRemBytes = 1ULL;
    }
    size_t sliceAvail = (size_t)(realEnd - cur);
    if ((uint64_t)sliceAvail >= rem) {
        self->tlabSampleEnd = realEnd;
        self->tlab.limit = cur + (uintptr_t)(rem - 1ULL);
    } else {
        self->tlab.limit = realEnd;
        self->tlabSampleEnd = 0U;
    }
}

HELIX_INTERNAL void *
HelixAllocProfile_TryAdvanceClampedTlab(HelixHeap *heap, MutatorThread *self,
                                        size_t alignedSize) {
    if (self == NULL || self->tlabSampleEnd <= self->tlab.limit) {
        return NULL;
    }
    HelixAllocBuffer *tlab = &self->tlab;
    uintptr_t cur = __atomic_load_n(&tlab->cursor, __ATOMIC_RELAXED);
    uintptr_t realEnd = self->tlabSampleEnd;

    HelixAllocProfile_AccountTlabProgress(self, cur);

    tlab->limit = realEnd;
    self->tlabSampleEnd = 0U;

    bool regionOk = (tlab->regionId == UINT32_MAX) ||
                    (heap != NULL &&
                     atomic_load_explicit(
                         (_Atomic(uint8_t) *)&heap->csetTable[tlab->regionId],
                         memory_order_relaxed) == HELIX_CSET_NONE);
    if (regionOk && cur != 0U && alignedSize <= (size_t)(realEnd - cur)) {
        uintptr_t nextCur = cur + alignedSize;
        __atomic_store_n(&tlab->cursor, nextCur, __ATOMIC_RELAXED);
        // Mark `tlabSampleLastCursor = nextCur` so `OnSlowAlloc` accounts only
        // `alignedSize` for this triggering object without re-charging `[last,
        // cur)`.
        self->tlabSampleLastCursor = nextCur;
        return (void *)cur;
    }
    return NULL;
}

HELIX_INTERNAL void HelixAllocProfile_OnSlowAlloc(MutatorThread *self,
                                                  Object *obj, Rtti *rtti,
                                                  size_t alignedSize,
                                                  bool usedTlab) {
    size_t meanBytes = atomic_load_explicit(&g_helixAllocSampleMeanBytes,
                                            memory_order_relaxed);
    if (meanBytes == 0U) {
        if (self != NULL) {
            if (self->tlabSampleEnd > self->tlab.limit) {
                self->tlab.limit = self->tlabSampleEnd;
            }
            self->tlabSampleEnd = 0U;
            self->tlabSampleLastCursor = 0U;
        }
        return;
    }

    if (self == NULL) {
        // Unattached external thread fallback.
        uint64_t seed = atomic_fetch_add_explicit(&g_allocProfileFallbackRng,
                                                  0x9E3779B97F4A7C15ULL,
                                                  memory_order_relaxed);
        uint64_t step = helixAllocNextGeometricBytes(&seed, meanBytes);
        if ((uint64_t)alignedSize >= step) {
            uint64_t hits =
                1ULL + ((uint64_t)alignedSize - step) / (uint64_t)meanBytes;
            uint64_t est = hits * (uint64_t)meanBytes;
            if ((uint64_t)alignedSize > est) {
                est = (uint64_t)alignedSize;
            }
            helixAllocRecordSample(NULL, rtti, alignedSize, hits, est);
        }
        return;
    }

    helixAllocEnsureThreadRng(self, meanBytes);

    if (!usedTlab && self->tlabSampleLastCursor != 0U) {
        uintptr_t tcur = __atomic_load_n(&self->tlab.cursor, __ATOMIC_RELAXED);
        HelixAllocProfile_AccountTlabProgress(self, tcur);
    } else if (usedTlab && self->tlabSampleLastCursor != 0U &&
               (uintptr_t)obj > self->tlabSampleLastCursor) {
        HelixAllocProfile_AccountTlabProgress(self, (uintptr_t)obj);
    }

    uint64_t rem = self->allocSampleRemBytes;
    uint64_t avail = (uint64_t)alignedSize;
    if (avail < rem) {
        self->allocSampleRemBytes = rem - avail;
    } else {
        uint64_t leftover = avail - rem;
        uint64_t hits = 1ULL;
        uint64_t nextRem =
            helixAllocNextGeometricBytes(&self->allocSampleRng, meanBytes);
        // Fast analytical jump for very large humongous allocations (> 64x
        // meanBytes) so O(1) runtime holds for any object size.
        if (leftover > (uint64_t)meanBytes * 64ULL) {
            uint64_t bulkHits = leftover / (uint64_t)meanBytes;
            hits += bulkHits;
            leftover -= bulkHits * (uint64_t)meanBytes;
        }
        while (leftover >= nextRem) {
            leftover -= nextRem;
            hits++;
            nextRem =
                helixAllocNextGeometricBytes(&self->allocSampleRng, meanBytes);
        }
        self->allocSampleRemBytes = nextRem - leftover;
        uint64_t estWeight = hits * (uint64_t)meanBytes;
        if ((uint64_t)alignedSize > estWeight) {
            estWeight = (uint64_t)alignedSize;
        }
        helixAllocRecordSample(self, rtti, alignedSize, hits, estWeight);
    }

    if (usedTlab) {
        HelixAllocProfile_ClampFreshTlab(self);
    }
}

static bool helixAllocSetRateLocked(size_t meanBytes) {
    if (meanBytes == 0U) {
        atomic_store_explicit(&g_helixAllocSampleMeanBytes, 0U,
                              memory_order_release);
        MutatorThread *self = currentMutatorThread;
        if (self != NULL) {
            if (self->tlabSampleEnd > self->tlab.limit) {
                self->tlab.limit = self->tlabSampleEnd;
            }
            self->tlabSampleEnd = 0U;
            self->tlabSampleLastCursor = 0U;
        }
        return true;
    }
    if (meanBytes < HELIX_ALLOC_PROFILE_MIN_MEAN_BYTES) {
        meanBytes = HELIX_ALLOC_PROFILE_MIN_MEAN_BYTES;
    }
    if (atomic_load_explicit(&g_allocProfileTable, memory_order_acquire) ==
        0U) {
        HelixAllocProfileEntry *tbl =
            (HelixAllocProfileEntry *)HelixFootprint_Calloc(
                HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, HELIX_ALLOC_PROFILE_CAP,
                sizeof(HelixAllocProfileEntry));
        if (tbl == NULL) {
            return false;
        }
        atomic_store_explicit(&g_allocProfileTable, (uintptr_t)tbl,
                              memory_order_release);
    }
    atomic_store_explicit(&g_helixAllocSampleMeanBytes, meanBytes,
                          memory_order_release);
    // Retire the caller's active rawPtrLab immediately without inverting
    // `helixAllocProfileLock -> HelixSynchronizer` lock order; sibling threads
    // drain at most one bounded rawPtrLab slice before
    // `tryAllocFromRawPtrLabRefill` observes `HelixAllocProfile_IsEnabled()`.
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        HelixMutatorThread_RetireRawPtrLab(self);
        HelixMutatorThread_RetireLeafTlab(self);
        self->allocSampleRemBytes = 0ULL;
        helixAllocEnsureThreadRng(self, meanBytes);
        HelixAllocProfile_ClampFreshTlab(self);
    }
    return true;
}

HELIX_INTERNAL bool HelixAllocProfile_SetSampleRate(size_t meanBytes) {
    helixAllocProfileLock();
    bool ok = helixAllocSetRateLocked(meanBytes);
    helixAllocProfileUnlock();
    return ok;
}

HELIX_INTERNAL size_t HelixAllocProfile_GetSampleRate(void) {
    return atomic_load_explicit(&g_helixAllocSampleMeanBytes,
                                memory_order_acquire);
}

static int helixAllocCompareRowDesc(const void *a, const void *b) {
    const HelixAllocProfileRow *ra = (const HelixAllocProfileRow *)a;
    const HelixAllocProfileRow *rb = (const HelixAllocProfileRow *)b;
    if (ra->estimatedBytes != rb->estimatedBytes) {
        return ra->estimatedBytes < rb->estimatedBytes ? 1 : -1;
    }
    if (ra->sampleCount != rb->sampleCount) {
        return ra->sampleCount < rb->sampleCount ? 1 : -1;
    }
    uintptr_t pa = (uintptr_t)ra->rtti;
    uintptr_t pb = (uintptr_t)rb->rtti;
    return pa < pb ? -1 : (pa > pb ? 1 : 0);
}

#define HELIX_ALLOC_SYM_CACHE_CAP 256U

typedef struct HelixAllocSymCacheEntry {
    uintptr_t pc;
    char text[96];
} HelixAllocSymCacheEntry;

#if defined(__linux__) || defined(__APPLE__)
static void helixAllocSanitizeToken(const char *src, char *dst, size_t cap) {
    if (cap == 0U) {
        return;
    }
    size_t i = 0U;
    if (src != NULL) {
        while (src[i] != '\0' && i + 1U < cap) {
            unsigned char ch = (unsigned char)src[i];
            if (ch > 0x20U && ch <= 0x7EU && ch != ';') {
                dst[i] = (char)ch;
            } else {
                dst[i] = '_';
            }
            i++;
        }
    }
    dst[i] = '\0';
}
#endif

static void helixAllocFormatFrameUncached(uintptr_t pc, char *buf, size_t cap) {
    if (cap == 0U) {
        return;
    }
#if defined(__linux__) || defined(__APPLE__)
    uintptr_t lookupPc = (pc > 0U) ? (pc - 1U) : pc;
    Dl_info dli;
    memset(&dli, 0, sizeof(dli));
    if (lookupPc >= 4096U && dladdr((const void *)lookupPc, &dli) != 0) {
        if (dli.dli_sname != NULL && dli.dli_sname[0] != '\0') {
            char sym[72];
            helixAllocSanitizeToken(dli.dli_sname, sym, sizeof(sym));
            if (sym[0] != '\0') {
                uintptr_t saddr = (uintptr_t)dli.dli_saddr;
                if (saddr != 0U && lookupPc >= saddr) {
                    uintptr_t off = lookupPc - saddr;
                    if (off == 0U) {
                        snprintf(buf, cap, "%s", sym);
                    } else {
                        snprintf(buf, cap, "%s+0x%llx", sym,
                                 (unsigned long long)off);
                    }
                    return;
                }
                snprintf(buf, cap, "%s", sym);
                return;
            }
        }
        if (dli.dli_fname != NULL && dli.dli_fname[0] != '\0' &&
            lookupPc >= (uintptr_t)dli.dli_fbase) {
            const char *base = strrchr(dli.dli_fname, '/');
            base =
                (base != NULL && base[1] != '\0') ? (base + 1) : dli.dli_fname;
            char mod[64];
            helixAllocSanitizeToken(base, mod, sizeof(mod));
            if (mod[0] != '\0') {
                uintptr_t rel = lookupPc - (uintptr_t)dli.dli_fbase;
                snprintf(buf, cap, "%s+0x%llx", mod, (unsigned long long)rel);
                return;
            }
        }
    }
#endif
    snprintf(buf, cap, "0x%llx", (unsigned long long)pc);
}

static const char *helixAllocFormatFrame(uintptr_t pc,
                                         HelixAllocSymCacheEntry *cache,
                                         char *fallbackBuf,
                                         size_t fallbackCap) {
    if (cache != NULL && pc != 0U) {
        uint64_t h = ((uint64_t)pc * 0x9E3779B97F4A7C15ULL) >> 56U;
        HelixAllocSymCacheEntry *slot =
            &cache[(uint32_t)h & (HELIX_ALLOC_SYM_CACHE_CAP - 1U)];
        if (slot->pc == pc) {
            return slot->text;
        }
        helixAllocFormatFrameUncached(pc, slot->text, sizeof(slot->text));
        slot->pc = pc;
        return slot->text;
    }
    helixAllocFormatFrameUncached(pc, fallbackBuf, fallbackCap);
    return fallbackBuf;
}

#if defined(__linux__)
typedef struct HelixAllocImageDumpCtx {
    FILE *fp;
    uint32_t count;
    char exePath[512];
} HelixAllocImageDumpCtx;

static int helixAllocDumpImageCb(struct dl_phdr_info *info, size_t size,
                                 void *rawCtx) {
    (void)size;
    HelixAllocImageDumpCtx *ctx = (HelixAllocImageDumpCtx *)rawCtx;
    if (ctx == NULL || ctx->fp == NULL || ctx->count >= 64U) {
        return 1;
    }
    const char *name =
        (info->dlpi_name != NULL && info->dlpi_name[0] != '\0')
            ? info->dlpi_name
            : (ctx->exePath[0] != '\0' ? ctx->exePath : "<main>");
    fprintf(ctx->fp, "# Image: base=0x%llx path=%s\n",
            (unsigned long long)(uintptr_t)info->dlpi_addr, name);
    ctx->count++;
    return 0;
}

static void helixAllocDumpLinuxImages(FILE *fp) {
    HelixAllocImageDumpCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.fp = fp;
    ssize_t n =
        readlink("/proc/self/exe", ctx.exePath, sizeof(ctx.exePath) - 1U);
    if (n > 0) {
        ctx.exePath[(size_t)n] = '\0';
    }
    (void)dl_iterate_phdr(helixAllocDumpImageCb, &ctx);
}
#endif

static bool helixAllocDumpLocked(const char *path) {
    if (path == NULL || path[0] == '\0') {
        return false;
    }
    const HelixAllocProfileEntry *table =
        (const HelixAllocProfileEntry *)atomic_load_explicit(
            &g_allocProfileTable, memory_order_acquire);
    if (table == NULL) {
        return false;
    }
    HelixAllocProfileRow *rows = (HelixAllocProfileRow *)HelixFootprint_Malloc(
        HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS,
        HELIX_ALLOC_PROFILE_CAP * sizeof(HelixAllocProfileRow));
    if (rows == NULL) {
        return false;
    }
    size_t rowCount = 0U;
    for (uint32_t i = 0U; i < HELIX_ALLOC_PROFILE_CAP; i++) {
        uint64_t kh =
            atomic_load_explicit(&table[i].keyHash, memory_order_acquire);
        if (kh < 2ULL) {
            continue;
        }
        uint64_t samples =
            atomic_load_explicit(&table[i].sampleCount, memory_order_relaxed);
        if (samples == 0ULL) {
            continue;
        }
        HelixAllocProfileRow *dst = &rows[rowCount++];
        dst->rtti = table[i].rtti;
        dst->frameCount = table[i].frameCount;
        for (uint32_t f = 0U; f < dst->frameCount; f++) {
            dst->frames[f] = table[i].frames[f];
        }
        dst->sampleCount = samples;
        dst->sampledObjBytes = atomic_load_explicit(&table[i].sampledObjBytes,
                                                    memory_order_relaxed);
        dst->estimatedBytes = atomic_load_explicit(&table[i].estimatedBytes,
                                                   memory_order_relaxed);
    }
    if (rowCount > 1U) {
        qsort(rows, rowCount, sizeof(HelixAllocProfileRow),
              helixAllocCompareRowDesc);
    }

    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, rows,
                            HELIX_ALLOC_PROFILE_CAP *
                                sizeof(HelixAllocProfileRow));
        return false;
    }

    size_t curMean = atomic_load_explicit(&g_helixAllocSampleMeanBytes,
                                          memory_order_acquire);
    uint64_t totalSamples =
        atomic_load_explicit(&g_allocProfileTotalSamples, memory_order_relaxed);
    uint64_t totalEst = atomic_load_explicit(&g_allocProfileTotalEstBytes,
                                             memory_order_relaxed);
    uint64_t dropped = atomic_load_explicit(&g_allocProfileDroppedSamples,
                                            memory_order_relaxed);

    fprintf(fp,
            "# Helix GC Allocation Profile (meanSampleBytes=%zu, "
            "totalSamples=%llu, estimatedTotalBytes=%llu, sites=%zu, "
            "droppedSamples=%llu)\n",
            curMean, (unsigned long long)totalSamples,
            (unsigned long long)totalEst, rowCount,
            (unsigned long long)dropped);
#if defined(__linux__)
    helixAllocDumpLinuxImages(fp);
#endif

    HelixAllocSymCacheEntry *symCache =
        (HelixAllocSymCacheEntry *)HelixFootprint_Calloc(
            HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, HELIX_ALLOC_SYM_CACHE_CAP,
            sizeof(HelixAllocSymCacheEntry));

    size_t topShow = rowCount < 32U ? rowCount : 32U;
    if (topShow > 0U) {
        fprintf(fp, "# Top Allocation Sites:\n");
        for (size_t i = 0U; i < topShow; i++) {
            char clsName[128];
            helixFormatRttiName(rows[i].rtti, clsName, sizeof(clsName));
            double pct = totalEst > 0ULL
                             ? (100.0 * (double)rows[i].estimatedBytes /
                                (double)totalEst)
                             : 0.0;
            uint64_t avgObj =
                rows[i].sampleCount > 0ULL
                    ? (rows[i].sampledObjBytes / rows[i].sampleCount)
                    : 0ULL;
            fprintf(fp,
                    "#   %2zu. %5.1f%%  %12llu B (%6llu samples, avg %8llu B) "
                    " %s",
                    i + 1U, pct, (unsigned long long)rows[i].estimatedBytes,
                    (unsigned long long)rows[i].sampleCount,
                    (unsigned long long)avgObj, clsName);
            if (rows[i].frameCount > 0U) {
                fprintf(fp, " [");
                for (uint32_t f = 0U; f < rows[i].frameCount; f++) {
                    char fb[96];
                    const char *frameStr = helixAllocFormatFrame(
                        rows[i].frames[f], symCache, fb, sizeof(fb));
                    fprintf(fp, "%s%s", f == 0U ? "" : " <- ", frameStr);
                }
                fprintf(fp, "]");
            }
            fprintf(fp, "\n");
        }
    }

    // Collapsed-stack entries (root -> leaf; compatible with flamegraph.pl and
    // speedscope.app while '#' header comments above are ignored by parsers).
    for (size_t i = 0U; i < rowCount; i++) {
        char clsName[128];
        helixFormatRttiName(rows[i].rtti, clsName, sizeof(clsName));
        if (rows[i].frameCount > 0U) {
            for (uint32_t rev = rows[i].frameCount; rev > 0U; rev--) {
                char fb[96];
                const char *frameStr = helixAllocFormatFrame(
                    rows[i].frames[rev - 1U], symCache, fb, sizeof(fb));
                fprintf(fp, "%s;", frameStr);
            }
        } else {
            fprintf(fp, "helix_alloc;");
        }
        fprintf(fp, "%s %llu\n", clsName,
                (unsigned long long)rows[i].estimatedBytes);
    }

    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, symCache,
                        HELIX_ALLOC_SYM_CACHE_CAP *
                            sizeof(HelixAllocSymCacheEntry));
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, rows,
                        HELIX_ALLOC_PROFILE_CAP * sizeof(HelixAllocProfileRow));
    bool ok = (fflush(fp) == 0) && (ferror(fp) == 0);
    if (fclose(fp) != 0) {
        ok = false;
    }
    if (!ok) {
        (void)remove(path);
    }
    return ok;
}

HELIX_INTERNAL bool HelixAllocProfile_Dump(const char *path) {
    if (path == NULL || path[0] == '\0') {
        return false;
    }
    helixAllocProfileLock();
    bool ok = helixAllocDumpLocked(path);
    helixAllocProfileUnlock();
    return ok;
}

HELIX_INTERNAL void HelixAllocProfile_InitFromEnv(void) {
    const char *pathEnv = getenv("GC_HELIX_ALLOC_PROFILE_PATH");
    bool hasPath = (pathEnv != NULL && pathEnv[0] != '\0');
    size_t rate = Parse_Env_Or_Default("GC_HELIX_ALLOC_SAMPLE_BYTES", 0U);
    if (rate == 0U && hasPath) {
        rate = HELIX_ALLOC_PROFILE_DEFAULT_MEAN_BYTES;
    }
    if (rate == 0U && !hasPath) {
        return;
    }
    helixAllocProfileLock();
    if (hasPath) {
        size_t len = strlen(pathEnv);
        if (len < sizeof(g_allocProfileAutoPath)) {
            memcpy(g_allocProfileAutoPath, pathEnv, len + 1U);
            atomic_store_explicit(&g_allocProfileHasAutoPath, true,
                                  memory_order_release);
        }
    }
    if (rate > 0U) {
        (void)helixAllocSetRateLocked(rate);
    }
    helixAllocProfileUnlock();
}

HELIX_INTERNAL void HelixAllocProfile_Shutdown(void) {
    helixAllocProfileLock();
    if (g_allocProfileAutoPath[0] != '\0' &&
        atomic_load_explicit(&g_allocProfileTable, memory_order_acquire) !=
            0U) {
        (void)helixAllocDumpLocked(g_allocProfileAutoPath);
    }
    g_allocProfileAutoPath[0] = '\0';
    atomic_store_explicit(&g_allocProfileHasAutoPath, false,
                          memory_order_release);
    atomic_store_explicit(&g_helixAllocSampleMeanBytes, 0U,
                          memory_order_release);
    HelixAllocProfileEntry *tbl =
        (HelixAllocProfileEntry *)atomic_exchange_explicit(
            &g_allocProfileTable, 0U, memory_order_acq_rel);
    atomic_store_explicit(&g_allocProfileTotalSamples, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_allocProfileTotalEstBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_allocProfileDroppedSamples, 0ULL,
                          memory_order_relaxed);
    helixAllocProfileUnlock();
    HelixFootprint_Free(HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS, tbl,
                        HELIX_ALLOC_PROFILE_CAP *
                            sizeof(HelixAllocProfileEntry));
}

HELIX_INTERNAL bool HelixAllocProfile_HasPendingAutoDump(void) {
    return atomic_load_explicit(&g_allocProfileHasAutoPath,
                                memory_order_acquire) &&
           atomic_load_explicit(&g_allocProfileTable, memory_order_acquire) !=
               0U;
}

HELIX_INTERNAL void HelixAllocProfile_FlushAutoOnExit(void) {
    if (!HelixAllocProfile_HasPendingAutoDump()) {
        return;
    }
    if (!helixAllocProfileTryLockTimeout(200ULL)) {
        return;
    }
    if (g_allocProfileAutoPath[0] != '\0' &&
        atomic_load_explicit(&g_allocProfileTable, memory_order_acquire) !=
            0U) {
        (void)helixAllocDumpLocked(g_allocProfileAutoPath);
        g_allocProfileAutoPath[0] = '\0';
        atomic_store_explicit(&g_allocProfileHasAutoPath, false,
                              memory_order_release);
    }
    helixAllocProfileUnlock();
}

HELIX_INTERNAL void HelixAllocProfile_AfterForkChild(void) {
    atomic_store_explicit(&g_allocProfileLock, 0U, memory_order_relaxed);
    g_allocProfileAutoPath[0] = '\0';
    atomic_store_explicit(&g_allocProfileHasAutoPath, false,
                          memory_order_release);
    atomic_store_explicit(&g_helixAllocSampleMeanBytes, 0U,
                          memory_order_release);
    atomic_store_explicit(&g_allocProfileTable, 0U, memory_order_release);
    atomic_store_explicit(&g_allocProfileTotalSamples, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_allocProfileTotalEstBytes, 0ULL,
                          memory_order_relaxed);
    atomic_store_explicit(&g_allocProfileDroppedSamples, 0ULL,
                          memory_order_relaxed);
}

#endif // defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX) &&
       // !defined(SCALANATIVE_GC_HELIX_NO_MMU)
