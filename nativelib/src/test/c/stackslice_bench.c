/*
 * stackslice_bench.c - Reproducible benchmark harness comparing exact
 * stack scanning (Helix, Commix, Immix via gc/shared/stackslice/) against
 * a conservative word-by-word scan baseline.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#define _DEFAULT_SOURCE

#include <stdint.h>
#include <stdio.h>

#include "gc/commix/CommixPreciseStack.h"
#include "gc/helix/HelixStackFrame.h"
#include "gc/immix/ImmixPreciseStack.h"

#if !COMMIX_PRECISE_STACK_ENABLED || !IMMIX_PRECISE_STACK_ENABLED || \
    !defined(SCALANATIVE_HELIX_STACKFRAME)

int main(void) {
    printf("SKIP: compile with -DSCALANATIVE_PRECISE_STACK "
           "-DSCALANATIVE_HELIX_STACKFRAME on 64-bit x86_64/aarch64\n");
    return 0;
}

#else

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* --------------------------------------------------------------------------
 * Configuration constants
 * -------------------------------------------------------------------------- */
#define BENCH_N_SLICES      10000u
#define BENCH_WARMUP_RUNS   2u
#define BENCH_MEASURE_RUNS  9u

/* 2KB slice: 8 frames * 256B = 2048B, 3 live GC refs per frame (24/slice) */
#define S2K_FRAMES          8u
#define S2K_FRAME_BYTES     256u
#define S2K_REFS_PER_FRAME  3u
#define S2K_SLICE_BYTES     (S2K_FRAMES * S2K_FRAME_BYTES)

/* 8KB slice: 16 frames * 512B = 8192B, 4 live GC refs per frame (64/slice) */
#define S8K_FRAMES          16u
#define S8K_FRAME_BYTES     512u
#define S8K_REFS_PER_FRAME  4u
#define S8K_SLICE_BYTES     (S8K_FRAMES * S8K_FRAME_BYTES)

/* Fake heap: 65,536 object slots of 64 bytes each (4 MiB total). */
#define HEAP_OBJ_SIZE       64u
#define HEAP_OBJ_COUNT      65536u
#define HEAP_TOTAL_BYTES    ((size_t)HEAP_OBJ_COUNT * (size_t)HEAP_OBJ_SIZE)
#define HEAP_BITMAP_WORDS   (HEAP_OBJ_COUNT / 64u)

/* Synthetic base address for fake code PCs (non-zero, page-aligned). */
#define FAKE_CODE_BASE      ((uint64_t)0x00400000ULL)
#define FAKE_FUNC_STRIDE    ((uint64_t)0x100ULL)
#define FAKE_SAFEPOINT_OFF  ((uint32_t)0x10u)

/* Bench 2 (False retention) */
#define B2_N_SLICES         1000u
#define B2_LIVE_PER_FRAME   2u
#define B2_STALE_PER_FRAME  3u

/* Bench 3 (StackMap_Lookup hot-path latency) */
#define B3_LOOKUPS_PER_RUN  2000000u

/* Bench 4 (Park / Resume cycle latency) */
#define B4_CYCLES_PER_RUN   500000u

/* --------------------------------------------------------------------------
 * Timing and statistics helpers
 * -------------------------------------------------------------------------- */
static uint64_t nowNs(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct RunStats {
    double median;
    double min;
    double max;
} RunStats;

static int cmpDouble(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    if (da < db) return -1;
    if (da > db) return 1;
    return 0;
}

static RunStats computeStats(double *samples, size_t n) {
    qsort(samples, n, sizeof(double), cmpDouble);
    RunStats st;
    st.min = samples[0];
    st.max = samples[n - 1u];
    if ((n & 1u) == 1u) {
        st.median = samples[n / 2u];
    } else {
        st.median = 0.5 * (samples[n / 2u - 1u] + samples[n / 2u]);
    }
    return st;
}

/* Simple deterministic xorshift64 PRNG. */
static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static volatile uint64_t g_sink = 0;

/* --------------------------------------------------------------------------
 * Minimal byte-buffer writer for synthetic LLVM StackMap v3 tables
 * -------------------------------------------------------------------------- */
typedef struct Buf {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buf;

static void bufReserve(Buf *b, size_t extra) {
    if (b->len + extra <= b->cap) {
        return;
    }
    size_t ncap = b->cap ? b->cap * 2u : 1024u;
    while (ncap < b->len + extra) {
        ncap *= 2u;
    }
    b->data = (uint8_t *)realloc(b->data, ncap);
    assert(b->data != NULL);
    b->cap = ncap;
}

static void bufU8(Buf *b, uint8_t v) {
    bufReserve(b, 1u);
    b->data[b->len++] = v;
}

static void bufU16(Buf *b, uint16_t v) {
    bufReserve(b, 2u);
    memcpy(b->data + b->len, &v, 2u);
    b->len += 2u;
}

static void bufU32(Buf *b, uint32_t v) {
    bufReserve(b, 4u);
    memcpy(b->data + b->len, &v, 4u);
    b->len += 4u;
}

static void bufU64(Buf *b, uint64_t v) {
    bufReserve(b, 8u);
    memcpy(b->data + b->len, &v, 8u);
    b->len += 8u;
}

static void bufAlign8(Buf *b) {
    while ((b->len & 7u) != 0u) {
        bufU8(b, 0u);
    }
}

static void bufWriteLoc(Buf *b, uint8_t type, uint16_t reg, int32_t off) {
    bufU8(b, type);
    bufU8(b, 0u);
    bufU16(b, 8u);
    bufU16(b, reg);
    bufU16(b, 0u);
    bufU32(b, (uint32_t)off);
}

static uint16_t hostSpDwarfReg(void) {
#if defined(__aarch64__)
    return 31u;
#else
    return 7u;
#endif
}

static uint64_t archStackSizeForFrame(uint32_t frameBytes) {
#if defined(__aarch64__)
    return (uint64_t)frameBytes;
#else
    /* x86_64: return address occupies the top 8 bytes of callerSpDeltaBytes */
    return (uint64_t)(frameBytes - 8u);
#endif
}

static void buildStackMapTable(Buf *b,
                               uint32_t numFuncs,
                               uint32_t frameBytes,
                               uint32_t refsPerFrame,
                               uint32_t firstRefOffBytes,
                               uint32_t refStrideBytes) {
    uint16_t spReg = hostSpDwarfReg();
    uint64_t stackSize = archStackSizeForFrame(frameBytes);

    bufU8(b, 3u); /* version 3 */
    bufU8(b, 0u);
    bufU16(b, 0u);
    bufU32(b, numFuncs);
    bufU32(b, 0u); /* NumConstants */
    bufU32(b, numFuncs); /* 1 record per function */

    for (uint32_t f = 0; f < numFuncs; ++f) {
        uint64_t fnAddr = FAKE_CODE_BASE + (uint64_t)f * FAKE_FUNC_STRIDE;
        bufU64(b, fnAddr);
        bufU64(b, stackSize);
        bufU64(b, 1u); /* recordCount */
    }

    for (uint32_t f = 0; f < numFuncs; ++f) {
        uint16_t numLocs = (uint16_t)(3u + 2u * refsPerFrame);
        bufU64(b, (uint64_t)(f + 1u)); /* patchpoint ID */
        bufU32(b, FAKE_SAFEPOINT_OFF);
        bufU16(b, 0u);
        bufU16(b, numLocs);
        /* Standard statepoint header: 3 constant operands */
        bufWriteLoc(b, SM_LOC_CONSTANT, 0u, 0);
        bufWriteLoc(b, SM_LOC_CONSTANT, 0u, 0);
        bufWriteLoc(b, SM_LOC_CONSTANT, 0u, 0);
        /* Direct/base pointer pairs */
        for (uint32_t r = 0; r < refsPerFrame; ++r) {
            int32_t off = (int32_t)(firstRefOffBytes + r * refStrideBytes);
            bufWriteLoc(b, SM_LOC_INDIRECT, spReg, off);
            bufWriteLoc(b, SM_LOC_INDIRECT, spReg, off);
        }
        bufAlign8(b);
        bufU16(b, 0u);
        bufU16(b, 0u);
        bufAlign8(b);
    }
}

/* --------------------------------------------------------------------------
 * Fake heap + bitmap mark context
 * -------------------------------------------------------------------------- */
typedef struct FakeHeap {
    uintptr_t base;
    uintptr_t end;
    uint64_t markBitmap[HEAP_BITMAP_WORDS];
    uint64_t slotsVisited;
    uint64_t uniqueMarked;
} FakeHeap;

static void fakeHeapInit(FakeHeap *h) {
    memset(h, 0, sizeof(*h));
    h->base = (uintptr_t)0x0000100000000000ULL;
    h->end = h->base + (uintptr_t)HEAP_TOTAL_BYTES;
}

static void fakeHeapClearMarks(FakeHeap *h) {
    memset(h->markBitmap, 0, sizeof(h->markBitmap));
    h->slotsVisited = 0u;
    h->uniqueMarked = 0u;
}

static inline uintptr_t fakeHeapObjAddr(const FakeHeap *h, uint32_t objIdx) {
    return h->base + (uintptr_t)objIdx * (uintptr_t)HEAP_OBJ_SIZE;
}

static inline void fakeHeapMarkWord(FakeHeap *h, uintptr_t word) {
    if (word < h->base || word >= h->end) {
        return;
    }
    uintptr_t rel = word - h->base;
    if ((rel & (HEAP_OBJ_SIZE - 1u)) != 0u) {
        return;
    }
    uint32_t idx = (uint32_t)(rel / HEAP_OBJ_SIZE);
    uint32_t w = idx >> 6u;
    uint64_t bit = UINT64_C(1) << (idx & 63u);
    h->slotsVisited++;
    if ((h->markBitmap[w] & bit) == 0u) {
        h->markBitmap[w] |= bit;
        h->uniqueMarked++;
    }
}

static void exactMarkSlotCommix(void **slot, void *ctx) {
    FakeHeap *h = (FakeHeap *)ctx;
    fakeHeapMarkWord(h, (uintptr_t)(*slot));
}

static void exactMarkSlotImmix(void **slot, void *ctx) {
    FakeHeap *h = (FakeHeap *)ctx;
    fakeHeapMarkWord(h, (uintptr_t)(*slot));
}

static void exactMarkSlotHelix(void **slot,
                               bool isDerived,
                               void **baseSlot,
                               void *ctx) {
    (void)isDerived;
    (void)baseSlot;
    FakeHeap *h = (FakeHeap *)ctx;
    fakeHeapMarkWord(h, (uintptr_t)(*slot));
}

static int conservativeFallback(uintptr_t curSp,
                                uint32_t remainingBytes,
                                uintptr_t curIP,
                                void *ctx) {
    (void)curIP;
    FakeHeap *h = (FakeHeap *)ctx;
    const uintptr_t *words = (const uintptr_t *)curSp;
    size_t nWords = (size_t)remainingBytes / sizeof(uintptr_t);
    for (size_t i = 0; i < nWords; ++i) {
        fakeHeapMarkWord(h, words[i]);
    }
    return 0;
}

/* Cold O(1) dirty-bit handle visitor for Helix bench */
static bool helixBenchHandleVisitor(void *suspendedStackHandle,
                                    HelixSfv2VisitSliceFn visitFn,
                                    void *ctx) {
    return visitFn(suspendedStackHandle, ctx);
}

/* --------------------------------------------------------------------------
 * Slice pool construction
 * -------------------------------------------------------------------------- */
typedef struct SlicePool {
    uint32_t numSlices;
    uint32_t numFrames;
    uint32_t frameBytes;
    uint32_t sliceBytes;
    uint32_t refsPerFrame;
    uint32_t stalePerFrame;
    uint8_t *stackMem; /* contiguous aligned buffers */
    StackFrameSlice **slices;
    uint64_t expectedLiveUnique;
    uint64_t expectedStaleUnique;
} SlicePool;

static void slicePoolCreate(SlicePool *pool,
                            const FakeHeap *heap,
                            uint32_t numSlices,
                            uint32_t numFrames,
                            uint32_t frameBytes,
                            uint32_t refsPerFrame,
                            uint32_t firstRefOffBytes,
                            uint32_t refStrideBytes,
                            uint32_t stalePerFrame,
                            bool uniquePerSlice) {
    memset(pool, 0, sizeof(*pool));
    pool->numSlices = numSlices;
    pool->numFrames = numFrames;
    pool->frameBytes = frameBytes;
    pool->sliceBytes = numFrames * frameBytes;
    pool->refsPerFrame = refsPerFrame;
    pool->stalePerFrame = stalePerFrame;

    size_t totalMem = (size_t)numSlices * (size_t)pool->sliceBytes;
    int rc = posix_memalign((void **)&pool->stackMem, 64u, totalMem);
    assert(rc == 0 && pool->stackMem != NULL);
    memset(pool->stackMem, 0, totalMem);

    pool->slices = (StackFrameSlice **)calloc(numSlices, sizeof(StackFrameSlice *));
    assert(pool->slices != NULL);

    uint64_t rng = UINT64_C(0x9E3779B97F4A7C15);
    /* Partition object IDs so live pointers and stale aliases never collide. */
    uint32_t liveBase = 0u;
    uint32_t staleBase = HEAP_OBJ_COUNT / 2u;
    uint32_t liveCursor = liveBase;
    uint32_t staleCursor = staleBase;

    uint32_t wordsPerFrame = frameBytes / (uint32_t)sizeof(uintptr_t);
    int32_t retOff = StackMap_ArchReturnAddrOffset((uint32_t)archStackSizeForFrame(frameBytes));

    for (uint32_t s = 0; s < numSlices; ++s) {
        uint8_t *buf = pool->stackMem + (size_t)s * (size_t)pool->sliceBytes;

        for (uint32_t f = 0; f < numFrames; ++f) {
            uint8_t *frame = buf + (size_t)f * (size_t)frameBytes;
            uintptr_t *words = (uintptr_t *)frame;

            /* Fill non-ref slots with realistic integers / mixed scalars. */
            for (uint32_t w = 0; w < wordsPerFrame; ++w) {
                words[w] = (uintptr_t)(xorshift64(&rng) & 0x0000FFFFULL);
            }

            /* Place exact live GC refs at StackMap-documented offsets. */
            for (uint32_t r = 0; r < refsPerFrame; ++r) {
                uint32_t off = firstRefOffBytes + r * refStrideBytes;
                uint32_t objIdx;
                if (uniquePerSlice) {
                    objIdx = liveCursor++;
                    assert(objIdx < staleBase);
                } else {
                    objIdx = liveBase + (uint32_t)(xorshift64(&rng) % (HEAP_OBJ_COUNT / 2u));
                }
                uintptr_t ptr = fakeHeapObjAddr(heap, objIdx);
                memcpy(frame + off, &ptr, sizeof(ptr));
            }

            /* Place stale/dead pointer-like integers at non-GC slots. */
            for (uint32_t k = 0; k < stalePerFrame; ++k) {
                uint32_t off = firstRefOffBytes + (refsPerFrame + k) * refStrideBytes;
                assert(off + sizeof(uintptr_t) <= (uint32_t)retOff);
                uint32_t objIdx;
                if (uniquePerSlice) {
                    objIdx = staleCursor++;
                    assert(objIdx < HEAP_OBJ_COUNT);
                } else {
                    objIdx = staleBase + (uint32_t)(xorshift64(&rng) % (HEAP_OBJ_COUNT / 2u));
                }
                uintptr_t stalePtr = fakeHeapObjAddr(heap, objIdx);
                memcpy(frame + off, &stalePtr, sizeof(stalePtr));
            }

            /* Chain return address: frames 0..numFrames-2 return into frame f+1.
             * Top frame (numFrames-1) returns to 0 so the walk ends cleanly. */
            uintptr_t retIP = 0u;
            if (f + 1u < numFrames) {
                retIP = (uintptr_t)(FAKE_CODE_BASE +
                                    (uint64_t)(f + 1u) * FAKE_FUNC_STRIDE +
                                    FAKE_SAFEPOINT_OFF);
            }
            memcpy(frame + retOff, &retIP, sizeof(retIP));
        }

        StackFrameSlice *slice = StackSliceDelimccOneshot_Create();
        assert(slice != NULL);
        uintptr_t entryIP = (uintptr_t)(FAKE_CODE_BASE + FAKE_SAFEPOINT_OFF);
        int prc = StackSliceDelimccOneshot_Park(
            slice,
            (uintptr_t)buf,
            (uintptr_t)(buf + pool->sliceBytes),
            entryIP,
            0u,
            NULL,
            0u,
            0u,
            NULL,
            NULL,
            NULL);
        assert(prc == REFMAP_OK);
        /* Set Helix dirty bits (both clean-testable and initially dirty). */
        __atomic_fetch_or(&slice->flags,
                          HELIX_SFS_FLAG_DIRTY_YOUNG | HELIX_SFS_FLAG_DIRTY_OLD,
                          __ATOMIC_RELEASE);
        pool->slices[s] = slice;
    }

    if (uniquePerSlice) {
        pool->expectedLiveUnique = (uint64_t)(liveCursor - liveBase);
        pool->expectedStaleUnique = (uint64_t)(staleCursor - staleBase);
    }
}

static void slicePoolDestroy(SlicePool *pool) {
    for (uint32_t s = 0; s < pool->numSlices; ++s) {
        if (pool->slices[s] != NULL) {
            (void)StackSliceDelimccOneshot_Resume(pool->slices[s], NULL, 0u, NULL);
            StackSliceDelimccOneshot_Destroy(pool->slices[s]);
        }
    }
    free(pool->slices);
    free(pool->stackMem);
    memset(pool, 0, sizeof(*pool));
}

/* --------------------------------------------------------------------------
 * Bench 1: Parked VT Slice Scan Throughput & Latency
 * -------------------------------------------------------------------------- */
typedef enum ScanKind {
    SCAN_CONSERVATIVE = 0,
    SCAN_HELIX_DIRTY,
    SCAN_HELIX_COLD_SKIP,
    SCAN_COMMIX,
    SCAN_IMMIX
} ScanKind;

static const char *scanKindName(ScanKind k) {
    switch (k) {
        case SCAN_CONSERVATIVE:    return "Conservative (word scan)";
        case SCAN_HELIX_DIRTY:     return "Helix (dirty full walk)";
        case SCAN_HELIX_COLD_SKIP: return "Helix (cold O(1) skip)";
        case SCAN_COMMIX:          return "Commix (SCAN_ONLY)";
        case SCAN_IMMIX:           return "Immix (SCAN_ONLY)";
    }
    return "unknown";
}

static void runBench1ForSliceSize(const char *label,
                                  uint32_t numFrames,
                                  uint32_t frameBytes,
                                  uint32_t refsPerFrame,
                                  uint32_t stalePerFrame) {
    FakeHeap heap;
    fakeHeapInit(&heap);

    Buf smBuf;
    memset(&smBuf, 0, sizeof(smBuf));
    buildStackMapTable(&smBuf, numFrames, frameBytes, refsPerFrame, 8u, 16u);

    HelixStackFrameState helixSt;
    CommixPreciseStackState commixSt;
    ImmixPreciseStackState immixSt;
    if (!HelixStackFrame_InitFromBuffers(&helixSt, smBuf.data, smBuf.len,
                                         NULL, 0u, 0u, 0u, CFI_ARCH_HOST) ||
        !CommixPreciseStack_InitFromBuffers(&commixSt, smBuf.data, smBuf.len,
                                            NULL, 0u, 0u, 0u, CFI_ARCH_HOST) ||
        !ImmixPreciseStack_InitFromBuffers(&immixSt, smBuf.data, smBuf.len,
                                           NULL, 0u, 0u, 0u, CFI_ARCH_HOST)) {
        fprintf(stderr, "stackslice_bench: failed to init stackmap state\n");
        abort();
    }

    SlicePool pool;
    slicePoolCreate(&pool, &heap, BENCH_N_SLICES, numFrames, frameBytes,
                    refsPerFrame, 8u, 16u, stalePerFrame, false);

    /* Ensure cold-skip slices have DIRTY_YOUNG cleared once beforehand. */
    HelixStackFrame_RegisterOneshotChainVisitor(helixBenchHandleVisitor);

    printf("\n=== Bench 1: Parked VT Slice Scan (%s, %u slices, %u frames x %uB, "
           "%u live refs/frame, %u stale/frame) ===\n",
           label, BENCH_N_SLICES, numFrames, frameBytes,
           refsPerFrame, stalePerFrame);
    printf("%-26s | %10s | %10s | %10s | %9s | %9s | %12s | %12s\n",
           "Scanner", "med ns/sl", "min ns/sl", "max ns/sl",
           "total ms", "speedup", "slots/run", "uniq_marked");

    double consMedianNs = 0.0;

    for (int kind = SCAN_CONSERVATIVE; kind <= SCAN_IMMIX; ++kind) {
        if (kind == SCAN_HELIX_COLD_SKIP) {
            for (uint32_t s = 0; s < pool.numSlices; ++s) {
                __atomic_fetch_and(&pool.slices[s]->flags,
                                   ~HELIX_SFS_FLAG_DIRTY_YOUNG,
                                   __ATOMIC_RELEASE);
            }
        }

        double samples[BENCH_MEASURE_RUNS];
        uint64_t lastSlots = 0u;
        uint64_t lastUnique = 0u;

        for (uint32_t run = 0; run < BENCH_WARMUP_RUNS + BENCH_MEASURE_RUNS; ++run) {
            fakeHeapClearMarks(&heap);
            uint64_t t0 = nowNs();

            for (uint32_t s = 0; s < pool.numSlices; ++s) {
                StackFrameSlice *slice = pool.slices[s];
                switch ((ScanKind)kind) {
                    case SCAN_CONSERVATIVE: {
                        const uintptr_t *words = (const uintptr_t *)slice->payloadRef;
                        size_t nWords = (size_t)pool.sliceBytes / sizeof(uintptr_t);
                        for (size_t i = 0; i < nWords; ++i) {
                            fakeHeapMarkWord(&heap, words[i]);
                        }
                        break;
                    }
                    case SCAN_HELIX_DIRTY: {
                        HelixSfv2WalkResult wr;
                        bool ok = HelixStackFrame_WalkOneshotSliceSTW(
                            &helixSt, slice, 0u, 0u,
                            exactMarkSlotHelix, conservativeFallback,
                            &heap, &wr);
                        assert(ok);
                        break;
                    }
                    case SCAN_HELIX_COLD_SKIP: {
                        bool dirty = HelixStackFrame_ConsumeDirtyForHandle(
                            slice, HELIX_SFV2_DIRTY_YOUNG);
                        if (dirty) {
                            HelixSfv2WalkResult wr;
                            bool ok = HelixStackFrame_WalkOneshotSliceSTW(
                                &helixSt, slice, 0u, 0u,
                                exactMarkSlotHelix, conservativeFallback,
                                &heap, &wr);
                            assert(ok);
                        }
                        break;
                    }
                    case SCAN_COMMIX: {
                        CommixPreciseWalkResult wr;
                        bool ok = CommixPreciseStack_ScanOneshotSliceSTW(
                            &commixSt, slice, 0u, 0u,
                            exactMarkSlotCommix, conservativeFallback,
                            &heap, &wr);
                        assert(ok);
                        break;
                    }
                    case SCAN_IMMIX: {
                        ImmixPreciseWalkResult wr;
                        bool ok = ImmixPreciseStack_ScanOneshotSliceSTW(
                            &immixSt, slice, 0u, 0u,
                            exactMarkSlotImmix, conservativeFallback,
                            &heap, &wr);
                        assert(ok);
                        break;
                    }
                }
            }

            uint64_t dt = nowNs() - t0;
            g_sink += heap.slotsVisited + heap.uniqueMarked;
            lastSlots = heap.slotsVisited;
            lastUnique = heap.uniqueMarked;

            if (run >= BENCH_WARMUP_RUNS) {
                samples[run - BENCH_WARMUP_RUNS] = (double)dt / (double)pool.numSlices;
            }
        }

        RunStats rs = computeStats(samples, BENCH_MEASURE_RUNS);
        if (kind == SCAN_CONSERVATIVE) {
            consMedianNs = rs.median;
        }
        double totalMs = (rs.median * (double)pool.numSlices) / 1.0e6;
        double speedup = consMedianNs / rs.median;

        printf("%-26s | %10.1f | %10.1f | %10.1f | %9.3f | %8.2fx | %12" PRIu64 " | %12" PRIu64 "\n",
               scanKindName((ScanKind)kind),
               rs.median, rs.min, rs.max,
               totalMs, speedup,
               lastSlots, lastUnique);
    }

    slicePoolDestroy(&pool);
    HelixStackFrame_Destroy(&helixSt);
    CommixPreciseStack_Destroy(&commixSt);
    ImmixPreciseStack_Destroy(&immixSt);
    free(smBuf.data);
}

/* --------------------------------------------------------------------------
 * Bench 2: False Retention (Pinned / Mistakenly Retained Objects)
 * -------------------------------------------------------------------------- */
static void runBench2FalseRetention(void) {
    FakeHeap heap;
    fakeHeapInit(&heap);

    const uint32_t numFrames = 8u;
    const uint32_t frameBytes = 256u;

    Buf smBuf;
    memset(&smBuf, 0, sizeof(smBuf));
    buildStackMapTable(&smBuf, numFrames, frameBytes, B2_LIVE_PER_FRAME, 8u, 16u);

    HelixStackFrameState helixSt;
    CommixPreciseStackState commixSt;
    ImmixPreciseStackState immixSt;
    if (!HelixStackFrame_InitFromBuffers(&helixSt, smBuf.data, smBuf.len,
                                         NULL, 0u, 0u, 0u, CFI_ARCH_HOST) ||
        !CommixPreciseStack_InitFromBuffers(&commixSt, smBuf.data, smBuf.len,
                                            NULL, 0u, 0u, 0u, CFI_ARCH_HOST) ||
        !ImmixPreciseStack_InitFromBuffers(&immixSt, smBuf.data, smBuf.len,
                                           NULL, 0u, 0u, 0u, CFI_ARCH_HOST)) {
        fprintf(stderr, "stackslice_bench: failed to init stackmap state\n");
        abort();
    }

    SlicePool pool;
    slicePoolCreate(&pool, &heap, B2_N_SLICES, numFrames, frameBytes,
                    B2_LIVE_PER_FRAME, 8u, 16u, B2_STALE_PER_FRAME, true);

    printf("\n=== Bench 2: False Retention (%u slices, %" PRIu64 " true live, %" PRIu64 " stale heap-aliasing dead words) ===\n",
           B2_N_SLICES, pool.expectedLiveUnique, pool.expectedStaleUnique);
    printf("%-26s | %10s | %12s | %14s | %12s\n",
           "Scanner", "true_live", "total_marked", "false_retained", "false_rate");

    uint64_t consTotal = 0u;
    uint64_t helixTotal = 0u;
    uint64_t commixTotal = 0u;
    uint64_t immixTotal = 0u;

    /* Conservative */
    fakeHeapClearMarks(&heap);
    for (uint32_t s = 0; s < pool.numSlices; ++s) {
        const uintptr_t *words = (const uintptr_t *)pool.slices[s]->payloadRef;
        size_t nWords = (size_t)pool.sliceBytes / sizeof(uintptr_t);
        for (size_t i = 0; i < nWords; ++i) {
            fakeHeapMarkWord(&heap, words[i]);
        }
    }
    consTotal = heap.uniqueMarked;

    /* Helix */
    fakeHeapClearMarks(&heap);
    for (uint32_t s = 0; s < pool.numSlices; ++s) {
        HelixSfv2WalkResult wr;
        bool ok = HelixStackFrame_WalkOneshotSliceSTW(
            &helixSt, pool.slices[s], 0u, 0u,
            exactMarkSlotHelix, conservativeFallback, &heap, &wr);
        if (!ok) {
            fprintf(stderr, "stackslice_bench: helix scan failed\n");
            abort();
        }
    }
    helixTotal = heap.uniqueMarked;

    /* Commix */
    fakeHeapClearMarks(&heap);
    for (uint32_t s = 0; s < pool.numSlices; ++s) {
        CommixPreciseWalkResult wr;
        bool ok = CommixPreciseStack_ScanOneshotSliceSTW(
            &commixSt, pool.slices[s], 0u, 0u,
            exactMarkSlotCommix, conservativeFallback, &heap, &wr);
        if (!ok) {
            fprintf(stderr, "stackslice_bench: commix scan failed\n");
            abort();
        }
    }
    commixTotal = heap.uniqueMarked;

    /* Immix */
    fakeHeapClearMarks(&heap);
    for (uint32_t s = 0; s < pool.numSlices; ++s) {
        ImmixPreciseWalkResult wr;
        bool ok = ImmixPreciseStack_ScanOneshotSliceSTW(
            &immixSt, pool.slices[s], 0u, 0u,
            exactMarkSlotImmix, conservativeFallback, &heap, &wr);
        if (!ok) {
            fprintf(stderr, "stackslice_bench: immix scan failed\n");
            abort();
        }
    }
    immixTotal = heap.uniqueMarked;

    const char *names[4] = {
        "Conservative (word scan)",
        "Helix (exact)",
        "Commix (exact)",
        "Immix (exact)"
    };
    uint64_t totals[4] = {consTotal, helixTotal, commixTotal, immixTotal};

    for (int i = 0; i < 4; ++i) {
        uint64_t falseRet = (totals[i] > pool.expectedLiveUnique)
                                ? (totals[i] - pool.expectedLiveUnique)
                                : 0u;
        double rate = (pool.expectedStaleUnique > 0u)
                          ? (100.0 * (double)falseRet / (double)pool.expectedStaleUnique)
                          : 0.0;
        printf("%-26s | %10" PRIu64 " | %12" PRIu64 " | %14" PRIu64 " | %11.2f%%\n",
               names[i], pool.expectedLiveUnique, totals[i], falseRet, rate);
    }

    slicePoolDestroy(&pool);
    HelixStackFrame_Destroy(&helixSt);
    CommixPreciseStack_Destroy(&commixSt);
    ImmixPreciseStack_Destroy(&immixSt);
    free(smBuf.data);
}

/* --------------------------------------------------------------------------
 * Bench 3: StackMap_Lookup Hot-Path Latency (baseline for Stage 11 PC cache)
 * -------------------------------------------------------------------------- */
static void runBench3LookupForTableSize(uint32_t tableSize) {
    Buf smBuf;
    memset(&smBuf, 0, sizeof(smBuf));
    buildStackMapTable(&smBuf, tableSize, 256u, 3u, 8u, 16u);

    StackMapIndex idx;
    memset(&idx, 0, sizeof(idx));
    int rc = StackMap_Parse(&idx, smBuf.data, smBuf.len, NULL);
    assert(rc == SM_OK);
    assert(idx.count == tableSize);

    const uint32_t hotSets[4] = {1u, 8u, 64u, 256u};
    printf("\n=== Bench 3: StackMap_Lookup Hot-Path Latency (table=%u records, %u lookups/run) ===\n",
           tableSize, B3_LOOKUPS_PER_RUN);
    printf("%-12s | %12s | %12s | %12s\n",
           "hot PCs", "med ns/lkp", "min ns/lkp", "max ns/lkp");

    for (size_t hi = 0; hi < 4u; ++hi) {
        uint32_t hotCount = hotSets[hi];
        uintptr_t hotPcs[256];
        uint64_t rng = UINT64_C(0xD1B54A32D192ED03) ^ (uint64_t)tableSize;
        for (uint32_t i = 0; i < hotCount; ++i) {
            uint32_t f = (uint32_t)(xorshift64(&rng) % tableSize);
            hotPcs[i] = (uintptr_t)(FAKE_CODE_BASE +
                                    (uint64_t)f * FAKE_FUNC_STRIDE +
                                    FAKE_SAFEPOINT_OFF);
        }

        uint32_t mask = hotCount - 1u;
        double samples[BENCH_MEASURE_RUNS];
        for (uint32_t run = 0; run < BENCH_WARMUP_RUNS + BENCH_MEASURE_RUNS; ++run) {
            uint64_t acc = 0u;
            SafepointFrameInfo info;
            uint64_t t0 = nowNs();
            for (uint32_t i = 0; i < B3_LOOKUPS_PER_RUN; ++i) {
                uintptr_t pc = hotPcs[i & mask];
                StackFrameLookupStatus st = StackMap_Lookup(pc, &info, &idx);
                acc += (uint64_t)st + (uint64_t)info.callerSpDeltaBytes;
            }
            uint64_t dt = nowNs() - t0;
            g_sink += acc;
            if (run >= BENCH_WARMUP_RUNS) {
                samples[run - BENCH_WARMUP_RUNS] =
                    (double)dt / (double)B3_LOOKUPS_PER_RUN;
            }
        }

        RunStats rs = computeStats(samples, BENCH_MEASURE_RUNS);
        printf("%-12u | %12.2f | %12.2f | %12.2f\n",
               hotCount, rs.median, rs.min, rs.max);
    }

    StackMap_Destroy(&idx);
    free(smBuf.data);
}

/* --------------------------------------------------------------------------
 * Bench 4: Park / Resume Cycle Latency
 * -------------------------------------------------------------------------- */
static void runBench4ParkResumeForSliceSize(const char *label,
                                            size_t sliceBytes) {
    uint8_t *stackBuf = NULL;
    int rc = posix_memalign((void **)&stackBuf, 64u, sliceBytes);
    assert(rc == 0 && stackBuf != NULL);
    memset(stackBuf, 0, sliceBytes);

    StackFrameSlice *slice = StackSliceDelimccOneshot_Create();
    assert(slice != NULL);

    uintptr_t topSp = (uintptr_t)stackBuf;
    uintptr_t stackBottom = topSp + (uintptr_t)sliceBytes;
    uintptr_t returnIP = (uintptr_t)(FAKE_CODE_BASE + FAKE_SAFEPOINT_OFF);
    uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
    uintptr_t outRegs[REFMAP_MAX_CSR_REGS];
    for (size_t i = 0; i < REFMAP_MAX_CSR_REGS; ++i) {
        csrSlots[i] = (uintptr_t)(0x10000000ULL + i * 64ULL);
        outRegs[i] = 0u;
    }
    const uint16_t csrMask = (uint16_t)0x3Fu; /* 6 callee-saved regs */

    /* Pre-loop sanity check outside the timed region. */
    {
        uint16_t checkMask = 0u;
        int prc = StackSliceDelimccOneshot_Park(
            slice, topSp, stackBottom, returnIP,
            csrMask, csrSlots, 0u, 0u, NULL, NULL, NULL);
        assert(prc == REFMAP_OK);
        int rrc = StackSliceDelimccOneshot_Resume(
            slice, outRegs, REFMAP_MAX_CSR_REGS, &checkMask);
        assert(rrc == REFMAP_OK);
        assert(checkMask == csrMask);
        for (size_t i = 0; i < 6u; ++i) {
            assert(outRegs[i] == csrSlots[i]);
        }
    }

    double samples[BENCH_MEASURE_RUNS];
    for (uint32_t run = 0; run < BENCH_WARMUP_RUNS + BENCH_MEASURE_RUNS; ++run) {
        uint64_t acc = 0u;
        uint64_t t0 = nowNs();
        for (uint32_t i = 0; i < B4_CYCLES_PER_RUN; ++i) {
            uint16_t outMask = 0u;
            int prc = StackSliceDelimccOneshot_Park(
                slice, topSp, stackBottom, returnIP,
                csrMask, csrSlots, 0u, 0u, NULL, NULL, NULL);
            int rrc = StackSliceDelimccOneshot_Resume(
                slice, outRegs, REFMAP_MAX_CSR_REGS, &outMask);
            acc += (uint64_t)(prc + rrc + (int)outMask + (int)outRegs[0]);
        }
        uint64_t dt = nowNs() - t0;
        g_sink += acc;
        if (run >= BENCH_WARMUP_RUNS) {
            samples[run - BENCH_WARMUP_RUNS] =
                (double)dt / (double)B4_CYCLES_PER_RUN;
        }
    }

    RunStats rs = computeStats(samples, BENCH_MEASURE_RUNS);
    printf("%-12s | %12.2f | %12.2f | %12.2f\n",
           label, rs.median, rs.min, rs.max);

    StackSliceDelimccOneshot_Destroy(slice);
    free(stackBuf);
}

static void runBench4ParkResume(void) {
    printf("\n=== Bench 4: Park + Resume Cycle Latency (%u cycles/run, 6 CSR regs) ===\n",
           B4_CYCLES_PER_RUN);
    printf("%-12s | %12s | %12s | %12s\n",
           "slice size", "med ns/op", "min ns/op", "max ns/op");
    runBench4ParkResumeForSliceSize("2KB", S2K_SLICE_BYTES);
    runBench4ParkResumeForSliceSize("8KB", S8K_SLICE_BYTES);
}

int main(void) {
    printf("stackslice_bench: warmup=%u runs, measured=%u runs (median/min/max)\n",
           BENCH_WARMUP_RUNS, BENCH_MEASURE_RUNS);

    runBench1ForSliceSize("2KB", S2K_FRAMES, S2K_FRAME_BYTES, S2K_REFS_PER_FRAME, 2u);
    runBench1ForSliceSize("8KB", S8K_FRAMES, S8K_FRAME_BYTES, S8K_REFS_PER_FRAME, 4u);

    runBench2FalseRetention();

    runBench3LookupForTableSize(1024u);
    runBench3LookupForTableSize(4096u);

    runBench4ParkResume();

    printf("\nsink=%" PRIu64 "\n", g_sink);
    return 0;
}

#endif
