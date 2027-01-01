#ifndef HELIX_VERIFY_H
#define HELIX_VERIFY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"
#include "HelixSched.h"

// =============================================================================
// Helix GC Zero-Drift Runtime Verification, Quarantine & Chaos Stress
// (Apache-2.0 Clean-Room modularization: HelixVerify.c)
// =============================================================================
// Strictly opt-in via environment variables (zero hot-path overhead when off):
//   - GC_HELIX_VERIFY=1           Full-phase STW invariant & reference verifier
//                                 (exempt from < 1.0 ms STW gate when enabled)
//   - GC_HELIX_CHECKMARK=1        Zero-extra-RAM Final-Mark shadow checkmark
//                                 verifier reusing idle `scannedBitmap`
//                                 (exempt from < 1.0 ms STW gate when enabled)
//   - GC_HELIX_HISTOGRAM=1        Opt-in per-class RTTI live heap histogram
//                                 at Old Final-Mark / Full STW
//                                 (or GC_HELIX_HISTOGRAM_TOP=N, 1..128)
//   - GC_HELIX_QUARANTINE=N       FIFO Region Quarantine Ring (0..16 regions)
//                                 poisoning freed regions with 0xDD
//   - GC_HELIX_QUARANTINE_PROT=1  Additionally arm POSIX mprotect(PROT_NONE)
//                                 while regions sit in the quarantine ring
//   - GC_HELIX_STRESS_EVAC=1      Aggressive Young/Old concurrent evacuation
//   - GC_HELIX_RACE_JITTER=1      Opt-in micro-chaos yields at concurrent race
//                                 windows (`HELIX_RACE_POINT`) for TSan/ASan
//   - GC_HELIX_NOCACHE=1          Slow-path direct-through stress mode: clamps
//                                 TLAB fast-path bumps and bypasses hotFreeMag
//   - GC_HELIX_LOCKDEP=0|1|strict Online transitive lock-order & boundary check
//                                 (active under -DGC_ASSERTIONS)
//   - GC_HELIX_SCHED_SEED=<seed>  Seeded concurrency schedule perturbation &
//                                 replay (`<hex|dec|auto>`, -DGC_ASSERTIONS)
//   - GC_HELIX_STRESS=aggressive  Chaos mode: auto-arms VERIFY + CHECKMARK +
//                                 QUARANTINE(8, PROT_NONE) + STRESS_EVAC +
//                                 RACE_JITTER, evacuates all unpinned Old
//                                 regions (liveThreshold > 1.0), and oscillates
//                                 tenuringThreshold 1 <-> 2
//   - GC_HELIX_STRESS=unique_stack Deduplicating safepoint stress mode: hashes
//                                 up to 16 call-stack frames (FNV-1a) into a
//                                 fixed zero-malloc table and triggers GC once
//                                 per unique call-stack site

typedef enum HelixVerifyPhase {
    HELIX_VERIFY_FINISH_YOUNG = 0,
    HELIX_VERIFY_FINISH_GROUP = 1,
    HELIX_VERIFY_FULL_STW = 2
} HelixVerifyPhase;

typedef enum HelixStressMode {
    HELIX_STRESS_NONE = 0,
    HELIX_STRESS_AGGRESSIVE = 1,
    HELIX_STRESS_UNIQUE_STACK = 2
} HelixStressMode;

void HelixVerify_InitFromEnv(HelixHeap *heap);
// Tear down runtime verifier tables (MUST only be called from
// `HelixHeap_Shutdown` after workers and mutators are quiesced).
void HelixVerify_Shutdown(HelixHeap *heap);
void HelixVerify_SetEnabled(HelixHeap *heap, bool enabled);
void HelixVerify_SetCheckmark(HelixHeap *heap, bool enabled);
void HelixVerify_SetHistogramTopN(HelixHeap *heap, uint32_t topN);
void HelixVerify_SetExplainRegion(HelixHeap *heap, uint32_t regionId);
void HelixVerify_MaybeExplainConfiguredRegionSTW(HelixHeap *heap,
                                                 const char *phaseName);
size_t HelixVerify_ExplainRetention(HelixHeap *heap, const void *targetAddr,
                                    size_t targetSize, char *outBuf,
                                    size_t outBufSize);
size_t HelixVerify_ExplainRegionRetention(HelixHeap *heap, uint32_t regionId,
                                          char *outBuf, size_t outBufSize);
void HelixVerify_SetQuarantine(HelixHeap *heap, uint32_t cap, bool protNone);
void HelixVerify_SetStressEvac(HelixHeap *heap, bool enabled);
void HelixVerify_SetRaceJitter(HelixHeap *heap, bool enabled);
void HelixVerify_SetNocache(HelixHeap *heap, bool enabled);
bool HelixVerify_IsNocache(const HelixHeap *heap);
uint64_t HelixVerify_GetNocacheSlowAllocs(const HelixHeap *heap);
void HelixVerify_SetStressMode(HelixHeap *heap, HelixStressMode mode);

// Capture up to `maxFrames` (clamped to 16) call-stack return addresses (mixed
// with the immediate `callerSite` from `scalanative_GC_yield` so callsites stay
// distinct even under `-fomit-frame-pointer` / MSVC) into a non-zero 64-bit
// FNV-1a fingerprint.
uint64_t HelixVerify_HashCurrentStack(uint32_t maxFrames, uintptr_t callerSite);

// Lock-free open-addressed insertion into `heap->stressUniqueTable`. Returns
// true iff `fingerprint` was newly observed (and false on repeat / disabled /
// saturated table).
bool HelixVerify_RecordStackFingerprint(HelixHeap *heap, uint64_t fingerprint);

// Cold safepoint hook for `GC_HELIX_STRESS=unique_stack`.
void HelixVerify_OnSafepointSlow(HelixHeap *heap, uintptr_t callerSite);

// Full-phase STW invariant verifier (full Region state-count conservation,
// FREE/RECLAIMING orphan & residue scan, bitmap/decay-wheel/active-pool
// consistency, post-Full-STW reclamation assertions, copier stripe quiescence,
// full specialObjects/RAW_PTR/weakSlotRegions integrity, OLD_LEAF purity, zero
// dangling CSet/inactive/forwarded refs, and Finish-Young Old->Young dirty card
// coverage). No-op when `!heap->verifyEnabled`.
void HelixVerify_CheckSTW(HelixHeap *heap, HelixVerifyPhase phase,
                          uint8_t csetTag, uint8_t pinDomainMask);

// Testable variant returning false + static string literal `*outReason` (valid
// for process lifetime; set to NULL on pass when `outReason != NULL`) instead
// of calling `abort()` when `abortOnFail == false` (used by Gate-A negative
// injection checks). Runs regardless of `heap->verifyEnabled`.
HELIX_COLD bool HelixVerify_CheckSTWEx(HelixHeap *heap, HelixVerifyPhase phase,
                                       uint8_t csetTag, uint8_t pinDomainMask,
                                       bool abortOnFail,
                                       const char **outReason);

// Independently snapshot t=0 roots (conservative stacks, registers, TLS,
// customRoots, dynamic roots) inside Init-Old-Mark STW so Final-Mark Shadow
// Checkmark verifies the exact Yuasa SATB snapshot + exact Final-Mark roots
// without false positives from uninitialized stack residue grown below
// Init-Old-Mark's SP. No-op when `!heap->checkmarkEnabled`.
void HelixVerify_CheckmarkRecordInitRootsSTW(HelixHeap *heap);

// Post-ScanOldMarkRootsSTW t=0 filter & immediate invariant check inside
// Init-Old-Mark STW: intersects pre-scan and post-scan roots (`R_pre ∩ R_post`)
// to discard transient C scratch words mutated concurrently below frozen Scala
// frames by `Unmanaged` threads executing `@blocking` FFI / `Admit` waits, and
// verifies every stable pre-TAMS `HELIX_BM_FULL` root already has
// `liveBitmap == 1`. No-op when `!heap->checkmarkEnabled`.
void HelixVerify_CheckmarkFilterPostInitRootsSTW(HelixHeap *heap);

// Zero-extra-RAM Final-Mark shadow checkmark verifier (reuses idle
// `heap->scannedBitmap` inside Final-Mark STW to verify transitive reachability
// closure: `checkmark == 1 => liveBitmap == 1 || addr >= tams`).
// No-op when `!heap->checkmarkEnabled`.
void HelixVerify_CheckmarkFinalMarkSTW(HelixHeap *heap);

// Testable variant returning false + offending object address instead of
// calling `abort()` when `abortOnFail == false` (used by unit test Gate A).
bool HelixVerify_CheckmarkFinalMarkSTWEx(HelixHeap *heap, bool abortOnFail,
                                         uintptr_t *outBadObj);

// Opt-in per-class RTTI live heap histogram printed strictly inside STW after
// marking completes. Zero hot-path overhead when `heap->histogramTopN == 0`.
void HelixVerify_PrintRttiHistogramSTW(HelixHeap *heap, const char *phaseName);

// Release cleared RECLAIMING regions either directly to `FREE` (fast path when
// `quarantineCap == 0`) or through the FIFO 0xDD/PROT_NONE quarantine ring.
void HelixVerify_ReleaseOrQuarantineBatch(HelixHeap *heap, const uint32_t *ids,
                                          uint32_t count);

// Flush all quarantined regions back to `FREE` (restoring PROT_READ|PROT_WRITE
// when armed). Must be called before OOM, Full STW, AfterForkChild, & Shutdown.
uint32_t HelixVerify_FlushQuarantine(HelixHeap *heap);

// Async-signal-safe / zero-malloc helper for `HelixHeap_AfterForkChild`:
// restores `PROT_READ | PROT_WRITE` on a recovered `HELIX_REGION_RECLAIMING`
// region if quarantine protection was ever armed in the parent process (covers
// unlocked in-flight poison/evict/flush windows at the moment of `fork()`).
void HelixVerify_EnsureRegionWritable(const HelixHeap *heap, uint32_t regionId);

// Opt-in micro-chaos race jitter slow path (cold; never on 2-inst fast paths).
void HelixVerify_RacePointSlow(HelixHeap *heap);

static inline void HELIX_RACE_POINT(HelixHeap *heap) {
    if (UNLIKELY((heap != NULL && atomic_load_explicit(&heap->raceJitterEnabled,
                                                       memory_order_relaxed)) ||
                 HelixSched_IsEnabled())) {
        HelixVerify_RacePointSlow(heap);
    }
}

static inline void HELIX_STRESS_SAFEPOINT(HelixHeap *heap,
                                          uintptr_t callerSite) {
    if (UNLIKELY(heap != NULL && atomic_load_explicit(&heap->stressMode,
                                                      memory_order_relaxed) ==
                                     (uint8_t)HELIX_STRESS_UNIQUE_STACK)) {
        HelixVerify_OnSafepointSlow(heap, callerSite);
    }
}

#endif // HELIX_VERIFY_H
