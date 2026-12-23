#ifndef HELIX_VERIFY_H
#define HELIX_VERIFY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixHeap.h"

// =============================================================================
// Helix GC Zero-Drift Runtime Verification, Quarantine & Chaos Stress
// (Apache-2.0 Clean-Room modularization: HelixVerify.c)
// =============================================================================
// Strictly opt-in via environment variables (zero hot-path overhead when off):
//   - GC_HELIX_VERIFY=1           Full-phase STW invariant & reference verifier
//                                 (exempt from < 1.0 ms STW gate when enabled)
//   - GC_HELIX_QUARANTINE=N       FIFO Region Quarantine Ring (0..16 regions)
//                                 poisoning freed regions with 0xDD
//   - GC_HELIX_QUARANTINE_PROT=1  Additionally arm POSIX mprotect(PROT_NONE)
//                                 while regions sit in the quarantine ring
//   - GC_HELIX_STRESS_EVAC=1      Aggressive Young/Old concurrent evacuation
//   - GC_HELIX_RACE_JITTER=1      Opt-in micro-chaos yields at concurrent race
//                                 windows (`HELIX_RACE_POINT`) for TSan/ASan

typedef enum HelixVerifyPhase {
    HELIX_VERIFY_FINISH_YOUNG = 0,
    HELIX_VERIFY_FINISH_GROUP = 1,
    HELIX_VERIFY_FULL_STW = 2
} HelixVerifyPhase;

void HelixVerify_InitFromEnv(HelixHeap *heap);
void HelixVerify_SetEnabled(HelixHeap *heap, bool enabled);
void HelixVerify_SetQuarantine(HelixHeap *heap, uint32_t cap, bool protNone);
void HelixVerify_SetStressEvac(HelixHeap *heap, bool enabled);
void HelixVerify_SetRaceJitter(HelixHeap *heap, bool enabled);

// Full-phase STW invariant verifier (free-bitmap conservation, copier stripe
// quiescence, specialOldPrefix generational invariant, OLD_LEAF pointer-free
// invariant, zero dangling CSet/inactive/forwarded refs, and Finish-Young
// Old->Young dirty card coverage). No-op when `!heap->verifyEnabled`.
void HelixVerify_CheckSTW(HelixHeap *heap, HelixVerifyPhase phase,
                          uint8_t csetTag, uint8_t pinDomainMask);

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
    if (UNLIKELY(heap != NULL && atomic_load_explicit(&heap->raceJitterEnabled,
                                                      memory_order_relaxed))) {
        HelixVerify_RacePointSlow(heap);
    }
}

#endif // HELIX_VERIFY_H
