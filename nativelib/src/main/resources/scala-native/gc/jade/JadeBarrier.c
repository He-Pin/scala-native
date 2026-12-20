#if defined(SCALANATIVE_GC_JADE)

#include "JadeBarrier.h"
#include "JadeCollector.h"
#include "JadeObject.h"
#include <string.h>

// Single cache-line barrier state read by LLVM-generated fast paths.
_Alignas(JADE_CACHE_LINE_SIZE) JadeBarrierState scalanative_GC_jade_state = {0};

void JadeBarrier_Init(JadeHeap *heap) {
    scalanative_GC_jade_heap_base = heap->heapBase;
    scalanative_GC_jade_heap_size = heap->heapMaxBytes;
    scalanative_GC_jade_cset_table = heap->csetTable;
    scalanative_GC_jade_card_table = heap->cardTable;
    scalanative_GC_jade_card_table_bias =
        (uint8_t *)((uintptr_t)heap->cardTable -
                    (heap->heapBase >> JADE_CARD_SHIFT));
    scalanative_GC_jade_region_shift = (size_t)heap->regionShift;
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_jade_marking_active, 0,
        memory_order_release);
    atomic_store_explicit((_Atomic(uint8_t) *)&scalanative_GC_jade_evac_active,
                          0, memory_order_release);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_jade_weak_proc_flags,
        JADE_WEAK_PROC_NONE, memory_order_release);
}

void JadeBarrier_FlushMutatorSatb(JadeHeap *heap, MutatorThread *mutator) {
    if (mutator == NULL || mutator->satb.count == 0)
        return;
    JadeWorkQueue_PushItems(&heap->satbQueue, mutator->satb.items,
                            mutator->satb.count);
    mutator->satb.count = 0;
}

void JadeBarrier_FlushAllMutatorSatb(JadeHeap *heap) {
    JadeMutatorThreads_ForEach(thread) {
        JadeBarrier_FlushMutatorSatb(heap, thread);
    }
}

static inline void JadeBarrier_EnqueueSatbRef(JadeHeap *heap, void *ref) {
    if (ref == NULL || !JadeHeap_ContainsPtr(heap, ref))
        return;
    uintptr_t addr = (uintptr_t)ref;
    uint32_t rIdx = JadeHeap_RegionIndex(heap, addr);
    // SATB Allocate-Black: objects at or above TAMS are already live; skipping
    // them avoids reading active mutator TLAB headers/bitmaps and cuts SATB
    // queue traffic.
    if (rIdx >= JadeHeap_CommittedRegions(heap) ||
        addr >= atomic_load_explicit(&heap->regions[rIdx].tams,
                                     memory_order_acquire))
        return;
    // If the reference points to a forwarded object, record its target.
    uintptr_t h = JadeObject_LoadHeaderAcquire((Object *)ref);
    if (JadeObject_IsForwardedWord(h)) {
        ref = (void *)JadeObject_ForwardedAddr(h);
        if (!JadeHeap_ContainsPtr(heap, ref))
            return;
        uintptr_t fwdAddr = (uintptr_t)ref;
        uint32_t fwdRIdx = JadeHeap_RegionIndex(heap, fwdAddr);
        if (fwdRIdx >= JadeHeap_CommittedRegions(heap) ||
            fwdAddr >= atomic_load_explicit(&heap->regions[fwdRIdx].tams,
                                            memory_order_acquire))
            return;
    }
    MutatorThread *self = currentMutatorThread;
    if (self != NULL) {
        self->satb.items[self->satb.count++] = ref;
        if (self->satb.count >= JADE_SATB_BUFFER_CAPACITY) {
            JadeBarrier_FlushMutatorSatb(heap, self);
        }
    } else {
        JadeWorkQueue_PushItems(&heap->satbQueue, &ref, 1);
    }
}

// =============================================================================
// Loaded Value Barrier (LVB) middle-path stub & evacuation slow path
// =============================================================================
static JADE_BARRIER_SLOW_PATH NOINLINE void *
jadeLoadBarrierEvacSlow(void *ref, void *slot, uint8_t cset) {
    JadeHeap *heap = &jadeHeap;
    Object *result = (Object *)ref;
    if (cset == JADE_CSET_YOUNG &&
        UNLIKELY((atomic_load_explicit(
                      (_Atomic(uint8_t) *)&scalanative_GC_jade_weak_proc_flags,
                      memory_order_acquire) &
                  JADE_WEAK_PROC_YOUNG) != 0)) {
        // Young evacuation already completed; resolve any installed
        // forwarding pointer without initiating new evacuations during
        // concurrent Young weak processing.
        if (JadeHeap_IsValidObjectStart(heap, (const Object *)ref)) {
            result = JadeObject_ResolveForwarded((Object *)ref);
        }
    } else {
        MutatorThread *self = currentMutatorThread;
        JadeAllocBuffer *youngPlab = self ? &self->youngCopyPlab : NULL;
        JadeAllocBuffer *oldPlab = self ? &self->oldCopyPlab : NULL;
        result = JadeCollector_EvacuateObject(heap, (Object *)ref, youngPlab,
                                              oldPlab);
    }

    // Self-heal heap slot if it still points to the stale From-Space address.
    if (result != (Object *)ref && slot != NULL &&
        JadeHeap_ContainsPtr(heap, slot)) {
        uintptr_t expected = (uintptr_t)ref;
        atomic_compare_exchange_strong_explicit(
            (_Atomic(uintptr_t) *)slot, &expected, (uintptr_t)result,
            memory_order_release, memory_order_relaxed);
    }

    return (void *)result;
}

JADE_BARRIER_SLOW_PATH NOINLINE void *
scalanative_GC_jade_load_barrier(void *ref, void *slot) {
    const JadeBarrierState *st = &scalanative_GC_jade_state;
    uintptr_t off = (uintptr_t)ref - st->heapBase;
    if (LIKELY(off >= st->heapSize)) {
        return ref;
    }
    size_t regionIdx = off >> st->regionShift;
    // csetTable is mutated strictly inside STW before safepoint release, so
    // relaxed loads are sound and avoid per-call ARM64 ldaprb barriers.
    uint8_t cset = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->csetTable[regionIdx], memory_order_relaxed);
    if (LIKELY(cset == JADE_CSET_NONE)) {
        return ref;
    }
    return jadeLoadBarrierEvacSlow(ref, slot, cset);
}

JADE_BARRIER_SLOW_PATH NOINLINE void *
scalanative_GC_jade_load_barrier_fast(void *ref, void *slot) {
    const JadeBarrierState *st = &scalanative_GC_jade_state;
    if (UNLIKELY(atomic_load_explicit((_Atomic(uint8_t) *)&st->evacActive,
                                      memory_order_relaxed) != 0)) {
        uintptr_t off = (uintptr_t)ref - st->heapBase;
        if (UNLIKELY(off < st->heapSize)) {
            size_t rIdx = off >> st->regionShift;
            if (UNLIKELY(st->csetTable[rIdx] != 0)) {
                return scalanative_GC_jade_load_barrier(ref, slot);
            }
        }
    }
    return ref;
}

// =============================================================================
// SATB Pre-Write Barrier & WeakReference.get() Keep-Alive
// =============================================================================
JADE_BARRIER_SLOW_PATH NOINLINE void
scalanative_GC_jade_satb_barrier(void *slot) {
    JadeHeap *heap = &jadeHeap;
    if (slot == NULL)
        return;
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_jade_marking_active,
            memory_order_acquire) == 0) {
        return;
    }
    void *oldVal = (void *)atomic_load_explicit((_Atomic(uintptr_t) *)slot,
                                                memory_order_relaxed);
    if (oldVal != NULL && JadeHeap_ContainsPtr(heap, oldVal)) {
        uintptr_t addr = (uintptr_t)oldVal;
        uint32_t rIdx = JadeHeap_RegionIndex(heap, addr);
        if (rIdx >= JadeHeap_CommittedRegions(heap) ||
            addr >= atomic_load_explicit(&heap->regions[rIdx].tams,
                                         memory_order_acquire)) {
            return;
        }
        if (JadeHeap_IsValidObjectStart(heap, (const Object *)oldVal)) {
            JadeBarrier_EnqueueSatbRef(heap, oldVal);
        }
    }
}

JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_satb_fast(void *slot) {
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_jade_marking_active,
                     memory_order_relaxed) != 0)) {
        scalanative_GC_jade_satb_barrier(slot);
    }
}

JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_card_fast(void *slot) {
    const JadeBarrierState *st = &scalanative_GC_jade_state;
    uintptr_t off = (uintptr_t)slot - st->heapBase;
    if (LIKELY(off < st->heapSize)) {
        size_t cardIdx = off >> JADE_CARD_SHIFT;
        atomic_store_explicit((_Atomic(uint8_t) *)&st->cardTable[cardIdx], 1,
                              memory_order_relaxed);
    }
}

NOINLINE void scalanative_GC_jade_satb_keep_alive(void *ref) {
    JadeHeap *heap = &jadeHeap;
    if (ref == NULL)
        return;
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_jade_marking_active,
            memory_order_acquire) != 0) {
        JadeBarrier_EnqueueSatbRef(heap, ref);
    }
}

// =============================================================================
// Concurrent WeakReference Barriers (Paper Section 4.4)
// Prevents resurrection of unmarked/unforwarded dying referents while Young or
// Old weak reference queues are being drained concurrently outside STW.
// =============================================================================
NOINLINE void *scalanative_GC_jade_weak_ref_get(void *referentSlot) {
    if (referentSlot == NULL)
        return NULL;
    JadeHeap *heap = &jadeHeap;
    _Atomic(uintptr_t) *slot = (_Atomic(uintptr_t) *)referentSlot;
    uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
    if (val == 0 || !JadeHeap_ContainsAddr(heap, val)) {
        return (void *)val;
    }

    uint8_t wflags = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_jade_weak_proc_flags,
        memory_order_acquire);
    uint32_t rIdx = JadeHeap_RegionIndex(heap, val);

    if (UNLIKELY((wflags & JADE_WEAK_PROC_YOUNG) != 0)) {
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) == JADE_CSET_YOUNG) {
            uintptr_t h = JadeObject_LoadHeaderAcquire((Object *)val);
            if (JadeObject_IsForwardedWord(h)) {
                Object *fwd = JadeObject_ForwardedAddr(h);
                uintptr_t expected = val;
                if (atomic_compare_exchange_strong_explicit(
                        slot, &expected, (uintptr_t)fwd, memory_order_release,
                        memory_order_relaxed)) {
                    JadeBarrier_MarkCardsRange(heap, (uintptr_t)referentSlot,
                                               sizeof(uintptr_t));
                }
                val = (uintptr_t)fwd;
                if (!JadeHeap_ContainsAddr(heap, val))
                    return (void *)val;
                rIdx = JadeHeap_RegionIndex(heap, val);
            } else if (!JadeRegion_IsPinned(&heap->regions[rIdx])) {
                // Dying Young referent: clear atomically and refuse
                // resurrection.
                uintptr_t expected = val;
                if (atomic_compare_exchange_strong_explicit(
                        slot, &expected, 0, memory_order_release,
                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                }
                return NULL;
            }
        }
    }

    if (UNLIKELY((wflags & JADE_WEAK_PROC_OLD) != 0)) {
        Object *resolved = JadeObject_ResolveForwarded((Object *)val);
        if (!JadeCollector_IsObjectLiveAfterOldMark(heap, resolved)) {
            // Dying Old referent: clear atomically and refuse resurrection.
            uintptr_t expected = val;
            if (atomic_compare_exchange_strong_explicit(slot, &expected, 0,
                                                        memory_order_release,
                                                        memory_order_relaxed)) {
                atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                      memory_order_release);
            }
            return NULL;
        }
        if (resolved != (Object *)val) {
            uintptr_t expected = val;
            atomic_compare_exchange_strong_explicit(
                slot, &expected, (uintptr_t)resolved, memory_order_release,
                memory_order_relaxed);
            val = (uintptr_t)resolved;
            if (!JadeHeap_ContainsAddr(heap, val))
                return (void *)val;
            rIdx = JadeHeap_RegionIndex(heap, val);
        }
    }

    if (UNLIKELY(
            atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) != JADE_CSET_NONE)) {
        void *resolved = scalanative_GC_jade_load_barrier((void *)val, slot);
        val = (uintptr_t)resolved;
    }

    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_jade_marking_active,
                     memory_order_acquire) != 0) &&
        val != 0) {
        JadeBarrier_EnqueueSatbRef(heap, (void *)val);
    }
    return (void *)val;
}

NOINLINE bool scalanative_GC_jade_weak_ref_refers_to(void *referentSlot,
                                                     void *expectedObj) {
    if (referentSlot == NULL)
        return expectedObj == NULL;
    JadeHeap *heap = &jadeHeap;
    _Atomic(uintptr_t) *slot = (_Atomic(uintptr_t) *)referentSlot;
    uintptr_t val = atomic_load_explicit(slot, memory_order_acquire);
    if (val == 0)
        return expectedObj == NULL;
    if (!JadeHeap_ContainsAddr(heap, val))
        return (void *)val == expectedObj;

    uint8_t wflags = atomic_load_explicit(
        (_Atomic(uint8_t) *)&scalanative_GC_jade_weak_proc_flags,
        memory_order_acquire);
    uint32_t rIdx = JadeHeap_RegionIndex(heap, val);

    if (UNLIKELY((wflags & JADE_WEAK_PROC_YOUNG) != 0)) {
        if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                 memory_order_acquire) == JADE_CSET_YOUNG) {
            uintptr_t h = JadeObject_LoadHeaderAcquire((Object *)val);
            if (JadeObject_IsForwardedWord(h)) {
                val = (uintptr_t)JadeObject_ForwardedAddr(h);
                if (!JadeHeap_ContainsAddr(heap, val))
                    return (void *)val == expectedObj;
                rIdx = JadeHeap_RegionIndex(heap, val);
            } else if (!JadeRegion_IsPinned(&heap->regions[rIdx])) {
                uintptr_t expected = val;
                if (atomic_compare_exchange_strong_explicit(
                        slot, &expected, 0, memory_order_release,
                        memory_order_relaxed)) {
                    atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                          memory_order_release);
                }
                return expectedObj == NULL;
            }
        }
    }

    if (UNLIKELY((wflags & JADE_WEAK_PROC_OLD) != 0)) {
        Object *resolved = JadeObject_ResolveForwarded((Object *)val);
        if (!JadeCollector_IsObjectLiveAfterOldMark(heap, resolved)) {
            uintptr_t expected = val;
            if (atomic_compare_exchange_strong_explicit(slot, &expected, 0,
                                                        memory_order_release,
                                                        memory_order_relaxed)) {
                atomic_store_explicit(&heap->weakRefsCollectedPending, true,
                                      memory_order_release);
            }
            return expectedObj == NULL;
        }
        val = (uintptr_t)resolved;
    }

    // Resolve any forwarding pointer WITHOUT evacuating or keeping referent
    // strongly alive (JDK 16+ Reference.refersTo semantics).
    Object *cur = JadeObject_ResolveForwarded((Object *)val);
    Object *exp = expectedObj != NULL && JadeHeap_ContainsPtr(heap, expectedObj)
                      ? JadeObject_ResolveForwarded((Object *)expectedObj)
                      : (Object *)expectedObj;
    return cur == exp;
}

// =============================================================================
// Zero-Pinning Header Identity Hash Code (stored in lockWord bits 3..31)
// =============================================================================
#ifdef USES_LOCKWORD
SN_THREAD_LOCAL_DEFINE(SN_ThreadLocal, static, uint32_t, jadeHashRngState, 0);
#define jadeHashRngState SN_THREAD_LOCAL(jadeHashRngState)
#endif

NOINLINE int32_t scalanative_GC_jade_identity_hash_code(void *obj) {
    if (obj == NULL)
        return 0;
    JadeHeap *heap = &jadeHeap;
    if (!JadeHeap_ContainsPtr(heap, obj)) {
        // Static / off-heap object (e.g., .rodata String literal): never moves
        // and may reside in read-only memory, so compute address hash directly.
        uintptr_t a = (uintptr_t)obj;
        return (int32_t)(a ^ (a >> 32));
    }

    // If object resides in an active evacuation CSet, evacuate/resolve to
    // To-Space first so the identity hash installs on the canonical live copy.
    if (UNLIKELY(atomic_load_explicit(
                     (_Atomic(uint8_t) *)&scalanative_GC_jade_evac_active,
                     memory_order_acquire) != 0)) {
        uint32_t rIdx = JadeHeap_RegionIndex(heap, (uintptr_t)obj);
        if (UNLIKELY(
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire) != JADE_CSET_NONE)) {
            obj = scalanative_GC_jade_load_barrier(obj, NULL);
        }
    }

#ifdef USES_LOCKWORD
    Object *o = (Object *)obj;
    _Atomic(uint32_t) *lwSlot = (_Atomic(uint32_t) *)&o->header.lockWord;
    uint32_t lw = atomic_load_explicit(lwSlot, memory_order_acquire);
    if ((lw & 0x3U) != 0x3U) {
        uint32_t existing = lw >> 3;
        if (existing != 0U) {
            return (int32_t)existing;
        }
    }

    // Fast Marsaglia xorshift32 per-thread PRNG producing a 29-bit non-zero
    // identity hash without pinning the object or its region.
    uint32_t x = jadeHashRngState;
    if (UNLIKELY(x == 0U)) {
        uintptr_t seed = (uintptr_t)obj ^ (uintptr_t)&x;
        x = (uint32_t)(seed ^ (seed >> 32)) | 1U;
    }
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    jadeHashRngState = x;
    uint32_t h = x & 0x1FFFFFFFU;
    if (UNLIKELY(h == 0U))
        h = 1U;

    for (;;) {
        uintptr_t hdr = JadeObject_LoadHeaderAcquire(o);
        if (UNLIKELY(JadeObject_IsForwardedWord(hdr))) {
            o = JadeObject_ResolveForwarded(o);
            lwSlot = (_Atomic(uint32_t) *)&o->header.lockWord;
            continue;
        }
        lw = atomic_load_explicit(lwSlot, memory_order_acquire);
        if (UNLIKELY((lw & 0x3U) == 0x3U)) {
            o = JadeObject_ResolveForwarded(o);
            lwSlot = (_Atomic(uint32_t) *)&o->header.lockWord;
            continue;
        }
        uint32_t existing = lw >> 3;
        if (existing != 0U) {
            return (int32_t)existing;
        }
        uint32_t desired = (lw & LOCK_WORD_STATE_MASK) | (h << 3);
        if (atomic_compare_exchange_weak_explicit(lwSlot, &lw, desired,
                                                  memory_order_acq_rel,
                                                  memory_order_acquire)) {
            return (int32_t)h;
        }
    }
#else
    scalanative_GC_jade_pin(obj);
    uintptr_t a = (uintptr_t)obj;
    return (int32_t)(a ^ (a >> 32));
#endif
}

// =============================================================================
// Object & Region Pinning (for identityHashCode, Array.at, Monitor, FFI, etc.)
// =============================================================================
JADE_BARRIER_SLOW_PATH NOINLINE void scalanative_GC_jade_pin(void *obj) {
    JadeHeap *heap = &jadeHeap;
    if (obj == NULL || !JadeHeap_ContainsPtr(heap, obj)) {
        return;
    }
    // Resolve if already forwarded (defensive: callers normally hold To-Space
    // ref).
    Object *target = JadeHeap_FindObjectContaining(heap, (uintptr_t)obj);
    if (target == NULL) {
        return;
    }
    uint32_t rIdx = JadeHeap_RegionIndex(heap, (uintptr_t)target);
    bool wasInCSet =
        atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                             memory_order_acquire) != JADE_CSET_NONE;
    if (wasInCSet) {
        // Object's region is currently being evacuated; pin cannot safely keep
        // a CSet address if already copied, so follow forwarding first.
        target = JadeObject_ResolveForwarded(target);
        rIdx = JadeHeap_RegionIndex(heap, (uintptr_t)target);
    }
    size_t granule = JadeHeap_GranuleIndex(heap, (uintptr_t)target);
    if (JadeBitmap_SetAtomic(&heap->pinBitmap, granule)) {
        JadeRegion_AddPermanentPin(&heap->regions[rIdx]);
    }
    // Re-check forwarding in case a GC worker copied `target` after we checked
    // `ResolveForwarded` and before `pinBitmap` became visible.
    if (wasInCSet) {
        Object *fwd = JadeObject_ResolveForwarded(target);
        if (fwd != target && JadeHeap_ContainsPtr(heap, fwd)) {
            uint32_t fwdIdx = JadeHeap_RegionIndex(heap, (uintptr_t)fwd);
            size_t fwdGranule = JadeHeap_GranuleIndex(heap, (uintptr_t)fwd);
            if (JadeBitmap_SetAtomic(&heap->pinBitmap, fwdGranule)) {
                JadeRegion_AddPermanentPin(&heap->regions[fwdIdx]);
            }
        }
    }
}

// =============================================================================
// Barrier-aware Reference Array Copy & Object Clone
// =============================================================================
static NOINLINE void jadeArraycopyRefsSlow(JadeHeap *heap, void *dst, void *src,
                                           size_t count, bool evacActive,
                                           bool marking) {
    _Atomic(uintptr_t) *dstSlots = (_Atomic(uintptr_t) *)dst;
    _Atomic(uintptr_t) *srcSlots = (_Atomic(uintptr_t) *)src;

    // Handle overlapping ranges identically to memmove.
    if ((uintptr_t)dst < (uintptr_t)src) {
        for (size_t i = 0; i < count; i++) {
            void *val = (void *)atomic_load_explicit(&srcSlots[i],
                                                     memory_order_relaxed);
            if (evacActive && val != NULL && JadeHeap_ContainsPtr(heap, val)) {
                val =
                    scalanative_GC_jade_load_barrier(val, (void *)&srcSlots[i]);
            }
            if (marking) {
                scalanative_GC_jade_satb_barrier((void *)&dstSlots[i]);
            }
            atomic_store_explicit(&dstSlots[i], (uintptr_t)val,
                                  memory_order_relaxed);
        }
    } else {
        for (size_t i = count; i > 0; i--) {
            size_t idx = i - 1;
            void *val = (void *)atomic_load_explicit(&srcSlots[idx],
                                                     memory_order_relaxed);
            if (evacActive && val != NULL && JadeHeap_ContainsPtr(heap, val)) {
                val = scalanative_GC_jade_load_barrier(val,
                                                       (void *)&srcSlots[idx]);
            }
            if (marking) {
                scalanative_GC_jade_satb_barrier((void *)&dstSlots[idx]);
            }
            atomic_store_explicit(&dstSlots[idx], (uintptr_t)val,
                                  memory_order_relaxed);
        }
    }

    JadeBarrier_MarkCardsRange(heap, (uintptr_t)dst, count * sizeof(uintptr_t));
}

static JADE_BARRIER_SLOW_PATH NOINLINE void
jadeArraycopyRefsLarge(void *dst, void *src, size_t count) {
    memmove(dst, src, count * sizeof(uintptr_t));
    JadeBarrier_MarkCardsRange(&jadeHeap, (uintptr_t)dst,
                               count * sizeof(uintptr_t));
}

JADE_BARRIER_SLOW_PATH NOINLINE void
JadeBarrier_CopyRefsFreshSlow(void *dst, void *src, size_t count,
                              uint8_t evacActive) {
    if (UNLIKELY(evacActive != 0)) {
        // Fresh dst is zeroed & >= TAMS (never needs SATB); only evacuate CSet
        // pointers from src and mark destination cards if dst is humongous.
        jadeArraycopyRefsSlow(&jadeHeap, dst, src, count, true, false);
        return;
    }
    memcpy(dst, src, count * sizeof(uintptr_t));
    JadeBarrier_MarkCardsRange(&jadeHeap, (uintptr_t)dst,
                               count * sizeof(uintptr_t));
}

void scalanative_GC_jade_arraycopy_refs(void *dst, void *src, size_t count) {
    if (count == 0 || dst == src)
        return;
    const JadeBarrierState *st = &scalanative_GC_jade_state;
    // evacActive & markingActive are armed strictly inside STW before safepoint
    // release, so relaxed loads avoid per-call ARM64 ldaprb barriers.
    uint8_t evacActive = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->evacActive, memory_order_relaxed);
    uint8_t marking = atomic_load_explicit(
        (_Atomic(uint8_t) *)&st->markingActive, memory_order_relaxed);

    // Fast path: when neither evacuation nor SATB marking is active, no
    // safepoint can occur inside this C helper; copy small arrays inline using
    // only the hot barrier-state cache line and defer larger copies to the
    // cold preserve_most SIMD memmove helper.
    if (LIKELY((evacActive | marking) == 0)) {
        if (LIKELY(count <= 8)) {
            uintptr_t *d = (uintptr_t *)dst;
            const uintptr_t *s = (const uintptr_t *)src;
            if (LIKELY(d < s || d >= s + count)) {
                size_t i = 0;
#if defined(__clang__)
#pragma clang loop unroll(disable) vectorize(disable)
#endif
                do {
                    d[i] = s[i];
                    i++;
                } while (i < count);
            } else {
                size_t i = count;
#if defined(__clang__)
#pragma clang loop unroll(disable) vectorize(disable)
#endif
                do {
                    i--;
                    d[i] = s[i];
                } while (i > 0);
            }
            uintptr_t startAddr = (uintptr_t)dst;
            uintptr_t off = startAddr - st->heapBase;
            if (LIKELY(off < st->heapSize)) {
                uint8_t *bias = st->cardTableBias;
                size_t startCard = startAddr >> JADE_CARD_SHIFT;
                uintptr_t endAddr = startAddr + count * sizeof(uintptr_t) - 1;
                size_t endCard = endAddr >> JADE_CARD_SHIFT;
                atomic_store_explicit((_Atomic(uint8_t) *)&bias[startCard], 1,
                                      memory_order_relaxed);
                if (UNLIKELY(endCard != startCard &&
                             (endAddr - st->heapBase) < st->heapSize)) {
                    atomic_store_explicit((_Atomic(uint8_t) *)&bias[endCard], 1,
                                          memory_order_relaxed);
                }
            }
            return;
        }
        jadeArraycopyRefsLarge(dst, src, count);
        return;
    }

    jadeArraycopyRefsSlow(&jadeHeap, dst, src, count, evacActive != 0,
                          marking != 0);
}

NOINLINE void scalanative_GC_jade_clone_barrier(void *dst, void *src,
                                                size_t size) {
    (void)src;
    JadeHeap *heap = &jadeHeap;
    if (dst == NULL || !JadeHeap_ContainsPtr(heap, dst))
        return;

    // Fast path: when no evacuation CSet is active, the raw memcpy cannot have
    // copied any From-Space pointers; only dirty the destination cards.
    if (LIKELY(atomic_load_explicit(
                   (_Atomic(uint8_t) *)&scalanative_GC_jade_evac_active,
                   memory_order_relaxed) == 0)) {
        JadeBarrier_MarkCardsRange(heap, (uintptr_t)dst, size);
        return;
    }

    Object *obj = (Object *)dst;
    Rtti *rtti = JadeObject_SafeRtti(obj);

    // Fix any stale CSet references that were copied by raw memcpy into dst.
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        if (Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_REFERENCES) {
            ArrayHeader *ah = (ArrayHeader *)obj;
            _Atomic(uintptr_t) *elems = (_Atomic(uintptr_t) *)(ah + 1);
            for (int32_t i = 0; i < ah->length; i++) {
                void *val = (void *)atomic_load_explicit(&elems[i],
                                                         memory_order_relaxed);
                if (val != NULL && JadeHeap_ContainsPtr(heap, val)) {
                    void *resolved = scalanative_GC_jade_load_barrier(
                        val, (void *)&elems[i]);
                    if (resolved != val) {
                        atomic_store_explicit(&elems[i], (uintptr_t)resolved,
                                              memory_order_relaxed);
                    }
                }
            }
        }
    } else {
        int32_t *offsets = rtti->refFieldOffsets;
        for (int i = 0; offsets[i] != LAST_FIELD_OFFSET; i++) {
            _Atomic(uintptr_t) *field =
                (_Atomic(uintptr_t) *)((uint8_t *)obj + offsets[i]);
            void *val =
                (void *)atomic_load_explicit(field, memory_order_relaxed);
            if (val != NULL && JadeHeap_ContainsPtr(heap, val)) {
                void *resolved =
                    scalanative_GC_jade_load_barrier(val, (void *)field);
                if (resolved != val) {
                    atomic_store_explicit(field, (uintptr_t)resolved,
                                          memory_order_relaxed);
                }
            }
        }
    }

    JadeBarrier_MarkCardsRange(heap, (uintptr_t)dst, size);
}

// =============================================================================
// Atomic CAS Wrapper (prevents spurious CAS failures against stale CSet refs)
// =============================================================================
static memory_order decodeMemoryOrder(int order) {
    if (order < 0)
        return memory_order_seq_cst;
    return (memory_order)order;
}

static memory_order sanitizeFailOrder(memory_order order) {
    if (order == memory_order_release)
        return memory_order_relaxed;
    if (order == memory_order_acq_rel)
        return memory_order_acquire;
    return order;
}

NOINLINE bool scalanative_GC_jade_atomic_cas_intptr(void *slot,
                                                    intptr_t *expectedPtr,
                                                    intptr_t desired,
                                                    int succOrder,
                                                    int failOrder, bool weak) {
    JadeHeap *heap = &jadeHeap;
    _Atomic(intptr_t) *atm = (_Atomic(intptr_t) *)slot;
    memory_order onSucc = decodeMemoryOrder(succOrder);
    memory_order onFail = sanitizeFailOrder(decodeMemoryOrder(failOrder));

    // SATB pre-write: preserve whatever was previously stored in slot.
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_jade_marking_active,
            memory_order_acquire) != 0) {
        scalanative_GC_jade_satb_barrier(slot);
    }

    intptr_t origExpected = *expectedPtr;
    for (;;) {
        intptr_t curExpected = origExpected;
        bool ok = weak ? atomic_compare_exchange_weak_explicit(
                             atm, &curExpected, desired, onSucc, onFail)
                       : atomic_compare_exchange_strong_explicit(
                             atm, &curExpected, desired, onSucc, onFail);
        if (ok) {
            if (desired != 0) {
                JadeBarrier_MarkCardsRange(heap, (uintptr_t)slot,
                                           sizeof(intptr_t));
            }
            return true;
        }

        // Check if CAS failed only because `*atm` held a stale From-Space ref
        // whose To-Space copy equals `origExpected`.
        void *witness = (void *)(uintptr_t)curExpected;
        if (UNLIKELY(atomic_load_explicit(
                         (_Atomic(uint8_t) *)&scalanative_GC_jade_evac_active,
                         memory_order_acquire) != 0) &&
            witness != NULL && JadeHeap_ContainsPtr(heap, witness)) {
            uint32_t rIdx = JadeHeap_RegionIndex(heap, (uintptr_t)witness);
            if (atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rIdx],
                                     memory_order_acquire) != JADE_CSET_NONE) {
                void *resolved =
                    scalanative_GC_jade_load_barrier(witness, slot);
                if ((intptr_t)(uintptr_t)resolved == origExpected) {
                    // Self-heal succeeded or resolved to origExpected: retry
                    // CAS!
                    continue;
                }
                *expectedPtr = (intptr_t)(uintptr_t)resolved;
                return false;
            }
        }

        *expectedPtr = curExpected;
        return false;
    }
}

#endif // SCALANATIVE_GC_JADE
