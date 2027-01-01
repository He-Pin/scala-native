#ifndef HELIX_OBJECT_H
#define HELIX_OBJECT_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "objectHeader.h"
#include "HelixConstants.h"
#include "HelixSyncPrimitives.h"

#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
_Static_assert(sizeof(ObjectHeader) == sizeof(uintptr_t),
               "Compact ObjectHeader must fit in a single pointer-sized word");
#endif
#ifndef __CPROVER__
_Static_assert(offsetof(Object, fields) == sizeof(ObjectHeader),
               "Object.fields must immediately follow ObjectHeader");
#endif
_Static_assert(
    (((uint32_t)RTTI_FLAG_HAS_INLINE_REF_MAP |
      (uint32_t)RTTI_INLINE_REF_SLOT_MASK) &
     0xFFFF03FFU) == 0U,
    "Inline RTTI ref-slot bitmap must stay strictly within bits 10..15");
_Static_assert(
    HELIX_FORWARDING_TAG == (uintptr_t)0x3U,
    "Forwarding tag 0b11 must stay distinct from LockWord tags 00/01/10");

// Ephemeral evacuation-handoff sentinel placed in To-Space
// `copy->header.lockWord` under `USES_SEPARATE_LOCKWORD` strictly BEFORE
// `TryInstallForwarding` publishes `copy`, and overwritten with `release`
// ordering immediately after `seq_cst` `exchange(&obj->header.lockWord,
// HELIX_FORWARDING_TAG)` seals From-Space `obj`. Carries `(lw & 0x3U) == 0x3U`
// so fast-path hash readers automatically fall through to slow-path
// resolution while remaining distinct from `HELIX_FORWARDING_TAG` (`0x3U`).
#define HELIX_LOCKWORD_EVAC_SYNC ((uint32_t)0x7U)
_Static_assert(
    (HELIX_LOCKWORD_EVAC_SYNC & (uint32_t)HELIX_FORWARDING_TAG) ==
            (uint32_t)HELIX_FORWARDING_TAG &&
        HELIX_LOCKWORD_EVAC_SYNC != (uint32_t)HELIX_FORWARDING_TAG,
    "HELIX_LOCKWORD_EVAC_SYNC must carry tag 0b11 and differ from 0x3U");

// Atomic access to the first word of an ObjectHeader.
// On 64-bit targets sizeof(uintptr_t) == 8, covering both lockWord+classRef
// (compact header) and rtti* (non-compact header).
static inline uintptr_t HelixObject_LoadHeaderAcquire(const Object *obj) {
    return atomic_load_explicit((_Atomic(uintptr_t) *)&obj->header,
                                memory_order_acquire);
}

static inline uintptr_t HelixObject_LoadHeaderRelaxed(const Object *obj) {
    return atomic_load_explicit((_Atomic(uintptr_t) *)&obj->header,
                                memory_order_relaxed);
}

static inline void HelixObject_StoreHeaderRelaxed(Object *obj,
                                                  uintptr_t headerWord) {
    atomic_store_explicit((_Atomic(uintptr_t) *)&obj->header, headerWord,
                          memory_order_relaxed);
}

// Clear any `ObjectHeader` tail word not written by `Object_SetRtti` when an
// allocator claims recycled memory without pre-zeroing `ObjectHeader` (such as
// `HelixHeap_CopyOfPrimSlow`'s direct-Young prefix-skip path under
// `USES_SEPARATE_LOCKWORD`).
static inline void HelixObject_ClearUnzeroedHeaderTail(Object *obj) {
#ifdef USES_SEPARATE_LOCKWORD
#ifdef __CPROVER__
    obj->header.lockWord = 0U;
#else
    _Static_assert(sizeof(ObjectHeader) - offsetof(ObjectHeader, lockWord) ==
                       sizeof(word_t),
                   "Separate lockWord tail must occupy exactly one word");
    word_t zeroWord = 0U;
    __builtin_memcpy((char *)&obj->header + offsetof(ObjectHeader, lockWord),
                     &zeroWord, sizeof(zeroWord));
#endif
#else
    (void)obj;
#endif
}

static inline bool HelixObject_IsForwardedWord(uintptr_t headerWord) {
    return (headerWord & HELIX_FORWARDING_TAG) == HELIX_FORWARDING_TAG;
}

static inline Object *HelixObject_ForwardedAddr(uintptr_t headerWord) {
    return (Object *)(headerWord & HELIX_FORWARDING_MASK);
}

static inline uintptr_t HelixObject_MakeForwardingWord(Object *newAddr) {
    return ((uintptr_t)newAddr) | HELIX_FORWARDING_TAG;
}

static inline bool HelixObject_TryInstallForwarding(Object *oldObj,
                                                    uintptr_t *expectedHeader,
                                                    Object *newCopy) {
    uintptr_t fwd = HelixObject_MakeForwardingWord(newCopy);
    return atomic_compare_exchange_strong_explicit(
        (_Atomic(uintptr_t) *)&oldObj->header, expectedHeader, fwd,
        memory_order_acq_rel, memory_order_acquire);
}

#if defined(USES_COMPACT_CLASS_REF) && (UINTPTR_MAX != UINT64_MAX)
#error "USES_COMPACT_CLASS_REF is only supported on 64-bit targets"
#endif

// Decode Rtti* from a previously loaded non-forwarded header word.
// Safe even if another thread concurrently overwrites oldObj->header with a
// forwarding pointer right after we loaded headerWord.
static inline Rtti *HelixObject_RttiFromHeader(uintptr_t headerWord) {
#ifdef USES_COMPACT_CLASS_REF
    // On 64-bit little-endian, classRef sits in the upper 32 bits.
    int32_t classRef = (int32_t)(uint32_t)(headerWord >> 32);
    return (Rtti *)(__scalanative_class_base + classRef);
#else
    return (Rtti *)headerWord;
#endif
}

// Compute aligned object size using the locally captured non-forwarded header.
// For arrays, length and stride live after ObjectHeader and are immutable
// during evacuation because From-Space objects are read-only once in CSet.
static inline size_t HelixObject_SizeFromHeader(const Object *obj,
                                                uintptr_t headerWord) {
    Rtti *rtti = HelixObject_RttiFromHeader(headerWord);
    size_t rawSize;
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY)) {
        const ArrayHeader *arrayHeader = (const ArrayHeader *)obj;
        rawSize = sizeof(ArrayHeader) +
                  (size_t)arrayHeader->length * Array_Stride(arrayHeader);
    } else {
        rawSize = (size_t)rtti->size;
    }
    if (rawSize < sizeof(ObjectHeader)) {
        rawSize = sizeof(ObjectHeader);
    }
    return Helix_AlignUp(rawSize, HELIX_ALLOC_ALIGNMENT);
}

// Follow forwarding pointer if forwarded; returns obj unchanged otherwise.
static inline Object *HelixObject_ResolveForwarded(Object *obj) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (HelixObject_IsForwardedWord(h)) {
        return HelixObject_ForwardedAddr(h);
    }
    return obj;
}

// Single-variable Modification-Order linearization between concurrent
// `scalanative_GC_helix_pin` (after publishing `PIN_BITMAP_DIRTY` and
// `pinBitmap[srcGranule]`) and `HelixObject_TryInstallForwarding`:
//   - Either this `acq_rel` CAS precedes `TryInstallForwarding` in
//     `obj->header`'s modification order (forcing the worker's `acq_rel`
//     forwarding CAS to synchronize-with our `pinBitmap` stores via C11/RC11
//     release sequences with zero extra fences on the worker copy fast path),
//   - Or `TryInstallForwarding` precedes this CAS, which immediately observes
//     the forwarded header word and returns the To-Space copy so the caller
//     propagates the permanent pin directly.
static inline Object *HelixObject_SynchronizePinHeader(Object *obj) {
    _Atomic(uintptr_t) *hdrSlot = (_Atomic(uintptr_t) *)&obj->header;
    uintptr_t h = atomic_load_explicit(hdrSlot, memory_order_acquire);
    for (;;) {
        if (HelixObject_IsForwardedWord(h)) {
            return HelixObject_ForwardedAddr(h);
        }
        if (atomic_compare_exchange_weak_explicit(
                hdrSlot, &h, h, memory_order_acq_rel, memory_order_acquire)) {
            return obj;
        }
    }
}

// Debug check under -DGC_ASSERTIONS (PR #5707): verify that the lock words of
// a non-forwarded object and its class RTTI hold valid 3-bit lock states
// (bits 3..31 may hold a 29-bit Helix identity hash code).
static inline void HelixObject_AssertLockWords(const Object *obj,
                                               uintptr_t headerWord) {
#if defined(USES_LOCKWORD) && defined(GC_ASSERTIONS)
#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
    uint32_t objectLock = (uint32_t)headerWord;
#else
    uint32_t objectLock =
        __atomic_load_n(&obj->header.lockWord, __ATOMIC_ACQUIRE);
#ifdef USES_SEPARATE_LOCKWORD
    uint32_t syncSpins = 0U;
    while (UNLIKELY(objectLock == HELIX_LOCKWORD_EVAC_SYNC)) {
        if (++syncSpins < 256U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
        objectLock = __atomic_load_n(&obj->header.lockWord, __ATOMIC_ACQUIRE);
    }
#endif
#endif
    const Rtti *rtti = HelixObject_RttiFromHeader(headerWord);
    uint32_t classLock = Object_LockWord((const Object *)rtti);
    uint32_t oLow = objectLock & LOCK_WORD_STATE_MASK;
    uint32_t cLow = classLock & LOCK_WORD_STATE_MASK;
    bool badObj =
        (oLow & 0x3U) == 0x3U || ((oLow & 0x4U) != 0U && (oLow & 0x3U) != 0x1U);
#ifdef USES_SEPARATE_LOCKWORD
    // Under separate-lockWord builds, `evacuateObjectCore` installs the
    // forwarding pointer in `obj->header` (`acq_rel`) and then seals
    // `obj->header.lockWord` to `HELIX_FORWARDING_TAG` (`seq_cst`). A
    // concurrent observer that loaded `headerWord` before forwarding may read
    // that seal here; acquire-rechecking `obj->header` proves `obj` is now
    // legitimately forwarded (whereas a corrupted 0x3 on a live object still
    // aborts).
    if (UNLIKELY(
            badObj && objectLock == (uint32_t)HELIX_FORWARDING_TAG &&
            HelixObject_IsForwardedWord(HelixObject_LoadHeaderAcquire(obj)))) {
        badObj = false;
    }
#endif
    bool badCls =
        (cLow & 0x3U) == 0x3U || ((cLow & 0x4U) != 0U && (cLow & 0x3U) != 0x1U);
    if (badObj || badCls) {
        fprintf(stderr,
                "Fatal error: lock word of object %p or of its class holds "
                "invalid lock state: 0x%08x, 0x%08x\n",
                (void *)obj, objectLock, classLock);
        abort();
    }
#else
    (void)obj;
    (void)headerWord;
#endif
}

// Atomically decode Rtti* even if `obj` is concurrently forwarded under
// Compact Object Headers (where non-atomic Object_Rtti() would observe
// forwarding bits in lockWord/reserved and abort ObjectHeader_CheckReserved).
static inline Rtti *HelixObject_SafeRtti(const Object *obj) {
    const Object *target = obj;
    uintptr_t h = HelixObject_LoadHeaderAcquire(target);
    for (int hop = 0; hop < 2 && UNLIKELY(HelixObject_IsForwardedWord(h));
         hop++) {
        target = HelixObject_ForwardedAddr(h);
        h = HelixObject_LoadHeaderAcquire(target);
    }
    assert(!HelixObject_IsForwardedWord(h));
    HelixObject_AssertLockWords(target, h);
    return HelixObject_RttiFromHeader(h);
}

static inline int32_t HelixObject_SafeReferenceKind(const Object *obj) {
    return Rtti_ReferenceKind(HelixObject_SafeRtti(obj));
}

// Direct referent slot pointer without invoking non-atomic Object_Rtti()
// assert. Respects sizeof(ObjectHeader) automatically across Compact (8B) and
// 16B headers, and holds `HelixAtomicRef_t` (32-bit compressed ref when
// SCALANATIVE_HELIX_COMPRESSED_REFS is enabled, 64-bit pointer otherwise).
static inline void *HelixObject_ReferentSlot(Object *obj) {
    return (void *)&((ReferenceObject *)obj)->referent;
}

// Check if object must never be evacuated based on its RTTI alone.
// BlobArrays hold conservative raw byte slices that native/runtime code may
// index directly; SuspendedStacks (RTTI_FLAG_HAS_OBJECT_TRACER) can safely move
// because delimcc_oneshot.c never stores a C pointer back to the owner object
// and specialObjects is updated at STW before CSet reclamation.
static inline bool HelixObject_IsIntrinsicPinned(const Rtti *rtti) {
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY) &&
        Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
        return true; // BlobArray holds conservative raw bytes
    }
    return false;
}

// True iff `rtti` is a primitive array (byte[]/char[]/int[]/long[]/etc.) that
// holds zero managed references or conservative pointers. Evaluated in one
// bitmask test on already-loaded `rtti->rt.flags` with zero pointer chases.
static inline bool HelixObject_IsPointerFreeArray(const Rtti *rtti) {
    return (rtti->rt.flags & (RTTI_FLAG_IS_ARRAY | RTTI_ARRAY_SCAN_MASK)) ==
           RTTI_FLAG_IS_ARRAY;
}

// True iff `flags` encodes a valid register-inline 5-slot strong-reference
// bitmap (non-interface, non-array, non-conservative class with bit 10 set).
static inline bool HelixRtti_HasInlineRefMap(int32_t flags) {
    const int32_t guardMask = RTTI_FLAG_IS_INTERFACE | RTTI_FLAG_IS_ARRAY |
                              RTTI_FLAG_HAS_CONSERVATIVE_FIELDS |
                              RTTI_FLAG_HAS_INLINE_REF_MAP;
    return (flags & guardMask) == RTTI_FLAG_HAS_INLINE_REF_MAP;
}

// Extract the 5-bit strong-reference slot mask from `flags` (bit k -> byte
// offset `sizeof(ObjectHeader) + k * sizeof(HelixRef_t)` for k in [0..4]).
static inline uint32_t HelixRtti_InlineRefSlotMask(int32_t flags) {
    return ((uint32_t)flags >> RTTI_INLINE_REF_SLOT_SHIFT) & 0x1FU;
}

// True iff `rtti` holds zero managed references, zero conservative raw pointer
// fields, zero Weak/Soft/Phantom referent, and zero ObjectTracer hook. Covers
// both primitive arrays and pure-value classes (boxed primitives, UUID,
// pure-value case classes, primitive-only closures).
static inline bool HelixObject_IsPointerFree(const Rtti *rtti) {
    int32_t flags = rtti->rt.flags;
    if (flags & RTTI_FLAG_IS_ARRAY) {
        return (flags & RTTI_ARRAY_SCAN_MASK) == RTTI_ARRAY_SCAN_NONE;
    }
    if ((flags & (RTTI_REFERENCE_KIND_MASK | RTTI_FLAG_HAS_OBJECT_TRACER |
                  RTTI_FLAG_HAS_CONSERVATIVE_FIELDS)) != 0) {
        return false;
    }
    if (LIKELY(HelixRtti_HasInlineRefMap(flags))) {
        return HelixRtti_InlineRefSlotMask(flags) == 0U;
    }
    const int32_t *offsets = rtti->refFieldOffsets;
    return offsets != NULL && offsets[0] == LAST_FIELD_OFFSET &&
           offsets[1] == LAST_FIELD_OFFSET;
}

// True iff `rtti` is a non-array class carrying conservative raw-pointer fields
// in `refFieldOffsets` second section (e.g. boxed
// `scala.scalanative.unsafe.Ptr` holding interior pointers into managed
// arrays/objects). Fast path checks compile-time
// `RTTI_FLAG_HAS_CONSERVATIVE_FIELDS` and `RTTI_FLAG_HAS_INLINE_REF_MAP`;
// fallback inspects `refFieldOffsets` section 2 so hand-constructed C test
// RTTIs also work.
static inline bool HelixObject_HasRawPtrFields(const Rtti *rtti) {
    int32_t flags = rtti->rt.flags;
    if ((flags & (RTTI_FLAG_IS_ARRAY | RTTI_FLAG_IS_INTERFACE)) != 0) {
        return false;
    }
    if (UNLIKELY((flags & RTTI_FLAG_HAS_CONSERVATIVE_FIELDS) != 0)) {
        return true;
    }
    if (LIKELY(HelixRtti_HasInlineRefMap(flags))) {
        return false;
    }
    const int32_t *offsets = rtti->refFieldOffsets;
    if (offsets == NULL) {
        return false;
    }
    int i = 0;
    while (offsets[i] != LAST_FIELD_OFFSET) {
        i++;
    }
    return offsets[i + 1] != LAST_FIELD_OFFSET;
}

// True iff `rtti` is a non-array, non-interface class with conservative
// raw-pointer fields (bit 9 set, bit 10 clear) whose conservative raw-pointer
// fields are all compiler-proven `final` (immutable after construction).
static inline bool HelixObject_HasImmutableRawPtrFields(const Rtti *rtti) {
    const int32_t mask = RTTI_FLAG_IS_ARRAY | RTTI_FLAG_IS_INTERFACE |
                         RTTI_FLAG_HAS_INLINE_REF_MAP |
                         RTTI_FLAG_HAS_CONSERVATIVE_FIELDS |
                         RTTI_FLAG_IMMUTABLE_RAW_PTR_FIELDS;
    const int32_t expected =
        RTTI_FLAG_HAS_CONSERVATIVE_FIELDS | RTTI_FLAG_IMMUTABLE_RAW_PTR_FIELDS;
    return (rtti->rt.flags & mask) == expected;
}

// True iff `rtti` is a non-array, non-interface class with conservative
// raw-pointer fields (bit 9 set, bit 10 clear), zero strong reference fields,
// and a single conservative raw-pointer field at `sizeof(ObjectHeader)`
// (`obj->fields[0]`), allowing O(1) L1 reads without chasing `refFieldOffsets`.
static inline bool HelixObject_HasSingleRawPtrAt0(const Rtti *rtti) {
    const int32_t mask = RTTI_FLAG_IS_ARRAY | RTTI_FLAG_IS_INTERFACE |
                         RTTI_FLAG_HAS_INLINE_REF_MAP |
                         RTTI_FLAG_HAS_CONSERVATIVE_FIELDS |
                         RTTI_FLAG_SINGLE_RAW_PTR_AT_0;
    const int32_t expected =
        RTTI_FLAG_HAS_CONSERVATIVE_FIELDS | RTTI_FLAG_SINGLE_RAW_PTR_AT_0;
    return (rtti->rt.flags & mask) == expected;
}

// True iff `rtti` has any conservative raw-pointer fields (`refFieldOffsets`
// second section), BlobArray conservative bytes, or an ObjectTracer hook that
// Young GC's precise-only slot scanner does not visit.
static inline bool HelixObject_HasConservativeFields(const Rtti *rtti) {
    int32_t flags = rtti->rt.flags;
    // First, because an array has its dimensions where a class has some of the
    // other flags.
    if (flags & RTTI_FLAG_IS_ARRAY) {
        return (flags & RTTI_ARRAY_SCAN_MASK) == RTTI_ARRAY_SCAN_CONSERVATIVE;
    }
    if (UNLIKELY((flags & (RTTI_FLAG_HAS_OBJECT_TRACER |
                           RTTI_FLAG_HAS_CONSERVATIVE_FIELDS)) != 0)) {
        return true;
    }
    return HelixObject_HasRawPtrFields(rtti);
}

// Check if object requires conservative / ObjectTracer scanning tracked in
// heap->specialObjects (BlobArrays, virtual-thread SuspendedStacks, and
// non-array classes with conservative raw-pointer fields such as boxed `Ptr`).
static inline bool HelixObject_IsSpecialTracked(const Rtti *rtti) {
    return HelixObject_HasConservativeFields(rtti);
}

// True iff `rtti` is explicitly marked as a single-handle cacheable
// ObjectTracer owner (such as `scala.scalanative.runtime.SuspendedStacks`),
// whose sole raw Ptr field is `fields[0]`. Requires explicit
// `RTTI_FLAG_SINGLE_HANDLE_TRACER` (non-array, non-interface class) so future
// `ObjectTracer` subclasses with empty section 2 cannot be misclassified.
static inline bool HelixObject_IsCacheableTracerOwner(const Rtti *rtti) {
    return !Rtti_HasFlag(rtti, RTTI_FLAG_IS_INTERFACE) &&
           !Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY) &&
           Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER) &&
           Rtti_HasFlag(rtti, RTTI_FLAG_SINGLE_HANDLE_TRACER) &&
           !HelixObject_IsIntrinsicPinned(rtti) &&
           rtti->size >= (int32_t)(offsetof(Object, fields) + sizeof(void *));
}

// One-shot virtual-thread SuspendedStacks initializes `fields[0]` to non-NULL
// before `scalanative_GC_trace_owned`, and
// `scalanative_continuation_oneshot_resume` clears `fields[0] = NULL` upon
// resume. Once cleared it owns no suspended stacks and can be compacted/pruned
// immediately.
static inline bool HelixObject_IsResumedTracerOwner(const Object *obj) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0 || HelixObject_IsForwardedWord(h)))
        return false;
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (!HelixObject_IsCacheableTracerOwner(rtti)) {
        return false;
    }
    return atomic_load_explicit((_Atomic(uintptr_t) *)&obj->fields[0],
                                memory_order_acquire) == 0U;
}

// A single-field immutable raw-pointer owner (`Ptr`, `CStructN`, `CArray`,
// `CFuncPtrN`, etc.) whose sole `val` field is already initialized to a
// non-null address strictly outside the immutable reserved GC heap range
// `[heapBase, heapBase + heapMaxBytes)` can never reference any movable GC
// region for its entire lifetime and needs zero `specialObjects` tracking.
// Uninitialized (`w == 0`) objects and in-heap pointers
// (`(w - heapBase) < heapMaxBytes`) return `false` so pre-constructor windows
// and in-heap pins stay 100% sound.
static inline bool HelixObject_IsPermanentOffHeapImmutableRawPtr(
    uintptr_t heapBase, size_t heapMaxBytes, const Object *obj) {
    uintptr_t h = HelixObject_LoadHeaderAcquire(obj);
    if (UNLIKELY(h == 0U || HelixObject_IsForwardedWord(h))) {
        return false;
    }
    Rtti *rtti = HelixObject_RttiFromHeader(h);
    if (!HelixObject_HasSingleRawPtrAt0(rtti) ||
        !HelixObject_HasImmutableRawPtrFields(rtti) ||
        Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER)) {
        return false;
    }
    uintptr_t w = atomic_load_explicit((_Atomic(uintptr_t) *)&obj->fields[0],
                                       memory_order_acquire);
    return w != 0U && (w - heapBase) >= (uintptr_t)heapMaxBytes;
}

#endif // HELIX_OBJECT_H
