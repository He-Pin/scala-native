#ifndef JADE_OBJECT_H
#define JADE_OBJECT_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "objectHeader.h"
#include "JadeConstants.h"

#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
_Static_assert(sizeof(ObjectHeader) == sizeof(uintptr_t),
               "Compact ObjectHeader must fit in a single 64-bit word");
#endif
_Static_assert(
    JADE_FORWARDING_TAG == 0x3ULL,
    "Forwarding tag 0b11 must stay distinct from LockWord tags 00/01/10");

// Atomic access to the first word of an ObjectHeader.
// On 64-bit targets sizeof(uintptr_t) == 8, covering both lockWord+classRef
// (compact header) and rtti* (non-compact header).
static inline uintptr_t JadeObject_LoadHeaderAcquire(const Object *obj) {
    return atomic_load_explicit((_Atomic(uintptr_t) *)&obj->header,
                                memory_order_acquire);
}

static inline uintptr_t JadeObject_LoadHeaderRelaxed(const Object *obj) {
    return atomic_load_explicit((_Atomic(uintptr_t) *)&obj->header,
                                memory_order_relaxed);
}

static inline void JadeObject_StoreHeaderRelaxed(Object *obj,
                                                 uintptr_t headerWord) {
    atomic_store_explicit((_Atomic(uintptr_t) *)&obj->header, headerWord,
                          memory_order_relaxed);
}

static inline bool JadeObject_IsForwardedWord(uintptr_t headerWord) {
    return (headerWord & JADE_FORWARDING_TAG) == JADE_FORWARDING_TAG;
}

static inline Object *JadeObject_ForwardedAddr(uintptr_t headerWord) {
    return (Object *)(headerWord & JADE_FORWARDING_MASK);
}

static inline uintptr_t JadeObject_MakeForwardingWord(Object *newAddr) {
    return ((uintptr_t)newAddr) | JADE_FORWARDING_TAG;
}

static inline bool JadeObject_TryInstallForwarding(Object *oldObj,
                                                   uintptr_t *expectedHeader,
                                                   Object *newCopy) {
    uintptr_t fwd = JadeObject_MakeForwardingWord(newCopy);
    return atomic_compare_exchange_strong_explicit(
        (_Atomic(uintptr_t) *)&oldObj->header, expectedHeader, fwd,
        memory_order_acq_rel, memory_order_acquire);
}

// Decode Rtti* from a previously loaded non-forwarded header word.
// Safe even if another thread concurrently overwrites oldObj->header with a
// forwarding pointer right after we loaded headerWord.
static inline Rtti *JadeObject_RttiFromHeader(uintptr_t headerWord) {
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
static inline size_t JadeObject_SizeFromHeader(const Object *obj,
                                               uintptr_t headerWord) {
    Rtti *rtti = JadeObject_RttiFromHeader(headerWord);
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
    return Jade_AlignUp(rawSize, JADE_ALLOC_ALIGNMENT);
}

// Follow forwarding pointer if forwarded; returns obj unchanged otherwise.
static inline Object *JadeObject_ResolveForwarded(Object *obj) {
    uintptr_t h = JadeObject_LoadHeaderAcquire(obj);
    if (JadeObject_IsForwardedWord(h)) {
        return JadeObject_ForwardedAddr(h);
    }
    return obj;
}

// Debug check under -DGC_ASSERTIONS (PR #5707): verify that the lock words of
// a non-forwarded object and its class RTTI hold valid 3-bit lock states
// (bits 3..31 may hold a 29-bit Jade identity hash code).
static inline void JadeObject_AssertLockWords(const Object *obj,
                                              uintptr_t headerWord) {
#if defined(USES_LOCKWORD) && defined(GC_ASSERTIONS)
#ifdef SCALANATIVE_COMPACT_OBJECT_HEADER
    uint32_t objectLock = (uint32_t)headerWord;
#else
    uint32_t objectLock = Object_LockWord(obj);
#endif
    const Rtti *rtti = JadeObject_RttiFromHeader(headerWord);
    uint32_t classLock = Object_LockWord((const Object *)rtti);
    uint32_t oLow = objectLock & LOCK_WORD_STATE_MASK;
    uint32_t cLow = classLock & LOCK_WORD_STATE_MASK;
    bool badObj =
        (oLow & 0x3U) == 0x3U || ((oLow & 0x4U) != 0U && (oLow & 0x3U) != 0x1U);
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
static inline Rtti *JadeObject_SafeRtti(const Object *obj) {
    uintptr_t h = JadeObject_LoadHeaderAcquire(obj);
    if (JadeObject_IsForwardedWord(h)) {
        Object *fwd = JadeObject_ForwardedAddr(h);
        h = JadeObject_LoadHeaderAcquire(fwd);
    }
    JadeObject_AssertLockWords(obj, h);
    return JadeObject_RttiFromHeader(h);
}

static inline int32_t JadeObject_SafeReferenceKind(const Object *obj) {
    return Rtti_ReferenceKind(JadeObject_SafeRtti(obj));
}

// Direct referent slot pointer without invoking non-atomic Object_Rtti()
// assert. Respects sizeof(ObjectHeader) automatically across Compact (8B) and
// 16B headers.
static inline _Atomic(uintptr_t) *JadeObject_ReferentSlot(Object *obj) {
    return (_Atomic(uintptr_t) *)&((ReferenceObject *)obj)->referent;
}

// Check if object must never be evacuated based on its RTTI alone.
// BlobArrays hold conservative raw byte slices that native/runtime code may
// index directly; SuspendedStacks (RTTI_FLAG_HAS_OBJECT_TRACER) can safely move
// because delimcc_oneshot.c never stores a C pointer back to the owner object
// and specialObjects is updated at STW before CSet reclamation.
static inline bool JadeObject_IsIntrinsicPinned(const Rtti *rtti) {
    if (Rtti_HasFlag(rtti, RTTI_FLAG_IS_ARRAY) &&
        Rtti_ArrayScan(rtti) == RTTI_ARRAY_SCAN_CONSERVATIVE) {
        return true; // BlobArray holds conservative raw bytes
    }
    return false;
}

// Check if object requires conservative / ObjectTracer scanning tracked in
// heap->specialObjects (BlobArrays and virtual-thread SuspendedStacks).
static inline bool JadeObject_IsSpecialTracked(const Rtti *rtti) {
    return Rtti_HasFlag(rtti, RTTI_FLAG_HAS_OBJECT_TRACER) ||
           JadeObject_IsIntrinsicPinned(rtti);
}

#endif // JADE_OBJECT_H
