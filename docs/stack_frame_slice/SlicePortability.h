/*
 * SlicePortability.h - Portable atomics, CPU hints, code-pointer stripping,
 * and strict-aliasing-safe slot accessors for ReferenceMap v2 &
 * StackFrameSlice v2.
 *
 * License: Apache-2.0
 * Clean-room implementation. Public headers intentionally avoid bare _Atomic
 * and <stdatomic.h> so C99, C11, and C++17 share an identical struct ABI.
 */

#ifndef SCALANATIVE_SLICE_PORTABILITY_H
#define SCALANATIVE_SLICE_PORTABILITY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Portable atomic operations (GCC/Clang built-ins cover C99, C11, and C++17
 * identically with full TSan support; MSVC fallback uses interlocked ops). */
#if defined(__GNUC__) || defined(__clang__)

#define SFS_LOAD_ACQUIRE(ptr) __atomic_load_n((ptr), __ATOMIC_ACQUIRE)
#define SFS_LOAD_RELAXED(ptr) __atomic_load_n((ptr), __ATOMIC_RELAXED)
#define SFS_STORE_RELEASE(ptr, val) \
  __atomic_store_n((ptr), (val), __ATOMIC_RELEASE)
#define SFS_STORE_RELAXED(ptr, val) \
  __atomic_store_n((ptr), (val), __ATOMIC_RELAXED)
#define SFS_FETCH_OR_ACQ_REL(ptr, mask) \
  __atomic_fetch_or((ptr), (mask), __ATOMIC_ACQ_REL)
#define SFS_FETCH_AND_ACQ_REL(ptr, mask) \
  __atomic_fetch_and((ptr), (mask), __ATOMIC_ACQ_REL)
#define SFS_CAS_ACQ_REL(ptr, expected_ptr, desired) \
  __atomic_compare_exchange_n((ptr), (expected_ptr), (desired), false, \
                              __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)

#elif defined(_MSC_VER)
#include <intrin.h>

static __forceinline uint32_t sfs_msvc_load_acq_u32(const uint32_t *p) {
  uint32_t v = *(const volatile uint32_t *)p;
  _ReadBarrier();
  return v;
}
static __forceinline uintptr_t sfs_msvc_load_acq_uptr(const uintptr_t *p) {
  uintptr_t v = *(const volatile uintptr_t *)p;
  _ReadBarrier();
  return v;
}
#define SFS_LOAD_ACQUIRE(ptr) \
  ((sizeof(*(ptr)) == 4) ? sfs_msvc_load_acq_u32((const uint32_t *)(ptr)) \
                         : sfs_msvc_load_acq_uptr((const uintptr_t *)(ptr)))
#define SFS_LOAD_RELAXED(ptr) (*(const volatile __typeof__(*(ptr)) *)(ptr))
#define SFS_STORE_RELEASE(ptr, val) \
  do { _WriteBarrier(); *(volatile __typeof__(*(ptr)) *)(ptr) = (val); } while (0)
#define SFS_STORE_RELAXED(ptr, val) \
  do { *(volatile __typeof__(*(ptr)) *)(ptr) = (val); } while (0)
#define SFS_FETCH_OR_ACQ_REL(ptr, mask) \
  ((uint32_t)_InterlockedOr((volatile long *)(ptr), (long)(mask)))
#define SFS_FETCH_AND_ACQ_REL(ptr, mask) \
  ((uint32_t)_InterlockedAnd((volatile long *)(ptr), (long)(mask)))
static __forceinline bool sfs_msvc_cas_u32(uint32_t *p, uint32_t *exp,
                                           uint32_t des) {
  uint32_t old = (uint32_t)_InterlockedCompareExchange((volatile long *)p,
                                                       (long)des, (long)*exp);
  if (old == *exp) {
    return true;
  }
  *exp = old;
  return false;
}
#define SFS_CAS_ACQ_REL(ptr, expected_ptr, desired) \
  sfs_msvc_cas_u32((ptr), (expected_ptr), (desired))

#else
#error "Unsupported compiler: GCC/Clang __atomic_* or MSVC intrinsics required"
#endif

/* CPU spin-wait hint. */
#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)
#define SFS_CPU_PAUSE() __asm__ __volatile__("pause" ::: "memory")
#elif defined(__aarch64__) || defined(_M_ARM64)
#define SFS_CPU_PAUSE() __asm__ __volatile__("yield" ::: "memory")
#else
#define SFS_CPU_PAUSE() ((void)0)
#endif

/* Strip platform pointer-authentication / top-byte tags from return PCs. */
static inline uintptr_t SFS_StripCodePtr(uintptr_t pc) {
#if defined(__aarch64__)
  #if defined(__PTRAUTH__) && defined(__clang__)
    /* Native arm64e: emits register xpaci directly without clobbering x30. */
    return (uintptr_t)__builtin_ptrauth_strip((void *)pc, 0);
  #elif defined(__GNUC__) || defined(__clang__)
    /* ARMv8.0+ compatible xpaclri (hint #7): NOP on v8.0-8.2, adapts 48/52-bit VA on v8.3+. */
    __extension__ register uintptr_t r_lr __asm__("x30") = pc;
    __extension__ __asm__("hint #7" : "+r"(r_lr));
    return r_lr;
  #else
    return pc & ((uintptr_t)0x000FFFFFFFFFFFFFULL); /* MSVC ARM64: keep low 52 bits */
  #endif
#else
  return pc;
#endif
}

/* Strict-aliasing-safe slot load/store helpers using memcpy. */
static inline uintptr_t SFS_LoadPtrSlot(const void *slotPtr) {
  uintptr_t val = 0U;
  memcpy(&val, slotPtr, sizeof(val));
  return val;
}

static inline void SFS_StorePtrSlot(void *slotPtr, uintptr_t val) {
  memcpy(slotPtr, &val, sizeof(val));
}

static inline uint32_t SFS_LoadNarrowSlot(const void *slotPtr) {
  uint32_t val = 0U;
  memcpy(&val, slotPtr, sizeof(val));
  return val;
}

static inline void SFS_StoreNarrowSlot(void *slotPtr, uint32_t val) {
  memcpy(slotPtr, &val, sizeof(val));
}

#ifdef __cplusplus
}
#endif

#endif /* SCALANATIVE_SLICE_PORTABILITY_H */
