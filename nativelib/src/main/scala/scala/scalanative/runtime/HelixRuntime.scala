package scala.scalanative
package runtime

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.meta.LinktimeInfo.{
  is32BitPlatform, isCompactObjectHeadersEnabled, isMultithreadingEnabled
}
import scala.scalanative.runtime.Intrinsics._
import scala.scalanative.runtime.ffi.stdatomic._
import scala.scalanative.runtime.ffi.stdatomic.memory_order._

/** Helix GC inline runtime helpers extracted from shared `nativelib` classes
 *  (`_Object`, `BasicMonitor`, `LockStack`) to keep upstream runtime diffs
 *  minimal and centralize the 29-bit lock-word identity hash ABI (`bits 3..31`
 *  = identity hash, `bits 0..2` = monitor state).
 */
private[runtime] object HelixRuntime {
  private final val ForwardingTag = 0x3
  private final val EvacSyncTag = 0x7

  /** Under non-compact object headers (`USES_SEPARATE_LOCKWORD`), resolves a
   *  `lockWordRef` across concurrent evacuation: follows any sealed From-Space
   *  lock word (`0x3`) to its To-Space copy's `lockWordRef` and waits out the
   *  brief To-Space `EvacSyncTag` (`0x7`) handoff window until the evacuator
   *  release-stores the settled lock word.
   */
  @noinline private[runtime] def resolveSeparateLockWordRefSlow(
      initialRef: RawPtr
  ): RawPtr = {
    var ref = initialRef
    var cur = atomic_load_int(ref, memory_order_acquire)
    var looping = (cur & ForwardingTag) == ForwardingTag
    while (looping) {
      if (cur == EvacSyncTag) {
        NativeThread.onSpinWait()
        cur = atomic_load_int(ref, memory_order_acquire)
        looping = (cur & ForwardingTag) == ForwardingTag
      } else {
        val objPtr = elemRawPtr(
          ref,
          castIntToRawSize(-MemoryLayout.Object.LockWordOffset)
        )
        val hdr = atomic_load_intptr(objPtr, memory_order_acquire)
        if (is32BitPlatform) {
          val h32 = castRawPtrToInt(hdr)
          if ((h32 & ForwardingTag) == ForwardingTag) {
            ref = elemRawPtr(
              castIntToRawPtr(h32 & ~ForwardingTag),
              castIntToRawSize(MemoryLayout.Object.LockWordOffset)
            )
            cur = atomic_load_int(ref, memory_order_acquire)
            looping = (cur & ForwardingTag) == ForwardingTag
          } else {
            looping = false
          }
        } else {
          val h64 = castRawPtrToLong(hdr)
          if ((h64 & 3L) == 3L) {
            ref = elemRawPtr(
              castLongToRawPtr(h64 & ~3L),
              castIntToRawSize(MemoryLayout.Object.LockWordOffset)
            )
            cur = atomic_load_int(ref, memory_order_acquire)
            looping = (cur & ForwardingTag) == ForwardingTag
          } else {
            looping = false
          }
        }
      }
    }
    ref
  }

  @noinline private[runtime] def loadSeparateLockWordSlow(
      initialRef: RawPtr
  ): Int = {
    var ref = resolveSeparateLockWordRefSlow(initialRef)
    var cur = atomic_load_int(ref, memory_order_acquire)
    while ((cur & ForwardingTag) == ForwardingTag) {
      ref = resolveSeparateLockWordRefSlow(ref)
      cur = atomic_load_int(ref, memory_order_acquire)
    }
    cur
  }

  /** Reads the 29-bit header identity hash using a relaxed atomic load
   *  (`Object.hashCode` fast path), falling back to `GC.Helix.identityHashCode`
   *  on first hash or when the word carries a forwarding/inflated-sentinel tag
   *  (`(lw & 0x3) == 0x3`).
   */
  @alwaysinline def identityHashCode(ptr: RawPtr): Int =
    if (isCompactObjectHeadersEnabled || isMultithreadingEnabled) {
      val lw = atomic_load_int(
        elemRawPtr(
          ptr,
          castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
        ),
        memory_order_relaxed
      )
      val h = lw >>> 3
      if (h != 0 && (lw & 0x3) != 0x3) h
      else GC.Helix.identityHashCode(ptr)
    } else {
      GC.Helix.identityHashCode(ptr)
    }

  /** Acquire-load variant of [[identityHashCode]] used by `LockStack.hashOf`
   *  for zero-pin monitor table key lookup.
   */
  @alwaysinline def identityHashCodeAcquire(ptr: RawPtr): Int =
    if (isCompactObjectHeadersEnabled || isMultithreadingEnabled) {
      val lw = atomic_load_int(
        elemRawPtr(
          ptr,
          castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
        ),
        memory_order_acquire
      )
      val h = lw >>> 3
      if (h != 0 && (lw & 0x3) != 0x3) h
      else GC.Helix.identityHashCode(ptr)
    } else {
      GC.Helix.identityHashCode(ptr)
    }

  /** Atomically updates monitor lock state bits (`0..2`) while preserving the
   *  29-bit Helix identity hash in bits `3..31`.
   */
  @alwaysinline def storeLockStatePreservingHash(
      lockWordRef: RawPtr,
      stateMask: Int,
      state: Int
  ): Unit = {
    var targetRef = lockWordRef
    var cur = atomic_load_int(targetRef, memory_order_relaxed)
    val expectedPtr = stackalloc[Int]()
    var done = false
    while (!done) {
      val redirected =
        if (isCompactObjectHeadersEnabled) false
        else (cur & ForwardingTag) == ForwardingTag
      if (redirected) {
        targetRef = resolveSeparateLockWordRefSlow(targetRef)
        cur = atomic_load_int(targetRef, memory_order_acquire)
      } else {
        val next = (cur & ~stateMask) | state
        storeInt(expectedPtr, cur)
        if (atomic_compare_exchange_int(targetRef, expectedPtr, next))
          done = true
        else
          cur = loadInt(expectedPtr)
      }
    }
  }

  /** Atomically CASes monitor lock state bits (`0..2`) from `expected` to
   *  `state` while preserving the 29-bit Helix identity hash in bits `3..31`.
   */
  @alwaysinline def casLockStatePreservingHash(
      lockWordRef: RawPtr,
      stateMask: Int,
      expected: Int,
      state: Int
  ): Boolean = {
    var targetRef = lockWordRef
    val expectedPtr = stackalloc[Int]()
    var cur = atomic_load_int(targetRef, memory_order_relaxed)
    var done = false
    var succeeded = false
    while (!done) {
      val redirected =
        if (isCompactObjectHeadersEnabled) false
        else (cur & ForwardingTag) == ForwardingTag
      if (redirected) {
        targetRef = resolveSeparateLockWordRefSlow(targetRef)
        cur = atomic_load_int(targetRef, memory_order_acquire)
      } else if ((cur & stateMask) != expected) {
        done = true
      } else {
        val hashBits = cur & ~stateMask
        storeInt(expectedPtr, cur)
        if (atomic_compare_exchange_int(
              targetRef,
              expectedPtr,
              hashBits | state
            )) {
          succeeded = true
          done = true
        } else {
          cur = loadInt(expectedPtr)
        }
      }
    }
    succeeded
  }

  /** Clears any compact-header identity hash in single-threaded mode (where
   *  `_Object.__clone` did not zero the monitor lock word) and runs Helix's
   *  post-clone barrier on the copied fields.
   */
  @alwaysinline def postClone(clone: RawPtr, src: RawPtr, size: Int): Unit = {
    if (!isMultithreadingEnabled && isCompactObjectHeadersEnabled) {
      storeInt(
        elemRawPtr(
          clone,
          castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
        ),
        0
      )
    }
    GC.cloneBarrier(clone, src, castIntToRawSizeUnsigned(size))
  }
}
