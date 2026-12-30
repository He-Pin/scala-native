package scala.scalanative
package runtime

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.concurrent.AtomicInt
import scala.scalanative.concurrent.atomic.MemoryOrder
import scala.scalanative.meta.LinktimeInfo.{
  is32BitPlatform, isCompactObjectHeadersEnabled, isMultithreadingEnabled
}
import scala.scalanative.runtime.Intrinsics._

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
    var cur = atomicLoadInt(ref, MemoryOrder.Acquire)
    var looping = (cur & ForwardingTag) == ForwardingTag
    while (looping) {
      if (cur == EvacSyncTag) {
        NativeThread.onSpinWait()
        cur = atomicLoadInt(ref, MemoryOrder.Acquire)
        looping = (cur & ForwardingTag) == ForwardingTag
      } else {
        val objPtr = elemRawPtr(
          ref,
          castIntToRawSize(-MemoryLayout.Object.LockWordOffset)
        )
        // PITFALL: Read the object header word as RawSize (integer), never
        // RawPtr, because a sealed From-Space header carries the 0b11
        // forwarding tag and must not pass through a pointer LVB.
        val hdr = atomicLoadRawSize(objPtr, MemoryOrder.Acquire)
        if (is32BitPlatform) {
          val h32 = castRawSizeToInt(hdr)
          if ((h32 & ForwardingTag) == ForwardingTag) {
            ref = elemRawPtr(
              castIntToRawPtr(h32 & ~ForwardingTag),
              castIntToRawSize(MemoryLayout.Object.LockWordOffset)
            )
            cur = atomicLoadInt(ref, MemoryOrder.Acquire)
            looping = (cur & ForwardingTag) == ForwardingTag
          } else {
            looping = false
          }
        } else {
          val h64 = castRawSizeToLong(hdr)
          if ((h64 & 3L) == 3L) {
            ref = elemRawPtr(
              castLongToRawPtr(h64 & ~3L),
              castIntToRawSize(MemoryLayout.Object.LockWordOffset)
            )
            cur = atomicLoadInt(ref, MemoryOrder.Acquire)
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
    var cur = atomicLoadInt(ref, MemoryOrder.Acquire)
    while ((cur & ForwardingTag) == ForwardingTag) {
      ref = resolveSeparateLockWordRefSlow(ref)
      cur = atomicLoadInt(ref, MemoryOrder.Acquire)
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
      val lw = atomicLoadInt(
        elemRawPtr(
          ptr,
          castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
        ),
        MemoryOrder.Relaxed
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
      val lw = atomicLoadInt(
        elemRawPtr(
          ptr,
          castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
        ),
        MemoryOrder.Acquire
      )
      val h = lw >>> 3
      if (h != 0 && (lw & 0x3) != 0x3) h
      else GC.Helix.identityHashCode(ptr)
    } else {
      GC.Helix.identityHashCode(ptr)
    }

  /** Relocation-invariant, zero-pin hash for an interior field pointer (e.g.
   *  Scala 3 `LazyVals.getMonitor(bitMap, fieldId)`).
   */
  @alwaysinline def interiorIdentityHashCode(ptr: RawPtr): Int =
    GC.Helix.interiorIdentityHashCode(ptr)

  /** Atomically updates monitor lock state bits (`0..2`) while preserving the
   *  29-bit Helix identity hash in bits `3..31`.
   */
  @alwaysinline def storeLockStatePreservingHash(
      lockWordRef: RawPtr,
      stateMask: Int,
      state: Int
  ): Unit = {
    var targetRef = lockWordRef
    var cur = atomicLoadInt(targetRef, MemoryOrder.Relaxed)
    var done = false
    while (!done) {
      val redirected =
        if (isCompactObjectHeadersEnabled) false
        else (cur & ForwardingTag) == ForwardingTag
      if (redirected) {
        targetRef = resolveSeparateLockWordRefSlow(targetRef)
        cur = atomicLoadInt(targetRef, MemoryOrder.Acquire)
      } else {
        val next = (cur & ~stateMask) | state
        val actual = new AtomicInt(targetRef).compareAndExchange(cur, next)
        if (actual == cur)
          done = true
        else
          cur = actual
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
    var cur = atomicLoadInt(targetRef, MemoryOrder.Relaxed)
    var done = false
    var succeeded = false
    while (!done) {
      val redirected =
        if (isCompactObjectHeadersEnabled) false
        else (cur & ForwardingTag) == ForwardingTag
      if (redirected) {
        targetRef = resolveSeparateLockWordRefSlow(targetRef)
        cur = atomicLoadInt(targetRef, MemoryOrder.Acquire)
      } else if ((cur & stateMask) != expected) {
        done = true
      } else {
        val hashBits = cur & ~stateMask
        val actual =
          new AtomicInt(targetRef).compareAndExchange(cur, hashBits | state)
        if (actual == cur) {
          succeeded = true
          done = true
        } else {
          cur = actual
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
