package scala.scalanative.runtime

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.Intrinsics._
import scala.scalanative.runtime.ffi.stdatomic._
import scala.scalanative.runtime.ffi.stdatomic.memory_order._

package object monitor {

  /*
   * The lock word holds the state of the lock in bits 0..2, on every platform:
   *
   * |---29bit---|----1bit---|--2bit--|
   * | hash / 0  | contended |  tag   |
   *
   * tag 00: unlocked
   * tag 01: lightweight lock. Its owner is the thread whose LockStack
   *         contains the object, once for each time it entered.
   * tag 10: locked through an ObjectMonitor, found in the MonitorTable.
   * tag 11: reserved forwarding sentinel under Helix moving GC (never a lock).
   *
   * The contended bit is set by a thread waiting for a lightweight lock; the
   * owner then inflates the lock to a monitor when exiting, so the waiter
   * can queue on the ObjectMonitor instead of polling.
   *
   * Under Helix GC, bits 3..31 store the 29-bit identity hash; under other
   * collectors, bits 3..31 stay zero.
   *
   * It is accessed as an Int on every platform. In a compact object header it
   * is the lower half of the only word, next to the class reference: a wider
   * write would overwrite the class.
   */
  private[runtime] object LockWord {

    /** The 2-bit tag of the lock word. */
    object Tag {
      final val Unlocked = 0
      final val Lightweight = 1
      final val Inflated = 2
      final val Forwarding = 3
      final val Mask = 0x3
    }
    final val ContendedMask = 0x4

    /** The tag and the contended bit. */
    final val StateMask = 0x7

    /** Bit shift of the 29-bit Helix identity hash. */
    final val HashShift = 3

    /** Atomic read of the lock word at `ref`. */
    @alwaysinline def load(ref: RawPtr): LockWord = {
      val w = atomic_load_int(ref, memory_order_acquire)
      if (!LinktimeInfo.isCompactObjectHeadersEnabled &&
          LinktimeInfo.gc.isHelix) {
        if ((w & Tag.Mask) == Tag.Forwarding)
          HelixRuntime.loadSeparateLockWordSlow(ref)
        else w
      } else w
    }

    /** Address of the lock word of `obj`. */
    @alwaysinline def ref(obj: Object): RawPtr = elemRawPtr(
      castObjectToRawPtr(obj),
      castIntToRawSize(MemoryLayout.Object.LockWordOffset)
    )

    /** Atomic read of the lock word of `obj`. */
    @alwaysinline def of(obj: Object): LockWord = load(ref(obj))
  }

  @inline private[runtime] implicit class LockWord(val value: Int)
      extends AnyVal {
    import LockWord._

    @alwaysinline def isUnlocked = (value & Tag.Mask) == Tag.Unlocked
    @alwaysinline def isLightweight = (value & Tag.Mask) == Tag.Lightweight
    @alwaysinline def isInflated = (value & Tag.Mask) == Tag.Inflated
    @alwaysinline def isContended = (value & ContendedMask) != 0
    @alwaysinline def identityHash: Int = value >>> HashShift

    /** Matches `HelixObject.h:118-123` / `objectHeader.h:212-220`: low 3 bits
     *  never hold forwarding sentinel `0b11`, and `contended` is only set on a
     *  lightweight lock.
     */
    @alwaysinline def hasValidLockState: Boolean =
      (value & Tag.Mask) != Tag.Forwarding && (!isContended || isLightweight)

    /** Verifies valid lock word bits for the active collector: upper 29 bits
     *  stay zero on non-moving collectors and may carry the 29-bit identity
     *  hash under Helix GC.
     */
    @alwaysinline def hasOnlyStateBits: Boolean =
      if (LinktimeInfo.gc.isHelix) hasValidLockState
      else (value & ~StateMask) == 0 && hasValidLockState
  }

  /** Runs a contended monitor enter as `Thread.State.BLOCKED`. */
  @alwaysinline private[monitor] def waitingOnMonitorEnter[T](body: => T): T = {
    val native = NativeThread.currentNativeThread
    // Null while an external thread is being adopted.
    if (native == null) body
    else {
      val previous = native.state
      if (previous ne NativeThread.State.WaitingOnMonitorEnter)
        native.state = NativeThread.State.WaitingOnMonitorEnter
      try body
      finally {
        // Re-read currentNativeThread: a virtual thread may resume on a
        // different carrier after suspending in ObjectMonitor.enterMonitor.
        val current = NativeThread.currentNativeThread
        if (current != null && (current eq native)) current.state = previous
      }
    }
  }
}
