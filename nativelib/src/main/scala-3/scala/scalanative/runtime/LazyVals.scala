package scala.scalanative.runtime

import java.util.concurrent.locks.LockSupport

import scala.runtime.LazyVals.{BITS_PER_LAZY_VAL, STATE}

import scala.scalanative.annotation._
import scala.scalanative.concurrent.atomic._
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.meta.LinktimeInfo.isMultithreadingEnabled
import scala.scalanative.runtime.Intrinsics._
import scala.scalanative.unsafe.{extern, name}

@extern
private object LazyValsNative {
  @name("scalanative_lazyval_prepare_wait")
  def prepareWait(stripe: Int): Int = extern

  @name("scalanative_lazyval_wait")
  def waitOnStripe(stripe: Int, expectedEpoch: Int): Unit = extern

  @name("scalanative_lazyval_cancel_wait")
  def cancelWait(stripe: Int): Unit = extern

  @name("scalanative_lazyval_vt_enter")
  def vtEnter(stripe: Int): Unit = extern

  @name("scalanative_lazyval_vt_exit")
  def vtExit(stripe: Int): Unit = extern

  @name("scalanative_lazyval_wake")
  def wake(stripe: Int): Boolean = extern
}

// Lazily initialized only when a lazy val actually experiences contention,
// keeping `LazyVals` a constant module with zero startup allocation.
private object LazyValsSpin {
  // On 1-vCPU hosts, spinning cannot advance the initializer; on multi-core
  // cloud hosts, a short ~150ns spin resolves typical initializers without
  // escalating `1 -> 2` or paying a kernel futex round-trip.
  val limit: Int =
    if (java.lang.Runtime.getRuntime().nn.availableProcessors() > 1) 32
    else 0
}

// Lazily initialized ONLY if a VirtualThread contends on a bitmap-backed lazy
// val, adding zero heap overhead to platform-thread-only applications while
// ensuring VirtualThreads unmount cleanly off their carriers (zero carrier
// pinning or starvation deadlock).
private object LazyValsVirtualWaiters {
  private final val StripeCount = 256
  private final val StripeMask = StripeCount - 1

  private final class VtWaitNode(
      @volatile var thread: Thread,
      var next: VtWaitNode
  )

  private final class VtStripeBucket {
    @volatile var head: VtWaitNode = null
  }

  private val buckets: scala.Array[VtStripeBucket] =
    scala.Array.tabulate(StripeCount)(_ => new VtStripeBucket())

  def await(
      bitmap: RawPtr,
      ord: Int,
      stripe: Int,
      vt: Thread
  ): Boolean = {
    val bucket = buckets(stripe & StripeMask)
    val headPtr = classFieldRawPtr(bucket, "head")
    val node = new VtWaitNode(vt, null)
    var nextSnapshot: VtWaitNode = null

    var pushed = false
    while (!pushed) {
      val cur = atomicLoadObject(headPtr, MemoryOrder.Acquire)
        .asInstanceOf[VtWaitNode]
      node.next = cur
      nextSnapshot = cur
      pushed = atomicCompareAndSet(
        headPtr,
        cur,
        node,
        MemoryOrder.AcqRel,
        MemoryOrder.Acquire
      )
    }

    var interrupted = false
    LazyValsNative.vtEnter(stripe)
    try {
      if (STATE(LazyVals.getSeqCst(bitmap), ord) == 2L) {
        if (Thread.interrupted()) interrupted = true
        LockSupport.park()
        if (Thread.interrupted()) interrupted = true
      }
    } finally {
      node.thread = null
      LazyValsNative.vtExit(stripe)
      // Opportunistic lock-free self-unlink when uncontended to avoid
      // retaining dead nodes on stripes that never experience a wake.
      // `node.next` is immutable once published (`wakeAll` never mutates it),
      // so using `nextSnapshot` is strictly TSan race-free and ABA-free.
      atomicCompareAndSet(
        headPtr,
        node,
        nextSnapshot,
        MemoryOrder.AcqRel,
        MemoryOrder.Relaxed
      )
    }
    interrupted
  }

  def wakeAll(stripe: Int): Unit = {
    val bucket = buckets(stripe & StripeMask)
    val headPtr = classFieldRawPtr(bucket, "head")
    var cur = atomicExchange(headPtr, null: Object, MemoryOrder.AcqRel)
      .asInstanceOf[VtWaitNode]
    while (cur != null) {
      val t = cur.thread
      if (t != null) {
        LockSupport.unpark(t)
      }
      cur = cur.next
    }
  }
}

/** Unified high-performance thread-safe lazy val runtime for Scala Native
 *  across Scala 3.3-3.7 (2-bit bitmap protocol) and Scala 3.8+ (single-field
 *  `objCAS` + primitive bitmap protocol).
 *
 *  Replaces the quadratic `8 * processors^2` heap monitor table with a fixed 16
 *  KiB cache-line-isolated native wait stripe table (`lazyvals.c`) backed by
 *  cross-OS wait-on-address primitives (Linux `futex`, macOS 14.4+
 *  `os_sync_wait_on_address`, FreeBSD `_umtx_op`, OpenBSD `futex`, Windows
 *  `WaitOnAddress`/`SRWLOCK`+`CONDITION_VARIABLE`, POSIX condvar fallback) for
 *  platform threads and a lock-free Treiber stack + `LockSupport.park` for
 *  VirtualThreads. Deadlock-freedom, lost-wakeup-freedom, and weak-memory
 *  soundness are formally verified in `HelixLazyVals.lean` (Lean 4) and
 *  `lazyvals_wait_wake_dpor.c` (GenMC RC11/ARMv8).
 */
private object LazyVals {

  @alwaysinline def LAZY_VAL_MASK = 3L

  private def stripeIndex(bitMap: RawPtr, fieldId: Int): Int = {
    val hash =
      if (LinktimeInfo.gc.isHelix) {
        // PITFALL: `bitMap` is an interior field pointer (`classFieldRawPtr`
        // emitted by `AdaptLazyVals`), NOT an object base pointer. Never pass
        // `bitMap` directly to `HelixRuntime.identityHashCode` (which expects
        // an object header/lockWord), and never call permanent `GC.pin(bitMap)`.
        HelixRuntime.interiorIdentityHashCode(bitMap)
      } else {
        val addr = castRawPtrToLong(bitMap)
        (addr ^ (addr >>> 32)).toInt
      }
    var h = hash ^ (fieldId * 0x9e3779b9)
    h ^= (h >>> 16)
    h *= 0x85ebca6b
    h ^= (h >>> 13)
    h & 0xff
  }

  @alwaysinline
  private[runtime] def getSeqCst(bitmap: RawPtr): Long =
    atomicLoadLong(bitmap, MemoryOrder.SeqCst)

  @alwaysinline
  private def casWithOrder(
      bitmap: RawPtr,
      e: Long,
      v: Int,
      ord: Int,
      successOrder: MemoryOrder,
      failureOrder: MemoryOrder
  ): Boolean = {
    val mask = ~(LAZY_VAL_MASK << (ord * BITS_PER_LAZY_VAL))
    val n = (e & mask) | (v.toLong << (ord * BITS_PER_LAZY_VAL))
    atomicCompareAndSet(bitmap, e, n, successOrder, failureOrder)
  }

  /* ------------- Start of public API ------------- */

  @alwaysinline
  def CAS(bitmap: RawPtr, e: Long, v: Int, ord: Int): Boolean = {
    if (isMultithreadingEnabled) {
      casWithOrder(bitmap, e, v, ord, MemoryOrder.AcqRel, MemoryOrder.Acquire)
    } else {
      val mask = ~(LAZY_VAL_MASK << (ord * BITS_PER_LAZY_VAL))
      val n = (e & mask) | (v.toLong << (ord * BITS_PER_LAZY_VAL))
      if (get(bitmap) != e) false
      else {
        storeLong(bitmap, n)
        true
      }
    }
  }

  @alwaysinline
  def objCAS(objPtr: RawPtr, exp: Object, n: Object): Boolean = {
    if (isMultithreadingEnabled) {
      atomicCompareAndSet(
        objPtr,
        exp,
        n,
        MemoryOrder.AcqRel,
        MemoryOrder.Acquire
      )
    } else {
      if (loadObject(objPtr) ne exp) false
      else {
        storeObject(objPtr, n)
        true
      }
    }
  }

  @`inline`
  def setFlag(bitmap: RawPtr, v: Int, ord: Int): Unit =
    if (!isMultithreadingEnabled) {
      val cur = get(bitmap)
      CAS(bitmap, cur, v, ord)
    } else {
      val cur = get(bitmap)
      if (STATE(cur, ord) == 1L &&
          casWithOrder(
            bitmap,
            cur,
            v,
            ord,
            MemoryOrder.Release,
            MemoryOrder.Relaxed
          )) ()
      else setFlagSlow(bitmap, v, ord)
    }

  @noinline
  private def setFlagSlow(bitmap: RawPtr, v: Int, ord: Int): Unit = {
    var retry = true
    while (retry) {
      val cur = get(bitmap)
      if (STATE(cur, ord) == 1L) {
        retry = !casWithOrder(
          bitmap,
          cur,
          v,
          ord,
          MemoryOrder.Release,
          MemoryOrder.Relaxed
        )
      } else {
        // STATE == 2L: waiters are registered; SeqCst CAS pairs with waiter's
        // prepareWait/vtEnter + getSeqCst Dekker re-check.
        if (casWithOrder(
              bitmap,
              cur,
              v,
              ord,
              MemoryOrder.SeqCst,
              MemoryOrder.Acquire
            )) {
          val stripe = stripeIndex(bitmap, ord)
          if (LazyValsNative.wake(stripe)) {
            LazyValsVirtualWaiters.wakeAll(stripe)
          }
          retry = false
        }
      }
    }
  }

  @noinline
  def wait4Notification(bitmap: RawPtr, cur: Long, ord: Int): Unit = {
    if (!isMultithreadingEnabled)
      throw new IllegalStateException(
        "wait4Notification not supported in single-threaded Scala Native runtime"
      )

    var c = cur
    var state = STATE(c, ord)
    if (state == 1L) {
      val spinMax = LazyValsSpin.limit
      var spin = 0
      while (spin < spinMax && state == 1L) {
        NativeThread.onSpinWait()
        c = get(bitmap)
        state = STATE(c, ord)
        spin += 1
      }
    }

    var stripe = -1
    var interrupted = false
    var retry = (state == 1L || state == 2L)
    while (retry) {
      if (state == 1L) {
        CAS(bitmap, c, 2, ord)
      } else if (state == 2L) {
        if (stripe < 0) stripe = stripeIndex(bitmap, ord)
        Thread.currentThread() match {
          case vt: VirtualThread =>
            if (LazyValsVirtualWaiters.await(bitmap, ord, stripe, vt)) {
              interrupted = true
            }
          case _ =>
            val snap = LazyValsNative.prepareWait(stripe)
            if (STATE(getSeqCst(bitmap), ord) == 2L) {
              LazyValsNative.waitOnStripe(stripe, snap)
            } else {
              LazyValsNative.cancelWait(stripe)
            }
        }
      }
      c = get(bitmap)
      state = STATE(c, ord)
      retry = (state == 1L || state == 2L)
    }

    if (interrupted) {
      Thread.currentThread().interrupt()
    }
  }

  @alwaysinline
  def get(bitmap: RawPtr): Long = {
    if (!isMultithreadingEnabled) Intrinsics.loadLong(bitmap)
    else atomicLoadLong(bitmap, MemoryOrder.Acquire)
  }

}
