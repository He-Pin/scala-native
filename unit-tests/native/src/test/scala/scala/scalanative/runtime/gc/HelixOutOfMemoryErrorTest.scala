package scala.scalanative.runtime.gc

import java.lang.ref.{ReferenceQueue, SoftReference, WeakReference}
import java.util.concurrent.atomic.AtomicReference
import java.util.concurrent.{CountDownLatch, CyclicBarrier, TimeUnit}

import org.junit.Assert._
import org.junit.Assume._
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.{GC, Intrinsics}
import scala.scalanative.unsigned._

class HelixOutOfMemoryErrorTest {

  @volatile private var weakBatchSink: AnyRef = _

  @noinline private def allocateOversized(): OutOfMemoryError =
    try {
      val overLimit = GC.getHeapLimit().toLong + (1024L * 1024L)
      val ptr =
        GC.alloc_large(classOf[Object], Intrinsics.castLongToRawSize(overLimit))
      if (ptr != null) fail("oversized allocation unexpectedly succeeded")
      null
    } catch {
      case err: OutOfMemoryError => err
    }

  @noinline private def allocateOverflowArray(): OutOfMemoryError =
    try {
      val ptr = GC.alloc_array(
        Intrinsics.castObjectToRawPtr(
          classOf[scala.scalanative.runtime.LongArray]
        ),
        Intrinsics.castLongToRawSize(Long.MaxValue),
        Intrinsics.castLongToRawSize(8L)
      )
      if (ptr != null) fail("overflowing array allocation succeeded")
      null
    } catch {
      case err: OutOfMemoryError => err
    }

  private def hasFrame(err: OutOfMemoryError, suffix: String): Boolean =
    err.getStackTrace().exists(_.getMethodName().endsWith(suffix))

  @noinline private def allocSoftReferents(
      count: Int
  ): Array[SoftReference[Array[Byte]]] =
    Array.fill(count)(new SoftReference(new Array[Byte](64 * 1024)))

  @noinline private def allocEphemeralWeakBatch(
      rq: ReferenceQueue[Object]
  ): Unit = {
    var i = 0
    while (i < 8) {
      val payload = new Array[Long](8)
      payload(0) = i.toLong
      val ref =
        new WeakReference[Object](payload, if ((i & 1) == 0) rq else null)
      weakBatchSink = ref
      i += 1
    }
    weakBatchSink = null
  }

  @noinline private def clobberStack(depth: Int): Int =
    if (depth > 0) clobberStack(depth - 1) + 1 else 0

  @Test def oversizedAndOverflowAllocationsThrowRecoverableOOM(): Unit = {
    assumeTrue("Helix GC test", LinktimeInfo.gc.isHelix)

    val softRefs = allocSoftReferents(24)
    clobberStack(512)

    val first = allocateOversized()
    assertNotNull(first)
    assertTrue(
      "first OOM must retain allocation stack trace via emergency reserve",
      hasFrame(first, "allocateOversized")
    )

    val clearedSoft = softRefs.count(_.get() == null)
    assertTrue(
      s"expected most soft references cleared before OOM, cleared=$clearedSoft",
      clearedSoft > 12
    )

    val second = allocateOversized()
    assertNotNull(second)
    assertFalse("refilled reserve must produce a new error", first eq second)
    assertTrue(
      "second OOM must retain allocation stack trace after reserve refill",
      hasFrame(second, "allocateOversized")
    )

    val overflowErr = allocateOverflowArray()
    assertNotNull(overflowErr)
    assertFalse(overflowErr eq second)
    assertTrue(
      "overflowing array OOM must retain allocation stack trace",
      hasFrame(overflowErr, "allocateOverflowArray")
    )
  }

  @Test def concurrentOversizedAllocationsShareFallbackOrRetainStack(): Unit = {
    assumeTrue("Helix GC test", LinktimeInfo.gc.isHelix)
    AssumesHelper.assumeMultithreadingIsEnabled()

    val nThreads = 4
    val ready = new CountDownLatch(nThreads)
    val start = new CountDownLatch(1)
    val errors = new Array[OutOfMemoryError](nThreads)
    val threads = Array.tabulate(nThreads) { idx =>
      new Thread(() => {
        ready.countDown()
        start.await()
        errors(idx) = allocateOversized()
      })
    }
    threads.foreach(_.start())
    assertTrue(ready.await(15, TimeUnit.SECONDS))
    start.countDown()
    threads.foreach(_.join(30000L))

    errors.foreach(err => assertNotNull("thread must catch OOM", err))
    val fallbacks = errors.filter(_.getStackTrace().isEmpty)
    assertTrue(
      "concurrent fallback OOMs must share the single preallocated instance",
      fallbacks.headOption.forall(shared => fallbacks.forall(_ eq shared))
    )
    errors.filter(_.getStackTrace().nonEmpty).foreach { err =>
      assertTrue(
        "non-fallback OOM must carry allocation frame",
        hasFrame(err, "allocateOversized")
      )
    }
  }

  @Test def concurrentOversizedAllocationsWithQueuedWeakReferences(): Unit = {
    assumeTrue("Helix GC test", LinktimeInfo.gc.isHelix)
    AssumesHelper.assumeMultithreadingIsEnabled()

    // Registering a queued Reference activates ReferenceRegistry's daemon
    // handler so GC weakRefCallback invokes LockSupport.unpark -> PosixThread
    // UnparkGuard (stack-only BoxedPtr) while sibling threads concurrently run
    // oversized-allocation Full STW + emergency OutOfMemoryError stack walks.
    val rq = new ReferenceQueue[Object]()
    val anchorObj = new Object()
    val anchorRef = new WeakReference[Object](anchorObj, rq)

    val nThreads = 4
    val rounds = 96
    val barrier = new CyclicBarrier(nThreads)
    val failure = new AtomicReference[Throwable](null)

    val threads = Array.tabulate(nThreads) { idx =>
      new Thread(() => {
        try {
          var r = 0
          while (r < rounds && failure.get() == null) {
            if (idx == 0) {
              allocEphemeralWeakBatch(rq)
              while (rq.poll() != null) {}
            }
            barrier.await(30, TimeUnit.SECONDS)
            val err = allocateOversized()
            if (err == null) {
              throw new AssertionError("expected OutOfMemoryError")
            }
            if ((r & 7) == 0) {
              assertNotNull(err.getStackTrace())
            }
            r += 1
          }
        } catch {
          case t: Throwable =>
            failure.compareAndSet(null, t)
            barrier.reset()
        }
      })
    }

    threads.foreach(_.start())
    threads.foreach(_.join(60000L))
    assertTrue("all worker threads must terminate", threads.forall(!_.isAlive))
    val err = failure.get()
    if (err != null) throw err
    assertNotNull(anchorObj)
    assertNotNull(anchorRef)
  }
}
