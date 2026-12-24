package scala.scalanative.runtime.gc

import java.lang.ref.SoftReference
import java.util.concurrent.{CountDownLatch, TimeUnit}

import org.junit.Assert._
import org.junit.Assume._
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.{GC, Intrinsics}
import scala.scalanative.unsigned._

class HelixOutOfMemoryErrorTest {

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
}
