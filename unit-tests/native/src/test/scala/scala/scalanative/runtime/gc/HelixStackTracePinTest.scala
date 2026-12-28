package scala.scalanative.runtime.gc

import java.util.concurrent.atomic.AtomicInteger

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.GCDiagnostics
import scala.scalanative.unsafe._

class HelixStackTracePinTest {

  @noinline private def helperThrowLeaf(): Nothing =
    throw new RuntimeException("tail-throw-marker")

  @noinline private def helperThrowCaller(): Nothing =
    helperThrowLeaf()

  @noinline private def captureTraceFromHelper(): Array[StackTraceElement] =
    try {
      helperThrowCaller()
    } catch {
      case ex: RuntimeException => ex.getStackTrace()
    }

  @noinline private def scrubStack(): Long = {
    val buf = stackalloc[Long](128)
    var i = 0
    var acc = 0L
    while (i < 128) {
      buf(i) = 0L
      acc += buf(i)
      i += 1
    }
    acc
  }

  @noinline private def runWorkersAndJoin(
      threadCount: Int,
      verified: AtomicInteger
  ): Unit = {
    def runOne(): Unit = {
      var i = 0
      while (i < 4) {
        val frames = captureTraceFromHelper()
        if (frames.nonEmpty &&
            frames.exists(_.getMethodName().contains("helperThrowLeaf")) &&
            frames.exists(_.getMethodName().contains("helperThrowCaller"))) {
          verified.incrementAndGet()
        }
        i += 1
      }
    }

    if (LinktimeInfo.isMultithreadingEnabled) {
      val threads = Array.tabulate(threadCount) { idx =>
        val t = new Thread(
          new Runnable {
            override def run(): Unit = runOne()
          },
          s"stacktrace-pin-test-$idx"
        )
        t.start()
        t
      }
      threads.foreach(_.join())
    } else {
      runOne()
    }
  }

  @Test def stackTraceMaterializationDoesNotPermanentlyPinRegions(): Unit = {
    AssumesHelper.assumeSupportsStackTraces()

    // Warm up symbol table / DWARF / global L2 cache and establish baseline.
    val warmup = captureTraceFromHelper()
    assertTrue("Warmup stack trace should be non-empty", warmup.nonEmpty)
    assertTrue(
      s"Expected helperThrowLeaf in stack trace, got: ${warmup.mkString(", ")}",
      warmup.exists(_.getMethodName().contains("helperThrowLeaf"))
    )
    assertTrue(
      s"Expected helperThrowCaller in stack trace, got: ${warmup.mkString(", ")}",
      warmup.exists(_.getMethodName().contains("helperThrowCaller"))
    )

    scrubStack()
    System.gc()
    System.gc()
    val baselinePins =
      if (LinktimeInfo.gc.isHelix) GCDiagnostics.explicitPinnedRegions()
      else None

    val threadCount = if (LinktimeInfo.isMultithreadingEnabled) 24 else 1
    val verified = new AtomicInteger(0)

    runWorkersAndJoin(threadCount, verified)
    scrubStack()

    assertEquals(threadCount * 4, verified.get())

    if (LinktimeInfo.gc.isHelix) {
      // Trigger GC after all worker threads have exited and their Thread /
      // NativeThread frames are scrubbed; query heap-wide explicit permanent +
      // transient scoped pins directly so transient conservative/raw-ptr cycle
      // pins from other test threads never contaminate the measurement.
      val base = baselinePins.getOrElse {
        fail("Expected explicitPinnedRegions support on Helix GC")
        null
      }
      def collectAndCount(): GCDiagnostics.ExplicitPinSnapshot = {
        System.gc()
        System.gc()
        GCDiagnostics.explicitPinnedRegions().getOrElse {
          fail("Expected explicitPinnedRegions support on Helix GC")
          null
        }
      }
      // `join` returns before the native thread has left its start routine.
      // Until then its stack keeps the (pinned) NativeThread reachable, so on a
      // busy host the first count can still be higher: only a count that stays
      // higher is a permanent pin.
      val deadline = System.nanoTime() + 10000000000L
      var after = collectAndCount()
      while (after.permanentRegions > base.permanentRegions &&
          System.nanoTime() - deadline < 0L) {
        Thread.sleep(20)
        after = collectAndCount()
      }
      assertTrue(
        s"Permanent pinned regions grew across $threadCount threads: " +
          s"before=${base.permanentRegions} after=${after.permanentRegions}",
        after.permanentRegions <= base.permanentRegions
      )
      assertEquals(
        s"Scoped transient pinned regions leaked across $threadCount threads",
        0L,
        after.transientRegions
      )
    }
  }
}
