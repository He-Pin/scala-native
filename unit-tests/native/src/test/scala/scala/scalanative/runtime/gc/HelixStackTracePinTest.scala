package scala.scalanative.runtime.gc

import java.util.concurrent.atomic.AtomicInteger

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.GC
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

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

  private def latestPinnedRegions(): Long = {
    val fields = stackalloc[Long](10)
    if (GC.getPauseInfo(0.toUSize, fields, 10.toUSize)) fields(9) else 0L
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

    System.gc()
    val baselinePinned =
      if (LinktimeInfo.gc.isHelix) latestPinnedRegions() else 0L

    val threadCount = if (LinktimeInfo.isMultithreadingEnabled) 24 else 1
    val verified = new AtomicInteger(0)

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

    assertEquals(threadCount * 4, verified.get())

    if (LinktimeInfo.gc.isHelix) {
      // Trigger GC after all worker threads have exited; without permanent
      // per-thread GC.pin in StackTrace, pinnedRegions must not grow with the
      // number of threads that captured stack traces.
      System.gc()
      System.gc()
      val afterPinned = latestPinnedRegions()
      assertTrue(
        s"Permanent pinned regions grew across $threadCount threads: " +
          s"before=$baselinePinned after=$afterPinned",
        afterPinned <= baselinePinned + 1L
      )
    }
  }
}
