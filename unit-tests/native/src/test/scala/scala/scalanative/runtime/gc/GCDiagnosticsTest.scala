package scala.scalanative.runtime.gc

import java.io.File
import java.nio.charset.StandardCharsets
import java.nio.file.Files

import org.junit.Assert._
import org.junit.Test

import org.scalanative.testsuite.utils.AssertThrows.assertThrows

import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.GCDiagnostics

class GCDiagnosticsTest {

  private def isHelix: Boolean =
    LinktimeInfo.garbageCollector == "helix"

  // The allocation profile and the Perfetto trace exist on 64-bit only.
  private def hasProfiles: Boolean =
    isHelix && !LinktimeInfo.is32BitPlatform

  private def isWindowsHost: Boolean =
    LinktimeInfo.isWindows

  private def isPosixTraceHost: Boolean =
    LinktimeInfo.isLinux || LinktimeInfo.isMac

  @Test def heapDumpValidationAndExport(): Unit = {
    assertThrows(
      classOf[NullPointerException],
      GCDiagnostics.dumpHeapHprof(null)
    )
    assertFalse(GCDiagnostics.dumpHeapHprof(""))
    assertThrows(
      classOf[IllegalArgumentException],
      GCDiagnostics.setAllocSampleBytes(-1L)
    )

    val target = new File(
      System.getProperty("java.io.tmpdir"),
      s"sn_gc_diag_${System.nanoTime()}.hprof"
    )
    target.delete()
    try {
      if (isHelix && !isWindowsHost) {
        assertTrue(
          GCDiagnostics.dumpHeapHprof(
            path = target.getAbsolutePath(),
            liveOnly = true,
            pinRoots = true
          )
        )
        assertTrue(target.exists() && target.length() > 32L)
      } else if (!isHelix) {
        assertFalse(
          GCDiagnostics.dumpHeapHprof(
            path = target.getAbsolutePath(),
            liveOnly = true
          )
        )
      }
    } finally {
      target.delete()
    }
  }

  @Test def pausePerfettoAllocAndRetentionForensics(): Unit = {
    System.gc()
    val pauses = GCDiagnostics.recentPauses(16)
    if (isHelix) {
      assertTrue(GCDiagnostics.pauseCount > 0L)
      assertTrue(pauses.nonEmpty)
      assertTrue(pauses(0).sequence >= 1L)
      assertTrue(pauses(0).committedBytes >= pauses(0).freeBytes)

      val holder = new Array[Object](8)
      val payload = new Array[Byte](128)
      holder(0) = payload
      val report = GCDiagnostics.explainRetention(payload)
      assertTrue(report.contains("[Helix Forensics]"))

      if (hasProfiles) {
        assertTrue(GCDiagnostics.setAllocSampleBytes(2048L))
        assertEquals(2048L, GCDiagnostics.allocSampleBytes)
        var acc = 0
        var i = 0
        while (i < 512) {
          val arr = new Array[Int](16)
          arr(0) = i
          acc += arr(0)
          i += 1
        }
        assertTrue(acc > 0)
        val profFile = new File(
          System.getProperty("java.io.tmpdir"),
          s"sn_alloc_prof_${System.nanoTime()}.prof"
        )
        profFile.delete()
        try {
          assertTrue(GCDiagnostics.dumpAllocProfile(profFile.getAbsolutePath()))
          val text = new String(
            Files.readAllBytes(profFile.toPath()),
            StandardCharsets.UTF_8
          )
          assertTrue(text.contains("# Helix GC Allocation Profile"))
        } finally {
          GCDiagnostics.setAllocSampleBytes(0L)
          profFile.delete()
        }
        assertEquals(0L, GCDiagnostics.allocSampleBytes)

        if (isPosixTraceHost) {
          assertTrue(GCDiagnostics.setPerfettoTraceEnabled(true))
          assertTrue(GCDiagnostics.isPerfettoTraceEnabled)
          System.gc()
          val traceFile = new File(
            System.getProperty("java.io.tmpdir"),
            s"sn_perfetto_${System.nanoTime()}.json"
          )
          traceFile.delete()
          try {
            assertTrue(
              GCDiagnostics.dumpPerfettoTrace(traceFile.getAbsolutePath())
            )
            val json = new String(
              Files.readAllBytes(traceFile.toPath()),
              StandardCharsets.UTF_8
            )
            assertTrue(json.contains("\"traceEvents\":["))
            assertTrue(json.contains("\"HelixSTW_Work\""))
          } finally {
            GCDiagnostics.setPerfettoTraceEnabled(false)
            traceFile.delete()
          }
          assertFalse(GCDiagnostics.isPerfettoTraceEnabled)
        }
      }
    } else {
      assertEquals(0L, GCDiagnostics.pauseCount)
      assertEquals(0, pauses.length)
      assertEquals("", GCDiagnostics.explainRetention(new Object))
    }
    if (!hasProfiles) {
      assertFalse(GCDiagnostics.setAllocSampleBytes(4096L))
      assertEquals(0L, GCDiagnostics.allocSampleBytes)
      assertFalse(GCDiagnostics.setPerfettoTraceEnabled(true))
    }
  }

  @Test def nativeMemoryFootprintAccounting(): Unit = {
    val isHelix = LinktimeInfo.garbageCollector == "helix"
    val snapOpt = GCDiagnostics.nativeMemorySnapshot()
    val report = GCDiagnostics.formatNativeMemoryReport()

    if (isHelix) {
      assertTrue(
        "Expected Some(NativeMemorySnapshot) on Helix",
        snapOpt.isDefined
      )
      val snap = snapOpt.get
      assertTrue(snap.heapReservedBytes >= snap.heapCommittedBytes)
      assertTrue(snap.heapCommittedBytes > 0L)
      assertEquals(
        snap.heapCommittedBytes,
        snap.heapUsedBytes + snap.heapFreeDirtyBytes +
          snap.heapFreeMuzzyBytes + snap.heapFreeCleanBytes
      )
      assertTrue(snap.heapUsedBytes >= 0L)
      assertTrue(snap.heapFreeDirtyBytes >= 0L)
      assertTrue(snap.heapFreeMuzzyBytes >= 0L)
      assertTrue(snap.heapFreeCleanBytes >= 0L)
      assertTrue(snap.metaRegionTableBytes > 0L)
      assertTrue(snap.metaCardTableBytes > 0L)
      assertTrue(snap.metaBitmapBytes > 0L)
      assertTrue(snap.metaTotalBytes > 0L)
      assertTrue(snap.runtimeBuffersCurrentBytes >= 0L)
      assertTrue(
        snap.runtimeBuffersPeakBytes >= snap.runtimeBuffersCurrentBytes
      )
      assertTrue(snap.diagnosticsCurrentBytes >= 0L)
      assertTrue(snap.diagnosticsPeakBytes >= snap.diagnosticsCurrentBytes)
      assertTrue(snap.zoneCount >= 0L)
      assertTrue(snap.zoneClaimedBytes >= 0L)
      assertTrue(snap.zoneReservedBytes >= 0L)
      if (isPosixTraceHost || isWindowsHost) {
        assertTrue(snap.processCurrentRssBytes > 0L)
        assertTrue(snap.processPeakRssBytes >= snap.processCurrentRssBytes)
        assertTrue(snap.otherNativeBytes >= 0L)
      }

      assertTrue(report.contains("[Helix Memory Footprint]"))
      assertTrue(report.contains("Heap       :"))
      assertTrue(report.contains("Heap Free  :"))
      assertTrue(report.contains("Metadata   :"))
      assertTrue(report.contains("GC Buffers :"))
      assertTrue(report.contains("Zones/Libc :"))
      assertTrue(report.contains("Process OS :"))

      if (hasProfiles && isPosixTraceHost) {
        val prevPerfetto = GCDiagnostics.isPerfettoTraceEnabled
        val prevSampleBytes = GCDiagnostics.allocSampleBytes
        try {
          val beforeDiag =
            GCDiagnostics.nativeMemorySnapshot().get.diagnosticsCurrentBytes
          assertTrue(GCDiagnostics.setPerfettoTraceEnabled(true))
          assertTrue(GCDiagnostics.setAllocSampleBytes(4096L))
          val during = GCDiagnostics.nativeMemorySnapshot().get
          assertTrue(during.diagnosticsCurrentBytes >= beforeDiag)
          assertTrue(during.diagnosticsCurrentBytes > 0L)
          assertTrue(
            during.diagnosticsPeakBytes >= during.diagnosticsCurrentBytes
          )
        } finally {
          GCDiagnostics.setAllocSampleBytes(prevSampleBytes)
          GCDiagnostics.setPerfettoTraceEnabled(prevPerfetto)
        }
      }
    } else {
      assertTrue("Expected None on non-Helix GC", snapOpt.isEmpty)
      assertEquals("", report)
    }
  }

  @Test def memoryPressureGauge(): Unit = {
    val isHelix = LinktimeInfo.garbageCollector == "helix"
    assertEquals(900, GCDiagnostics.RedlinePressurePermille)
    val pressure = GCDiagnostics.memoryPressurePermille()
    if (isHelix) {
      assertTrue(
        s"Expected pressure in [0, 1000], got $pressure",
        pressure >= 0 && pressure <= 1000
      )
      assertEquals(
        pressure >= GCDiagnostics.RedlinePressurePermille,
        GCDiagnostics.isMemoryRedline()
      )
      assertFalse(GCDiagnostics.isMemoryRedline(1001))
      if (pressure > 0) {
        assertTrue(GCDiagnostics.isMemoryRedline(1))
      }
    } else {
      assertEquals(0, pressure)
      assertFalse(GCDiagnostics.isMemoryRedline())
      assertFalse(GCDiagnostics.isMemoryRedline(0))
    }
  }

  @Test def allocStallSummaryAndReactiveDeadlineControls(): Unit = {
    import scala.concurrent.duration._

    val compatSnap =
      new GCDiagnostics.AllocStallSnapshot(1L, 10L, 5L, 4L, 2L, 3L, 1L)
    assertEquals(0L, compatSnap.timeoutCount)
    assertEquals(6L, compatSnap.totalOffCpuNanos)
    assertTrue(compatSnap.toString.contains("timeouts=0"))

    assertFalse(GCDiagnostics.isAllocStallTimeout(null))
    assertFalse(GCDiagnostics.isAllocStallTimeout(new RuntimeException("boom")))
    assertFalse(
      GCDiagnostics.isAllocStallTimeout(
        new OutOfMemoryError("Scala Native heap space")
      )
    )
    assertTrue(
      GCDiagnostics.isAllocStallTimeout(
        new OutOfMemoryError("Allocation stall timeout exceeded")
      )
    )

    val stallOpt = GCDiagnostics.allocStallSnapshot()
    if (isHelix) {
      assertTrue(stallOpt.isDefined)
      assertTrue(stallOpt.get.timeoutCount >= 0L)

      assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
      assertFalse(GCDiagnostics.isThreadAllocStallExempt())

      val res = GCDiagnostics.withAllocTimeout(3.seconds) {
        val outerDeadline = GCDiagnostics.getAllocDeadlineNanos()
        assertTrue(outerDeadline > 0L)
        // Nested wider timeout must NOT widen outer deadline.
        GCDiagnostics.withAllocTimeout(10.seconds) {
          assertEquals(outerDeadline, GCDiagnostics.getAllocDeadlineNanos())
        }
        // Nested tighter timeout must narrow and then restore outer deadline.
        GCDiagnostics.withAllocTimeout(500.millis) {
          val innerDeadline = GCDiagnostics.getAllocDeadlineNanos()
          assertTrue(innerDeadline > 0L && innerDeadline <= outerDeadline)
        }
        assertEquals(outerDeadline, GCDiagnostics.getAllocDeadlineNanos())
        42
      }
      assertEquals(42, res)
      assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())

      // Escaping stall-timeout OOM must keep outer deadline disarmed (one-shot).
      GCDiagnostics.setAllocTimeoutNanos(5.seconds.toNanos)
      assertTrue(GCDiagnostics.getAllocDeadlineNanos() > 0L)
      var caughtTimeout = false
      try {
        GCDiagnostics.withAllocTimeout(2.seconds) {
          throw new OutOfMemoryError("Allocation stall timeout exceeded")
        }
      } catch {
        case e: OutOfMemoryError if GCDiagnostics.isAllocStallTimeout(e) =>
          caughtTimeout = true
          assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
      }
      assertTrue(caughtTimeout)
      assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())

      // Thread exemption scoping & nesting.
      GCDiagnostics.withAllocStallExempt {
        assertTrue(GCDiagnostics.isThreadAllocStallExempt())
        GCDiagnostics.withAllocStallExempt {
          assertTrue(GCDiagnostics.isThreadAllocStallExempt())
        }
        assertTrue(GCDiagnostics.isThreadAllocStallExempt())
      }
      assertFalse(GCDiagnostics.isThreadAllocStallExempt())
    } else {
      assertTrue(stallOpt.isEmpty)
      assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
      assertFalse(GCDiagnostics.isThreadAllocStallExempt())
      assertEquals(7, GCDiagnostics.withAllocTimeout(1.second)(7))
      assertEquals(9, GCDiagnostics.withAllocStallExempt(9))
    }
  }
}
