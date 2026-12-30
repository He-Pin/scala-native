package scala.scalanative.runtime.gc

import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.AtomicInteger

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.GCDiagnostics

class NativeThreadSpawnPinningTest {

  @Test def shortLivedNativeThreadsDoNotPermanentlyPinRegionsUnderHelixGC()
      : Unit = {
    if (!LinktimeInfo.isMultithreadingEnabled) {
      return
    }

    // Warm up thread creation path before taking baseline pin snapshot.
    val warm = new Thread(() => ())
    warm.start()
    warm.join(5000L)
    System.gc()
    val beforePins = GCDiagnostics.explicitPinnedRegions()

    val batches = 20
    val threadsPerBatch = 6
    val completed = new AtomicInteger(0)

    var b = 0
    while (b < batches) {
      val latch = new CountDownLatch(threadsPerBatch)
      val ts = new scala.Array[Thread](threadsPerBatch)
      var i = 0
      while (i < threadsPerBatch) {
        val id = b * threadsPerBatch + i
        val t = new Thread(() => {
          val scratch = new scala.Array[Byte](1024)
          scratch(0) = id.toByte
          if ((id & 7) == 0) {
            System.gc()
          }
          completed.incrementAndGet()
          latch.countDown()
        })
        ts(i) = t
        t.start()
        i += 1
      }
      // Also trigger GC on the spawner thread while children start/exit.
      if ((b & 3) == 0) {
        System.gc()
      }
      latch.await()
      var j = 0
      while (j < threadsPerBatch) {
        ts(j).join(5000L)
        j += 1
      }
      b += 1
    }

    assertEquals(batches * threadsPerBatch, completed.get())
    System.gc()

    val afterPins = GCDiagnostics.explicitPinnedRegions()
    if (LinktimeInfo.gc.isHelix) {
      assertTrue(
        "Helix GC must report explicitPinnedRegions",
        beforePins.isDefined && afterPins.isDefined
      )
      val before = beforePins.get
      val after = afterPins.get
      assertEquals(
        s"Transient pinned regions must return to 0 after thread storm: $after",
        0L,
        after.transientRegions
      )
      assertTrue(
        s"Spawning 120 short-lived NativeThreads must not permanently pin regions (before=$before, after=$after)",
        after.permanentRegions <= before.permanentRegions
      )
    }
  }
}
