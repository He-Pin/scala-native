package scala.scalanative.runtime

import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.AtomicInteger

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.meta.LinktimeInfo

class LazyValsPinningNativeTest {

  private final class ContendedHolder(val id: Int, gate: CountDownLatch) {
    val initCount = new AtomicInteger(0)

    lazy val first: Int = {
      initCount.incrementAndGet()
      // Force the second thread onto the `wait4Notification` / `getMonitor`
      // contention slow path and trigger heap allocation while waiting.
      gate.countDown()
      val scratch = new scala.Array[Byte](512)
      scratch(0) = id.toByte
      Thread.`yield`()
      id * 3 + 1
    }

    lazy val second: Int = {
      id * 5 + 2
    }
  }

  private object StaticLazyHolder {
    val initCount = new AtomicInteger(0)
    lazy val value: Int = {
      initCount.incrementAndGet()
      424242
    }
  }

  @Test def contendedLazyValsDoNotPermanentlyPinRegionsUnderHelixGC(): Unit = {
    // Also verify static module lazy val (off-heap .bss/.data bitmap).
    assertEquals(424242, StaticLazyHolder.value)
    assertEquals(1, StaticLazyHolder.initCount.get())

    if (!LinktimeInfo.isMultithreadingEnabled) {
      val gate = new CountDownLatch(1)
      val h = new ContendedHolder(7, gate)
      assertEquals(22, h.first)
      assertEquals(37, h.second)
      assertEquals(1, h.initCount.get())
      return
    }

    val rounds = 400
    val workers = 4
    val holders = new scala.Array[ContendedHolder](rounds)
    val startBarrier = new CountDownLatch(workers)
    val roundGates = scala.Array.tabulate(rounds)(_ => new CountDownLatch(1))
    val done = new CountDownLatch(workers)
    val errors = new AtomicInteger(0)

    @volatile var currentIdx = -1
    val threads = scala.Array.tabulate(workers) { wid =>
      val t = new Thread(() => {
        startBarrier.countDown()
        var lastSeen = -1
        var running = true
        while (running) {
          val idx = currentIdx
          if (idx == rounds) {
            running = false
          } else if (idx >= 0 && idx != lastSeen) {
            lastSeen = idx
            val h = holders(idx)
            if (h != null) {
              if (wid == 0) {
                val v1 = h.first
                val v2 = h.second
                if (v1 != idx * 3 + 1 || v2 != idx * 5 + 2) {
                  errors.incrementAndGet()
                }
              } else {
                // Spin briefly until initializer enters `first` to maximize
                // `wait4Notification` + `setFlag` monitor contention.
                roundGates(idx).await()
                val v1 = h.first
                val v2 = h.second
                if (v1 != idx * 3 + 1 || v2 != idx * 5 + 2) {
                  errors.incrementAndGet()
                }
              }
            }
          } else {
            Thread.onSpinWait()
          }
        }
        done.countDown()
      })
      t.setDaemon(true)
      t.start()
      t
    }

    // Wait for worker threads to start BEFORE capturing baseline pin counts so
    // this test isolates `LazyVals.getMonitor` from thread creation.
    startBarrier.await()
    // Warm up LazyValsState.monitors before baseline snapshot.
    val warmGate = new CountDownLatch(1)
    val warm = new ContendedHolder(0, warmGate)
    assertEquals(1, warm.first)
    System.gc()
    val beforePins = GCDiagnostics.explicitPinnedRegions()

    var i = 0
    while (i < rounds) {
      val h = new ContendedHolder(i, roundGates(i))
      holders(i) = h
      currentIdx = i
      // Main thread also contends on `h.first` and periodically triggers GC
      // so objects relocate across Young/Old generations.
      val v = h.first
      assertEquals(i * 3 + 1, v)
      assertEquals(i * 5 + 2, h.second)
      // Wait until initializer released gate and finished.
      roundGates(i).await()
      assertEquals(1, h.initCount.get())
      if ((i % 50) == 49) {
        System.gc()
      }
      holders(i) = null
      i += 1
    }

    currentIdx = rounds
    done.await()
    threads.foreach(_.join(5000L))
    assertEquals(0, errors.get())

    System.gc()
    val afterPins = GCDiagnostics.explicitPinnedRegions()
    if (LinktimeInfo.gc.isHelix) {
      assertTrue(
        "Helix GC must report explicitPinnedRegions",
        beforePins.isDefined && afterPins.isDefined
      )
      val before = beforePins.get
      val after = afterPins.get
      assertTrue(
        s"Contended LazyVals must not permanently pin regions (before=$before, after=$after)",
        after.permanentRegions <= before.permanentRegions
      )
    }
  }

  private final class IndependentFieldsDeadlockTestHolder {
    lazy val inner: Int = 12345

    lazy val outer: Int = {
      // Classic Scala 2 `this.synchronized` deadlock pattern: initializing
      // `outer` awaits another thread reading an independent lazy val `inner`
      // on the SAME object instance (`this`). Under unified per-field LazyVals
      // this MUST complete without deadlock.
      var observed = 0
      val worker = new Thread(() => {
        observed = inner
      })
      worker.setDaemon(true)
      worker.start()
      worker.join(10000L)
      assertFalse(
        "Worker reading independent sibling lazy val deadlocked",
        worker.isAlive()
      )
      observed + 1
    }
  }

  private final class ExceptionRollbackHolder(failGate: CountDownLatch) {
    val attempts = new AtomicInteger(0)

    lazy val flakyInt: Int = {
      val n = attempts.incrementAndGet()
      failGate.countDown()
      if (n == 1) {
        // Hold briefly so waiters escalate `1 -> 2` before rollback `2 -> 0`
        Thread.sleep(5L)
        throw new IllegalStateException("expected first-attempt failure")
      }
      777
    }
  }

  @Test def independentSiblingLazyValsOnSameObjectNeverDeadlock(): Unit = {
    if (!LinktimeInfo.isMultithreadingEnabled) return
    val holder = new IndependentFieldsDeadlockTestHolder()
    assertEquals(12346, holder.outer)
    assertEquals(12345, holder.inner)
  }

  @Test def contendedExceptionRollbackWakesAllWaitersAndRecovers(): Unit = {
    if (!LinktimeInfo.isMultithreadingEnabled) return
    var round = 0
    while (round < 20) {
      val gate = new CountDownLatch(1)
      val holder = new ExceptionRollbackHolder(gate)
      val workers = 4
      val done = new CountDownLatch(workers)
      val successes = new AtomicInteger(0)
      val failures = new AtomicInteger(0)
      val threads = scala.Array.tabulate(workers) { wid =>
        val t = new Thread(() => {
          try {
            if (wid > 0) gate.await()
            val v = holder.flakyInt
            if (v == 777) {
              successes.incrementAndGet()
              ()
            }
          } catch {
            case _: IllegalStateException =>
              failures.incrementAndGet()
              ()
          } finally {
            done.countDown()
          }
        })
        t.setDaemon(true)
        t.start()
        t
      }
      assertTrue(
        s"Contended exception rollback waiters timed out on round $round",
        done.await(10L, java.util.concurrent.TimeUnit.SECONDS)
      )
      threads.foreach(_.join(5000L))
      assertEquals(1, failures.get())
      assertEquals(workers - 1, successes.get())
      assertEquals(777, holder.flakyInt)
      round += 1
    }
  }
}
