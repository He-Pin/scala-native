package scala.scalanative.runtime.gc

import java.lang.ref.WeakReference
import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.AtomicInteger

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.{GC, GCDiagnostics, Intrinsics}
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

object HelixInteropPinStableRefTest {

  final class CallbackState(val id: Int, var counter: Int, val tag: String)

  // Non-capturing C function pointer receiving a Scala object via StableRef
  // `void *userdata` across moving GC cycles.
  val cCallback: CFuncPtr1[CVoidPtr, CInt] =
    CFuncPtr1.fromScalaFunction { (userdata: CVoidPtr) =>
      val ref = StableRef.fromCVoidPtr[CallbackState](userdata)
      val state = ref.get
      state.counter += 1
      state.id + state.counter + state.tag.length
    }
}

class HelixInteropPinStableRefTest {
  import HelixInteropPinStableRefTest._

  private def explicitPins(): GCDiagnostics.ExplicitPinSnapshot =
    GCDiagnostics.explicitPinnedRegions().getOrElse {
      fail("Expected explicitPinnedRegions support on Helix GC")
      null
    }

  private def allocateChurn(iters: Int): Long = {
    var acc = 0L
    var i = 0
    while (i < iters) {
      val arr = new Array[Byte](2048)
      arr(0) = (i & 0x7f).toByte
      acc += arr(0)
      i += 1
    }
    acc
  }

  @noinline private def createDetachedStableRef(
      id: Int
  ): (CVoidPtr, WeakReference[CallbackState]) = {
    val state = new CallbackState(id, 10, s"payload-$id")
    val weak = new WeakReference(state)
    val ref = StableRef.create(state)
    (ref.asCVoidPtr, weak)
  }

  @Test def usePinnedKeepsArrayFixedAndReleasesOnExit(): Unit = {
    val bytes = Array.tabulate[Byte](128)(i => (i ^ 0x5a).toByte)
    var escaped: Pinned[Array[Byte]] = null

    val sum = usePinned(bytes) { pinned =>
      escaped = pinned
      val baseAddr = pinned.addressOf
      val elem0: Ptr[Byte] = pinned.addressOfElement(0)
      val elem64: Ptr[Byte] = pinned.addressOfElement(64)

      assertFalse(pinned.isUnpinned)
      assertSame(bytes, pinned.get)

      // Trigger GC + heap churn while transiently pinned: native pointers
      // must remain valid and unchanged.
      allocateChurn(512)
      System.gc()
      assertEquals(baseAddr, pinned.addressOf)
      assertEquals(elem0, pinned.addressOfElement(0))
      assertEquals(elem64, pinned.addressOfElement(64))

      // Mutate through native Ptr[Byte] and verify Scala array observes it.
      elem0(0) = 0x77.toByte
      elem64(0) = 0x33.toByte
      assertEquals(0x77.toByte, bytes(0))
      assertEquals(0x33.toByte, bytes(64))

      (elem0(0) & 0xff) + (elem64(0) & 0xff)
    }

    assertEquals(0x77 + 0x33, sum)
    assertTrue(escaped.isUnpinned)
    // Idempotent double-unpin must be a safe no-op.
    escaped.unpin()
    escaped.unpin()

    var threwOnGet = false
    try {
      escaped.get: Unit
    } catch {
      case _: IllegalStateException => threwOnGet = true
    }
    assertTrue("Expected IllegalStateException after unpin", threwOnGet)

    var threwOnAddr = false
    try {
      escaped.addressOf: Unit
    } catch {
      case _: IllegalStateException => threwOnAddr = true
    }
    assertTrue("Expected IllegalStateException on addressOf", threwOnAddr)

    // Exception-safety check: throwing inside usePinned must still unpin.
    var exPinned: Pinned[Array[Int]] = null
    var caught = false
    try {
      val ints = Array(1, 2, 3, 4)
      usePinned(ints) { p =>
        exPinned = p
        assertEquals(3, p.addressOfElement(2)(0))
        throw new RuntimeException("expected-unpin-on-throw")
      }
    } catch {
      case ex: RuntimeException if ex.getMessage == "expected-unpin-on-throw" =>
        caught = true
    }
    assertTrue(caught)
    assertNotNull(exPinned)
    assertTrue(exPinned.isUnpinned)

    // Null argument check.
    var threwNull = false
    try {
      Pinned.create[AnyRef](null): Unit
    } catch {
      case _: NullPointerException => threwNull = true
    }
    assertTrue(threwNull)
  }

  @Test def usePinnedDoesNotPermanentlyPinHelixRegions(): Unit = {
    if (!LinktimeInfo.gc.isHelix) return

    allocateChurn(256)
    scrubStack()
    System.gc()
    System.gc()
    val baselinePins = explicitPins()

    var i = 0
    while (i < 160) {
      val buf = new Array[Byte](16384)
      usePinned(buf) { p =>
        p.addressOfElement(0)(0) = (i & 0x7f).toByte
        assertEquals((i & 0x7f).toByte, buf(0))
        if (i == 0) {
          val during = explicitPins()
          assertTrue(
            "Active usePinned scope must register >= 1 transient pinned region",
            during.transientRegions >= 1L
          )
        }
      }
      i += 1
    }

    scrubStack()
    System.gc()
    System.gc()
    val afterPins = explicitPins()
    assertTrue(
      s"Transient usePinned leaked permanent pinned regions: " +
        s"before=${baselinePins.permanentRegions} after=${afterPins.permanentRegions}",
      afterPins.permanentRegions <= baselinePins.permanentRegions
    )
    assertEquals(
      "Transient usePinned leaked scoped transient pinned regions",
      0L,
      afterPins.transientRegions
    )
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

  @noinline private def isWeakAlive(w: WeakReference[_]): Boolean =
    w.get() ne null

  @noinline private def isWeakCleared(w: WeakReference[_]): Boolean =
    w.get() eq null

  @noinline private def exerciseAndDisposeStableRef(
      userdata: CVoidPtr,
      weak: WeakReference[CallbackState]
  ): Unit = {
    // Force multiple GC cycles and allocation churn so Helix relocates the
    // target across Young -> Survivor -> Old while ONLY StableRef roots it.
    var round = 0
    while (round < 5) {
      allocateChurn(512)
      System.gc()
      val res = cCallback(userdata)
      val expectedLen = "payload-42".length
      assertEquals(42 + 11 + round + expectedLen, res)
      round += 1
    }
    assertTrue(
      "StableRef target must remain reachable before dispose",
      isWeakAlive(weak)
    )

    val ref = StableRef.fromCVoidPtr[CallbackState](userdata)
    assertEquals(15, ref.get.counter)

    // Dispose + idempotent double-dispose.
    ref.dispose()
    ref.dispose()

    var threwDisposed = false
    try {
      ref.get: Unit
    } catch {
      case _: IllegalStateException => threwDisposed = true
    }
    assertTrue("Expected IllegalStateException after dispose", threwDisposed)
  }

  @noinline private def runMultiBlockAndMtStress(): Unit = {
    // Allocate > 128 live StableRefs spanning >= 3 64-slot blocks.
    val count = 160
    val ptrs = Array.tabulate[CVoidPtr](count) { i =>
      StableRef.create(new CallbackState(i, 0, s"s$i")).asCVoidPtr
    }
    allocateChurn(512)
    System.gc()

    var i = 0
    while (i < count) {
      val r = StableRef.fromCVoidPtr[CallbackState](ptrs(i))
      assertEquals(i, r.get.id)
      r.dispose()
      i += 1
    }

    if (LinktimeInfo.isMultithreadingEnabled) {
      val threadCount = 4
      val completed = new AtomicInteger(0)
      val threads = Array.tabulate(threadCount) { tid =>
        val t = new Thread(
          new Runnable {
            override def run(): Unit = {
              var iter = 0
              while (iter < 120) {
                val arr = new Array[Long](32)
                arr(0) = (tid * 1000 + iter).toLong
                usePinned(arr) { p =>
                  assertEquals(
                    (tid * 1000 + iter).toLong,
                    p.addressOfElement(0)(0)
                  )
                }
                val sr = StableRef.create(new CallbackState(tid, iter, "mt"))
                val check = cCallback(sr.asCVoidPtr)
                assertEquals(tid + iter + 1 + 2, check)
                sr.dispose()
                iter += 1
              }
              completed.incrementAndGet()
            }
          },
          s"pin-stableref-mt-$tid"
        )
        t.start()
        t
      }
      allocateChurn(512)
      System.gc()
      threads.foreach(_.join())
      assertEquals(threadCount, completed.get())
    }
  }

  @Test def stableRefSurvivesGcMovesWithoutPinningAndCollectsOnDispose()
      : Unit = {
    val (userdata, weak) = createDetachedStableRef(42)

    exerciseAndDisposeStableRef(userdata, weak)
    scrubStack()

    // Null checks.
    var threwNullCreate = false
    try {
      StableRef.create[AnyRef](null): Unit
    } catch {
      case _: NullPointerException => threwNullCreate = true
    }
    assertTrue(threwNullCreate)

    var threwNullFrom = false
    try {
      StableRef.fromCVoidPtr[AnyRef](null): Unit
    } catch {
      case _: NullPointerException => threwNullFrom = true
    }
    assertTrue(threwNullFrom)

    // After dispose (and leaving the helper frame that dereferenced `ref.get`),
    // the target should become collectable on subsequent GC cycles (skip under
    // non-collecting None GC).
    if (!LinktimeInfo.gc.isNone) {
      var cleared = false
      var attempt = 0
      while (attempt < 12 && !cleared) {
        allocateChurn(512)
        scrubStack()
        System.gc()
        if (isWeakCleared(weak)) {
          cleared = true
        }
        attempt += 1
      }
      assertTrue(
        "Disposed StableRef target should be collected by GC",
        cleared
      )
    }
  }

  @Test def platformThreadsPinNoRegions(): Unit =
    if (LinktimeInfo.gc.isHelix && LinktimeInfo.isMultithreadingEnabled) {
      val threadCount = 8
      val completed = new AtomicInteger(0)
      def startThread(
          tid: Int,
          running: CountDownLatch,
          finish: CountDownLatch
      ): Thread = {
        val thread = new Thread(
          () => {
            running.countDown()
            finish.await()
            if (Thread.currentThread().getName() == s"pin-free-$tid")
              completed.incrementAndGet(): Unit
          },
          s"pin-free-$tid"
        )
        thread.start()
        thread
      }
      // Modules are pinned for good: load those that a thread needs to wait and
      // to go on first
      val warmedUp = new CountDownLatch(1)
      val goOn = new CountDownLatch(1)
      val first = startThread(0, warmedUp, goOn)
      warmedUp.await()
      Thread.sleep(20)
      goOn.countDown()
      first.join()
      allocateChurn(2048)
      scrubStack()
      System.gc()
      System.gc()
      val before = explicitPins()
      val running = new CountDownLatch(threadCount)
      val finish = new CountDownLatch(1)
      var threads = List.empty[Thread]
      try {
        (1 to threadCount).foreach { tid =>
          // Spread the threads over the heap
          allocateChurn(1024)
          threads = startThread(tid, running, finish) :: threads
        }
        running.await()
        allocateChurn(2048)
        System.gc()
        System.gc()
        val during = explicitPins()
        assertTrue(
          "Running platform threads pinned regions: " +
            s"before=${before.permanentRegions} " +
            s"during=${during.permanentRegions}",
          during.permanentRegions <= before.permanentRegions
        )
      } finally {
        finish.countDown()
        threads.foreach(_.join())
      }
      assertEquals(threadCount + 1, completed.get())
    }

  @Test def stableRefMultiBlockAndConcurrentStress(): Unit = {
    val baselinePins =
      if (LinktimeInfo.gc.isHelix) {
        // Modules are pinned for good: load those that the stress needs first
        runMultiBlockAndMtStress()
        allocateChurn(2048)
        scrubStack()
        System.gc()
        System.gc()
        Some(explicitPins())
      } else None

    runMultiBlockAndMtStress()
    scrubStack()

    if (LinktimeInfo.gc.isHelix) {
      // Trigger fresh post-stress Young + Old GC cycles after all worker
      // threads and their transient usePinned scopes have exited, then verify
      // zero leaked permanent or transient scoped pinned regions heap-wide.
      allocateChurn(2048)
      scrubStack()
      System.gc()
      System.gc()
      val base = baselinePins.get
      val after = explicitPins()
      assertTrue(
        s"StableRef + usePinned leaked permanent pinned regions: " +
          s"before=${base.permanentRegions} after=${after.permanentRegions}",
        after.permanentRegions <= base.permanentRegions
      )
      assertEquals(
        "StableRef + usePinned leaked scoped transient pinned regions",
        0L,
        after.transientRegions
      )
    }
  }
}
