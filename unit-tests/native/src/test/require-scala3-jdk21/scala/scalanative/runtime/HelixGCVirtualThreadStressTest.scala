package scala.scalanative.runtime

import java.lang.ref.WeakReference
import java.util.concurrent.atomic.{AtomicInteger, AtomicReference}
import java.util.concurrent.{
  ConcurrentHashMap, CountDownLatch, Executors, TimeUnit
}

import org.junit.Assert._
import org.junit.Assume.assumeTrue
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.meta.LinktimeInfo

/** End-to-end stress test exercising Helix GC under realistic long-running
 *  online service patterns:
 *    - High-rate allocation across many virtual threads (continuations +
 *      carrier migration)
 *    - Concurrent AtomicReference CAS, synchronized monitors, identityHashCode
 *      pinning
 *    - ObjectArray System.arraycopy / clone barriers
 *    - WeakReference clearing & survival
 *    - String.intern & ConcurrentHashMap concurrent graph mutation
 */
class HelixGCVirtualThreadStressTest {
  import HelixGCVirtualThreadStressTest._

  @Test def onlineVirtualThreadsAllocationAndCompaction(): Unit = {
    AssumesHelper.assumeSupportsVirtualThreads()
    assumeTrue("Helix GC stress test", LinktimeInfo.gc.isHelix)

    val numVTs = 32
    val itersPerVT = 300
    val sharedMap = new ConcurrentHashMap[Int, PayloadNode]()
    val sharedAtom = new AtomicReference[PayloadNode](
      new PayloadNode(-1, "root", null)
    )
    val failure = new AtomicReference[java.lang.Throwable](null)
    val completed = new AtomicInteger(0)
    val latch = new CountDownLatch(numVTs)

    // Pin one sentinel object via identityHashCode and verify its hash stays stable.
    val sentinel = new PayloadNode(4242, "sentinel", null)
    val sentinelHash = System.identityHashCode(sentinel)

    val executor = Executors.newVirtualThreadPerTaskExecutor()
    try {
      var t = 0
      while (t < numVTs) {
        val tid = t
        executor.submit(new Runnable {
          def run(): Unit = {
            try {
              val arr = new scala.Array[PayloadNode](16)
              var i = 0
              while (i < itersPerVT && failure.get() == null) {
                val id = tid * 10000 + i
                val child = new PayloadNode(id + 1, s"child-$id", null)
                val node = new PayloadNode(id, s"node-$id", child)
                // Generate short-lived garbage to drive frequent Young + Old GCs
                val trash = new scala.Array[Byte](2048)
                trash(0) = (i & 0x7f).toByte

                arr(i & 15) = node
                if ((i & 7) == 0) {
                  // Exercise ObjectArray System.arraycopy & clone barriers
                  val dst = new scala.Array[PayloadNode](16)
                  System.arraycopy(arr, 0, dst, 0, 16)
                  val cloned = dst.clone()
                  val check = cloned(i & 15)
                  assertEquals(id, check.id)
                  assertEquals(id + 1, check.child.id)
                }

                // Exercise ConcurrentHashMap & AtomicReference CAS under concurrent copying
                sharedMap.put(tid * 16 + (i & 15), node)
                val prev = sharedAtom.get()
                sharedAtom.compareAndSet(prev, node)

                // Exercise synchronized monitor & virtual-thread yielding across carriers
                if ((i & 15) == 0) {
                  sentinel.synchronized {
                    assertEquals(
                      sentinelHash,
                      System.identityHashCode(sentinel)
                    )
                  }
                  Thread.`yield`()
                }
                i += 1
              }
              completed.incrementAndGet()
            } catch {
              case e: java.lang.Throwable =>
                failure.compareAndSet(null, e)
            } finally {
              latch.countDown()
            }
          }
        })
        t += 1
      }

      assertTrue(
        "virtual threads completed in time",
        latch.await(60, TimeUnit.SECONDS)
      )
      if (failure.get() != null) throw failure.get()
      assertEquals(numVTs, completed.get())
      assertEquals(sentinelHash, System.identityHashCode(sentinel))

      // Verify surviving entries in sharedMap after explicit collection
      System.gc()
      assertTrue(sharedMap.size() > 0)
      val it = sharedMap.values().iterator()
      while (it.hasNext()) {
        val n = it.next()
        assertNotNull(n.child)
        assertEquals(n.id + 1, n.child.id)
        assertEquals(s"node-${n.id}", n.label)
      }
    } finally {
      executor.close()
    }
  }

  @Test def weakReferenceAndStringInternUnderHelix(): Unit = {
    assumeTrue("Helix GC test", LinktimeInfo.gc.isHelix)

    val strong = new PayloadNode(777, "strong", null)
    val wrStrong = new WeakReference(strong)
    val wrWeak = makeWeakNodeOnFinishedThread()
    var collections = 0
    while (collections < 2 || (wrWeak.get() != null && collections < 20)) {
      System.gc()
      collections += 1
    }

    assertSame(strong, wrStrong.get())
    // String.intern must work cleanly with Helix GC
    val s1 = new String(scala.Array('j', 'a', 'd', 'e', '_', 'g', 'c')).intern()
    val s2 = new String(scala.Array('j', 'a', 'd', 'e', '_', 'g', 'c')).intern()
    assertTrue("interned strings share identity", s1 eq s2)
    assertNull("weakly referenced object should be cleared", wrWeak.get())
    GC.reachabilityFence(strong)
  }

  // Stacks are scanned conservatively, so a word left behind by a frame that has
  // already returned can keep the node alive. The node is therefore created on a
  // thread which has finished, and whose stack is gone, before the collections.
  private def makeWeakNodeOnFinishedThread(): WeakReference[PayloadNode] = {
    val result = new AtomicReference[WeakReference[PayloadNode]]()
    val thread = new Thread(new Runnable {
      override def run(): Unit =
        result.set(new WeakReference(new PayloadNode(888, "ephemeral", null)))
    })
    thread.start()
    thread.join()
    result.get()
  }

  @Test def compactObjectHeadersAndContendedLazyValsUnderHelix(): Unit = {
    AssumesHelper.assumeSupportsVirtualThreads()
    assumeTrue("Helix GC test", LinktimeInfo.gc.isHelix)

    // Allocate back-to-back 8-byte Object instances (Compact Object Headers),
    // lock a subset with lightweight and contended monitors across virtual
    // threads, and verify contended lazy val initialization while Young & Old
    // GCs evacuate adjacent 8-byte objects.
    val objects = scala.Array.fill(256)(new Object())
    val holder = new LazyPayloadHolder()
    val vts = 16
    val latch = new CountDownLatch(vts)
    val err = new AtomicReference[java.lang.Throwable](null)

    var t = 0
    while (t < vts) {
      val idx = t
      Thread
        .ofVirtual()
        .start(() => {
          try {
            // Contend on lazy val across virtual threads while allocating garbage
            val computed = holder.expensiveLazy
            assertEquals(499500, computed.id)
            var k = 0
            while (k < 64) {
              val lockObj = objects((idx + k) & 31)
              lockObj.synchronized {
                val garbage = new scala.Array[Object](32)
                garbage(0) = new Object()
                assertNotNull(garbage(0))
              }
              k += 1
            }
          } catch {
            case e: java.lang.Throwable => err.compareAndSet(null, e)
          } finally {
            latch.countDown()
          }
        })
      t += 1
    }

    assertTrue(latch.await(60, TimeUnit.SECONDS))
    if (err.get() != null) throw err.get()
    System.gc()
    var j = 0
    while (j < objects.length) {
      assertNotNull(objects(j))
      assertEquals(classOf[Object], objects(j).getClass())
      j += 1
    }
    assertEquals(499500, holder.expensiveLazy.id)
  }

  @Test def virtualThreadAllocDeadlineIsolationAndFallbackImmutability()
      : Unit = {
    AssumesHelper.assumeSupportsVirtualThreads()
    assumeTrue("Helix GC test", LinktimeInfo.gc.isHelix)

    // 1. Preallocated OutOfMemory fallback singletons must reject suppressed/cause/stack mutations.
    val heapFallback: OutOfMemoryError =
      try { OutOfMemory.throwFallback(); null }
      catch { case e: OutOfMemoryError => e }
    val stallFallback: OutOfMemoryError =
      try { OutOfMemory.throwStallTimeoutFallback(); null }
      catch { case e: OutOfMemoryError => e }

    assertNotNull(heapFallback)
    assertNotNull(stallFallback)
    assertFalse(heapFallback eq stallFallback)
    assertFalse(GCDiagnostics.isAllocStallTimeout(heapFallback))
    assertTrue(GCDiagnostics.isAllocStallTimeout(stallFallback))

    List(heapFallback, stallFallback).foreach { singleton =>
      singleton.addSuppressed(new RuntimeException("suppressed-retention-leak"))
      assertSame(
        singleton,
        singleton.initCause(new RuntimeException("cause-leak"))
      )
      assertSame(singleton, singleton.fillInStackTrace())
      singleton.setStackTrace(
        scala.Array(
          new StackTraceElement("LeakCls", "leakMethod", "Leak.scala", 1)
        )
      )
      assertEquals(0, singleton.getSuppressed().length)
      assertNull(singleton.getCause())
      assertEquals(0, singleton.getStackTrace().length)
    }

    // 2. VirtualThread mount/unmount isolation of packed deadline + exemption context.
    val numVTs = 24
    val latch = new CountDownLatch(numVTs)
    val failure = new AtomicReference[java.lang.Throwable](null)
    val executor = Executors.newVirtualThreadPerTaskExecutor()
    try {
      var idx = 0
      while (idx < numVTs) {
        val mode = idx % 3
        val timeoutNs = (2000L + idx * 100L) * 1000000L
        executor.submit(new Runnable {
          def run(): Unit = {
            try {
              assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
              assertFalse(GCDiagnostics.isThreadAllocStallExempt())
              if (mode == 0) {
                // Unarmed VT: must never inherit another VT's deadline or exemption across carrier hops.
                var step = 0
                while (step < 12) {
                  assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
                  assertFalse(GCDiagnostics.isThreadAllocStallExempt())
                  Thread.sleep(1)
                  Thread.`yield`()
                  step += 1
                }
              } else if (mode == 1) {
                GCDiagnostics.withAllocTimeoutNanos(timeoutNs) {
                  val expected = GCDiagnostics.getAllocDeadlineNanos()
                  assertTrue(expected > 0L)
                  var step = 0
                  while (step < 12) {
                    assertEquals(
                      expected,
                      GCDiagnostics.getAllocDeadlineNanos()
                    )
                    assertFalse(GCDiagnostics.isThreadAllocStallExempt())
                    Thread.sleep(1)
                    Thread.`yield`()
                    step += 1
                  }
                }
                assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
              } else {
                GCDiagnostics.withAllocStallExempt {
                  val armed = GCDiagnostics.setAllocTimeoutNanos(timeoutNs)
                  assertTrue(armed > 0L)
                  var step = 0
                  while (step < 12) {
                    assertTrue(GCDiagnostics.isThreadAllocStallExempt())
                    assertEquals(armed, GCDiagnostics.getAllocDeadlineNanos())
                    Thread.sleep(1)
                    Thread.`yield`()
                    step += 1
                  }
                  GCDiagnostics.clearAllocDeadline()
                }
                assertFalse(GCDiagnostics.isThreadAllocStallExempt())
                assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
              }
            } catch {
              case t: java.lang.Throwable => failure.compareAndSet(null, t)
            } finally {
              latch.countDown()
            }
          }
        })
        idx += 1
      }
      assertTrue(latch.await(60, TimeUnit.SECONDS))
      if (failure.get() != null) throw failure.get()
      assertEquals(0L, GCDiagnostics.getAllocDeadlineNanos())
      assertFalse(GCDiagnostics.isThreadAllocStallExempt())
    } finally {
      executor.close()
    }
  }
}

object HelixGCVirtualThreadStressTest {
  final class PayloadNode(
      val id: Int,
      val label: String,
      val child: PayloadNode
  )

  final class LazyPayloadHolder {
    lazy val expensiveLazy: PayloadNode = {
      Thread.`yield`()
      var sum = 0
      var i = 0
      while (i < 1000) {
        sum += i
        i += 1
      }
      new PayloadNode(sum, s"lazy-$sum", null)
    }
  }
}
