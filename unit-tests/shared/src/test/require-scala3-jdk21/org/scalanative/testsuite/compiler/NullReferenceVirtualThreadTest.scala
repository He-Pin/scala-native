package org.scalanative.testsuite.compiler

import java.util.concurrent.atomic.AtomicInteger

import org.junit.Assert._
import org.junit._

import scala.scalanative.junit.utils.AssumesHelper

object NullReferenceVirtualThreadTest {
  @BeforeClass def checkRuntime(): Unit =
    AssumesHelper.assumeSupportsVirtualThreads()
}

/** Like NullReferenceTest, on stacks that move between carrier threads. */
class NullReferenceVirtualThreadTest {
  import NullReferenceTest._

  @Test def caughtBetweenYields(): Unit = {
    val caught = new AtomicInteger
    val kept = new AtomicInteger
    val threads = Seq.tabulate(32) { t =>
      Thread.ofVirtual().start { () =>
        val mine = new Fields(t)
        var i = 0
        while (i < 200) {
          val f = hide(if (i % 2 == 0) null else mine)
          try f.long += 1
          catch {
            case _: NullPointerException =>
              Thread.`yield`()
              caught.incrementAndGet()
          }
          Thread.`yield`()
          i += 1
        }
        if (mine.int == t && mine.long == 100L) kept.incrementAndGet()
      }
    }
    threads.foreach(_.join())
    assertEquals(3200, caught.get())
    assertEquals(32, kept.get())
  }
}
