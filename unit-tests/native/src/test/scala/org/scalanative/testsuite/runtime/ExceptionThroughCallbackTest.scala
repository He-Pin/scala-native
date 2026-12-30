package org.scalanative.testsuite.runtime

import java.lang.ref.WeakReference

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.unsafe._

/** An exception that leaves a callback crosses the C frame that called it, and
 *  has to reach the handler as the same object, with the frame of the handler
 *  intact, also when objects move meanwhile.
 *
 *  Kept out of the package `scala.scalanative.runtime`: functions there that C
 *  code can call are taken for hooks of the runtime, which enter managed code
 *  themselves.
 */
class ExceptionThroughCallbackTest {
  import ExceptionThroughCallbackTest._

  @Test def crossesPlainCall(): Unit = repeat(checkCaught(blocking = false))

  @Test def crossesBlockingCall(): Unit = repeat(checkCaught(blocking = true))

  @Test def runsFinalizersOnTheWay(): Unit =
    for (blocking <- Seq(false, true)) repeat {
      val steps = new StringBuilder()
      try {
        try call(blocking)
        finally {
          steps.append("inner ")
          // The exception in flight is not the one that this handler catches
          try throw new Boom(-1)
          catch { case e: Boom => assertEquals(-1, e.id) }
        }
        fail("the exception was lost")
      } catch {
        case e: Boom =>
          steps.append("outer")
          assertSame(thrown, e)
          e.check()
      }
      assertEquals("inner outer", steps.toString())
    }

  @Test def caughtExceptionsAreCollected(): Unit = {
    val count = 200
    val caught = Array.tabulate(count) { i =>
      catchWeakly(throughCallback = i % 2 == 1)
    }
    thrown = null
    // A stale stack slot or register may retain a few of them
    var retained = count
    var attempts = 0
    while (retained > count / 10 && attempts < 10) {
      System.gc()
      retained = caught.count(_.get() != null)
      attempts += 1
    }
    assertTrue(s"$retained of $count are retained", retained <= count / 10)
  }

  @Test def survivesConcurrentCollections(): Unit = {
    AssumesHelper.assumeMultithreadingIsEnabled()
    @volatile var done = false
    @volatile var sink: AnyRef = null
    val collector = new Thread(() =>
      while (!done) {
        sink = new Array[Byte](512)
        System.gc()
      }
    )
    collector.start()
    try
      for (_ <- 0 until 200) {
        checkCaught(blocking = false)
        checkCaught(blocking = true)
      }
    finally {
      done = true
      collector.join()
    }
  }
}

object ExceptionThroughCallbackTest {
  final class Boom(val id: Int) extends Exception("boom " + id) {
    private val payload = Array.fill(16)(id)
    def check(): Unit = {
      assertEquals("boom " + id, getMessage())
      payload.foreach(assertEquals(id, _))
    }
  }

  private var nextId = 0
  private var thrown: Boom = null

  private val throwing: CFuncPtr0[Unit] = () => {
    nextId += 1
    thrown = new Boom(nextId)
    throw thrown
  }

  private def repeat(body: => Unit): Unit = for (_ <- 0 until 50) body

  @noinline private def call(blocking: Boolean): Unit =
    if (blocking) Native.callBlocking(throwing)
    else Native.call(throwing)

  @noinline private def catchWeakly(
      throughCallback: Boolean
  ): WeakReference[Boom] =
    try {
      if (throughCallback) call(blocking = false)
      throw new Boom(0)
    } catch { case e: Boom => new WeakReference(e) }

  @noinline private def checkCaught(blocking: Boolean): Unit = {
    val locals = Array.tabulate(8)(i => "local " + i)
    try {
      call(blocking)
      fail("the exception was lost")
    } catch {
      case e: Boom =>
        assertSame(thrown, e)
        e.check()
    }
    for (i <- locals.indices) assertEquals("local " + i, locals(i))
  }

  @extern private object Native {
    @name("scalanative_test_call_callback")
    def call(fn: CFuncPtr0[Unit]): Unit = extern

    @blocking
    @name("scalanative_test_call_callback")
    def callBlocking(fn: CFuncPtr0[Unit]): Unit = extern
  }
}
