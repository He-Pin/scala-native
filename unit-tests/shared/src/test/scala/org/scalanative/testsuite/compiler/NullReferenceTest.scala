package org.scalanative.testsuite.compiler

import org.junit.Assert._
import org.junit.Test

import org.scalanative.testsuite.utils.AssertThrows.assertThrows
import org.scalanative.testsuite.utils.Platform

/** Uses of null, which the runtime may recognize by the fault of the access
 *  instead of a test before it.
 */
class NullReferenceTest {
  import NullReferenceTest._

  @Test def fieldsOfEveryWidth(): Unit = {
    val none = hide[Fields](null)
    assertThrows(classOf[NullPointerException], none.byte)
    assertThrows(classOf[NullPointerException], none.short)
    assertThrows(classOf[NullPointerException], none.int)
    assertThrows(classOf[NullPointerException], none.long)
    assertThrows(classOf[NullPointerException], none.float)
    assertThrows(classOf[NullPointerException], none.double)
    assertThrows(classOf[NullPointerException], none.ref)
    assertThrows(classOf[NullPointerException], none.volatileInt)
    assertThrows(classOf[NullPointerException], none.volatileRef)
    assertThrows(classOf[NullPointerException], none.byte = 1)
    assertThrows(classOf[NullPointerException], none.int = 1)
    assertThrows(classOf[NullPointerException], none.double = 1)
    assertThrows(classOf[NullPointerException], none.ref = "a")
    assertThrows(classOf[NullPointerException], none.ref = null)
    assertThrows(classOf[NullPointerException], none.volatileInt = 1)
    assertThrows(classOf[NullPointerException], none.volatileRef = "a")
    assertThrows(classOf[NullPointerException], none.int += 1)
  }

  @Test def callsAndArrays(): Unit = {
    assertThrows(classOf[NullPointerException], hide[Fields](null).last())
    val shapes = Array[Shape](new Square(2), new Circle(2), null)
    assertEquals(4, hide(shapes(0)).area())
    assertEquals(12, hide(shapes(1)).area())
    assertThrows(classOf[NullPointerException], hide(shapes(2)).area())
    assertThrows(classOf[NullPointerException], hide[AnyRef](null).toString())
    assertThrows(classOf[NullPointerException], hide[AnyRef](null).getClass())
    assertThrows(classOf[NullPointerException], hide[String](null).length())
    assertThrows(classOf[NullPointerException], hide[Array[Int]](null).length)
    assertThrows(classOf[NullPointerException], hide[Array[Int]](null)(3))
    assertThrows(classOf[NullPointerException], hide[Array[Long]](null)(3) = 1L)
    assertThrows(
      classOf[NullPointerException],
      hide[Array[AnyRef]](null)(1000000) = "a"
    )
  }

  // What was assigned before the exception is there in the handler.
  @Test def stateBeforeTheException(): Unit = {
    val nodes = Array.tabulate(10)(i => if (i == 7) null else new Fields(i))
    var sum = 0
    var steps = 0
    var last: Fields = null
    val thrown =
      try {
        var i = 0
        while (i < nodes.length) {
          steps = i
          sum += nodes(i).int
          last = nodes(i)
          last.ref = "seen " + i
          i += 1
        }
        false
      } catch { case _: NullPointerException => true }
    assertTrue(thrown)
    assertEquals(7, steps)
    assertEquals(21, sum)
    assertEquals(6, last.int)
    assertEquals("seen 6", last.ref)
  }

  // A store before the null access happens, and one after it does not.
  @Test def orderOfWrites(): Unit = {
    val seen = new Fields(0)
    def write(a: Fields, b: Fields): Unit = {
      a.int = 1
      b.int = 2
      a.long = 3L
    }
    assertThrows(classOf[NullPointerException], write(seen, hide(null)))
    assertEquals(1, seen.int)
    assertEquals(0L, seen.long)
    write(seen, seen)
    assertEquals(2, seen.int)
    assertEquals(3L, seen.long)
  }

  @Test def nestedHandlers(): Unit = {
    val log = new StringBuilder
    def inner(f: Fields): Int =
      try f.int
      catch { case _: IllegalStateException => -1 }
      finally log.append("inner;")
    def outer(f: Fields): Int =
      try inner(f)
      catch {
        case _: NullPointerException =>
          log.append("outer;")
          try hide[Fields](null).int
          catch { case _: NullPointerException => log.append("again;"); -2 }
      } finally log.append("done;")
    assertEquals(5, outer(new Fields(5)))
    assertEquals("inner;done;", log.toString)
    log.setLength(0)
    assertEquals(-2, outer(null))
    assertEquals("inner;outer;again;done;", log.toString)
  }

  @Test def listsThatEnd(): Unit = {
    var head: Fields = null
    for (i <- 1 to 100) {
      val node = new Fields(i)
      node.ref = head
      head = node
    }
    var sum = 0
    assertThrows(
      classOf[NullPointerException], {
        var at = head
        while (true) {
          sum += at.int
          at = at.ref.asInstanceOf[Fields]
        }
      }
    )
    assertEquals(5050, sum)
  }

  @Test def manyWithCollections(): Unit = {
    val sites = Array.tabulate[Fields](64)(i =>
      if (i % 2 == 0) null else new Fields(i)
    )
    var caught = 0
    var sum = 0L
    var i = 0
    while (i < 20000) {
      val kept = new Fields(i)
      kept.ref = new Array[Byte](256)
      try sum += sites(i % 64).int
      catch { case e: NullPointerException => caught += 1 }
      assertEquals(i, kept.int)
      assertEquals(256, kept.ref.asInstanceOf[Array[Byte]].length)
      i += 1
      if (i % 5000 == 0) System.gc()
    }
    assertEquals(10000, caught)
    assertEquals(expectedSum(20000), sum)
  }

  private def expectedSum(n: Int): Long = {
    var sum = 0L
    var i = 0
    while (i < n) { if (i % 64 % 2 == 1) sum += i % 64; i += 1 }
    sum
  }

  @Test def stackTraceNamesTheMethod(): Unit = {
    val e = assertThrows(
      classOf[NullPointerException],
      NullReferenceTest.readsNull(hide(null))
    )
    if (new Exception().getStackTrace.nonEmpty) // the platform has them
      assertTrue(
        e.getStackTrace.mkString("\n"),
        e.getStackTrace.exists(_.getMethodName.contains("readsNull"))
      )
  }

  @Test def otherThreads(): Unit = {
    if (Platform.isMultithreadingEnabled) {
      val caught = new java.util.concurrent.atomic.AtomicInteger
      val threads = Seq.tabulate(4) { t =>
        val thread = new Thread(() => {
          var i = 0
          while (i < 2000) {
            val f = hide(if (i % 2 == 0) null else new Fields(t))
            try f.int += 1
            catch { case _: NullPointerException => caught.incrementAndGet() }
            i += 1
          }
        })
        thread.start()
        thread
      }
      threads.foreach(_.join())
      assertEquals(4000, caught.get())
    }
  }
}

object NullReferenceTest {
  trait Shape { def area(): Int }
  class Square(n: Int) extends Shape { def area(): Int = n * n }
  class Circle(n: Int) extends Shape { def area(): Int = 3 * n * n }

  class Fields(var int: Int) {
    var byte: Byte = 0
    var short: Short = 0
    var long: Long = 0L
    var float: Float = 0f
    var double: Double = 0d
    var ref: AnyRef = null
    @volatile var volatileInt: Int = 0
    @volatile var volatileRef: AnyRef = null
    final def last(): Double = double + long
  }

  // Not known to be null where it is used.
  @noinline def hide[T <: AnyRef](value: T): T =
    if (System.nanoTime() == 42L) null.asInstanceOf[T] else value

  @noinline def readsNull(f: Fields): Long = f.long + 1
}
