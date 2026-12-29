package scala.scalanative.runtime.gc

import org.junit.Assert._
import org.junit.Test

import org.scalanative.testsuite.utils.AssertThrows.assertThrows

import scala.scalanative.unsafe._

/** Compilers may allocate arrays of a small constant length in place and store
 *  the elements of a literal one by one. The elements then live in registers
 *  while the allocation collects, and elements that are zero may be skipped.
 */
class SmallArrayLiteralsTest {
  import SmallArrayLiteralsTest._

  @Test def referencesSurviveCollections(): Unit = {
    val kept = new Array[Array[AnyRef]](256)
    var i = 0
    while (i < Rounds) {
      kept(i & 255) = references(i)
      churn(i)
      val old = kept((i * 7) & 255)
      if (old != null) {
        val first = old(0).asInstanceOf[Node]
        assertEquals(5, old.length)
        assertNull(old(1))
        assertEquals("s" + first.value, old(2))
        assertSame(first, old(3).asInstanceOf[Node].next)
        assertEquals(Integer.valueOf(first.value), old(4))
      }
      i += 1
    }
  }

  @Test def nestedArraysSurviveCollections(): Unit = {
    var i = 0
    while (i < Rounds) {
      val arrays = nested(i)
      churn(i)
      assertEquals(4, arrays.length)
      assertArrayEquals(Array(i), arrays(0))
      assertArrayEquals(Array(i, i + 1), arrays(1))
      assertEquals(0, arrays(2).length)
      assertArrayEquals(Array(1, 2, 3), arrays(3))
      i += 1
    }
  }

  @Test def pointersIntoTheHeapSurviveCollections(): Unit = {
    var i = 0
    while (i < Rounds) {
      val bytes = new Array[Byte](16)
      bytes(3) = i.toByte
      val boxes = pointers(bytes.at(3))
      churn(i)
      assertEquals(i.toByte, !boxes(0).asInstanceOf[Ptr[Byte]])
      assertEquals("a", boxes(1))
      i += 1
    }
  }

  @Test def primitivesKeepTheirBits(): Unit = {
    var i = 0
    while (i < 1000) {
      churn(i)
      assertEquals(List(true, true, false), booleans(true).toList)
      assertEquals(List(false, true, false), booleans(false).toList)
      assertEquals(List(i, 0, -i, 7), ints(i).toList)
      assertEquals((1 to 10).toList, constantInts().toList)
      assertEquals((1 to 12).toList, constantBytes().toList.map(_.toInt))
      assertEquals(List(1L, -2L), longs().toList)
      assertEquals(List('c', 'x', '\u0000', '\uffff'), chars('c').toList)
      assertEquals(List(i.toShort, -3), shorts(i.toShort).toList)
      assertEquals(
        List(-0.0d, 0.0d, i.toDouble, Double.NaN)
          .map(java.lang.Double.doubleToLongBits),
        doubles(i).toList.map(java.lang.Double.doubleToLongBits)
      )
      assertEquals(
        List(-0.0f, 0.0f, 1.5f).map(java.lang.Float.floatToIntBits),
        floats().toList.map(java.lang.Float.floatToIntBits)
      )
      i += 1
    }
  }

  @Test def constantLengthsKeepBoundsChecks(): Unit = {
    assertEquals(0, elementOfEight(7))
    Seq(-1, 8, Int.MinValue).foreach { index =>
      assertThrows(
        classOf[ArrayIndexOutOfBoundsException],
        elementOfEight(index)
      )
    }
  }
}

object SmallArrayLiteralsTest {
  private final val Rounds = 20000

  final class Node(val value: Int, val next: AnyRef)

  @volatile private var garbage: AnyRef = null

  @noinline private def churn(i: Int): Unit =
    garbage = new Array[Long](128 + (i & 255))

  @noinline private def references(i: Int): Array[AnyRef] = {
    val node = new Node(i, null)
    churn(i)
    Array[AnyRef](node, null, "s" + i, new Node(i, node), Integer.valueOf(i))
  }
  @noinline private def nested(i: Int): Array[Array[Int]] =
    Array(Array(i), Array(i, i + 1), Array.empty[Int], Array(1, 2, 3))
  @noinline private def pointers(ptr: Ptr[Byte]): Array[Any] =
    Array[Any](ptr, "a", ptr + 1)
  @noinline private def booleans(b: Boolean): Array[Boolean] =
    Array(b, true, false)
  @noinline private def ints(i: Int): Array[Int] = Array(i, 0, -i, 7)
  @noinline private def constantInts(): Array[Int] =
    Array(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
  @noinline private def constantBytes(): Array[Byte] =
    Array[Byte](1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
  @noinline private def longs(): Array[Long] = Array(1L, -2L)
  @noinline private def chars(c: Char): Array[Char] =
    Array(c, 'x', '\u0000', '\uffff')
  @noinline private def shorts(s: Short): Array[Short] = Array[Short](s, -3)
  @noinline private def doubles(d: Double): Array[Double] =
    Array(-0.0d, 0.0d, d, Double.NaN)
  @noinline private def floats(): Array[Float] = Array(-0.0f, 0.0f, 1.5f)
  @noinline private def elementOfEight(index: Int): Int = {
    val array = new Array[Int](8)
    array(index)
  }
}
