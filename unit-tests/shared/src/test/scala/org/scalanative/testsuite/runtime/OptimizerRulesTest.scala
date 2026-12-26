package org.scalanative.testsuite.runtime

import org.junit.Assert._
import org.junit.Test

import org.scalanative.testsuite.utils.AssertThrows.assertThrows

/** Results of code that the optimizer folds or rewrites. The methods take their
 *  operands as arguments, so that only the optimizer sees the constants.
 */
class OptimizerRulesTest {
  @noinline def maxGt(x: Int): Boolean = Int.MaxValue > x
  @noinline def gtMax(x: Int): Boolean = x > Int.MaxValue
  @noinline def minLt(x: Int): Boolean = Int.MinValue < x
  @noinline def ltMin(x: Int): Boolean = x < Int.MinValue
  @noinline def minGe(x: Long): Boolean = Long.MinValue >= x
  @noinline def maxLe(x: Long): Boolean = Long.MaxValue <= x
  @noinline def gtOrEq(x: Int, y: Int): Boolean = (x > y) | (x == y)

  @Test def comparisonsWithMinAndMaxValues(): Unit = {
    assertTrue(maxGt(0))
    assertFalse(maxGt(Int.MaxValue))
    assertFalse(gtMax(0))
    assertTrue(minLt(0))
    assertFalse(minLt(Int.MinValue))
    assertFalse(ltMin(0))
    assertFalse(minGe(0L))
    assertTrue(minGe(Long.MinValue))
    assertFalse(maxLe(0L))
    assertTrue(maxLe(Long.MaxValue))
  }

  @Test def combinedComparisons(): Unit = {
    assertTrue(gtOrEq(2, 1))
    assertTrue(gtOrEq(1, 1))
    assertFalse(gtOrEq(0, 1))
  }

  @Test def arrayOfANegativeConstantSize(): Unit = {
    assertThrows(
      classOf[NegativeArraySizeException],
      new Array[Int](-1).length
    )
    assertThrows(
      classOf[NegativeArraySizeException],
      new Array[AnyRef](-128).length
    )
  }

  @noinline def bytes(length: Int): Array[Byte] = new Array[Byte](length)
  @noinline def longs(length: Int): Array[Long] = new Array[Long](length)
  @noinline def strings(length: Int): Array[String] = new Array[String](length)

  @Test def arrayOfAVariableSize(): Unit = {
    // Around the longest array that compiled code may allocate by itself.
    Seq(0, 1, 7, 8191, 8192, 8193, 70000).foreach { length =>
      val b = bytes(length)
      val l = longs(length)
      val s = strings(length)
      assertEquals(length, b.length)
      assertEquals(length, l.length)
      assertEquals(length, s.length)
      assertTrue(b.forall(_ == 0) && l.forall(_ == 0L) && s.forall(_ == null))
      if (length > 0) {
        b(length - 1) = 1
        l(length - 1) = -1L
        s(length - 1) = "last"
      }
      assertEquals(classOf[Array[Byte]], b.getClass)
      assertEquals(classOf[Array[Long]], l.getClass)
      assertEquals(classOf[Array[String]], s.getClass)
      assertEquals(math.min(length, 1), b.count(_ != 0))
      assertEquals(math.min(length, 1), l.count(_ != 0L))
      assertEquals(math.min(length, 1), s.count(_ != null))
    }
    Seq(-1, Int.MinValue).foreach { length =>
      assertThrows(classOf[NegativeArraySizeException], bytes(length))
      assertThrows(classOf[NegativeArraySizeException], longs(length))
      assertThrows(classOf[NegativeArraySizeException], strings(length))
    }
  }

  @noinline def longShiftsOut(x: Long): Long = (x >>> 40) >>> 30
  @noinline def intShiftsOut(x: Int): Int = (x >>> 20) >>> 20

  @Test def unsignedShiftsOutOfRange(): Unit = {
    assertEquals(0L, longShiftsOut(-1L))
    assertEquals(0, intShiftsOut(-1))
  }
}
