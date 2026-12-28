package org.scalanative.testsuite.javalib.util

import java.nio.{ByteBuffer, DoubleBuffer, FloatBuffer, IntBuffer}
import java.util.Arrays

import org.junit.Assert._
import org.junit.Test

/** Ranges long enough to be compared several elements at a time have to agree
 *  with a plain loop, wherever they differ.
 */
class ArraysLongRangesTestOnJDK11 {

  private val MaxLength = 150

  private def ints(n: Int): Array[Int] =
    Array.tabulate(n)(i => (i + 7) * 0x9e3779b1)

  @Test def mismatchOfByteRanges(): Unit =
    for (n <- 0 to MaxLength) {
      val a = ints(n + 5).map(_.toByte)
      val b = new Array[Byte](n + 9)
      System.arraycopy(a, 2, b, 4, n)
      val clue = s"length $n"
      assertEquals(clue, -1, Arrays.mismatch(a, 2, n + 2, b, 4, n + 4))
      assertEquals(clue, n, Arrays.mismatch(a, 2, n + 2, b, 4, n + 5))
      assertEquals(clue, 0, Arrays.compare(a, 2, n + 2, b, 4, n + 4))
      assertEquals(clue, -1, Arrays.compare(a, 2, n + 2, b, 4, n + 5))
      assertTrue(clue, Arrays.equals(a, 2, n + 2, b, 4, n + 4))
      def first = ByteBuffer.wrap(a, 2, n)
      def second = ByteBuffer.wrap(b, 4, n)
      assertEquals(clue, -1, first.mismatch(second))
      assertEquals(clue, -1, first.slice().mismatch(second.slice()))
      assertEquals(clue, n, first.mismatch(ByteBuffer.wrap(b, 4, n + 1)))
      for (i <- 0 until n) {
        val saved = b(4 + i)
        b(4 + i) = (saved ^ 0x80).toByte
        val at = s"length $n, at $i"
        assertEquals(at, i, Arrays.mismatch(a, 2, n + 2, b, 4, n + 4))
        assertEquals(
          at,
          saved.compare(b(4 + i)) > 0,
          Arrays.compare(a, 2, n + 2, b, 4, n + 4) > 0
        )
        assertEquals(
          at,
          (saved & 0xff) > (b(4 + i) & 0xff),
          Arrays.compareUnsigned(a, 2, n + 2, b, 4, n + 4) > 0
        )
        assertFalse(at, Arrays.equals(a, 2, n + 2, b, 4, n + 4))
        assertEquals(at, i, first.mismatch(second))
        assertEquals(at, i, first.slice().mismatch(second.slice()))
        assertEquals(at, i, first.asReadOnlyBuffer().mismatch(second.slice()))
        b(4 + i) = saved
      }
    }

  @Test def mismatchOfWiderElements(): Unit =
    for (n <- 1 to MaxLength; i <- Seq(0, n / 2, n - 1)) {
      val at = s"length $n, at $i"
      val i32 = ints(n)
      val i32b = i32.clone()
      assertEquals(at, -1, Arrays.mismatch(i32, i32b))
      i32b(i) ^= 0x1000000
      assertEquals(at, i, Arrays.mismatch(i32, i32b))
      assertEquals(at, i, IntBuffer.wrap(i32).mismatch(IntBuffer.wrap(i32b)))
      val i16 = i32.map(_.toShort)
      val i16b = i16.clone()
      i16b(i) = (i16b(i) ^ 0x100).toShort
      assertEquals(at, i, Arrays.mismatch(i16, i16b))
      val u16 = i32.map(_.toChar)
      val u16b = u16.clone()
      u16b(i) = (u16b(i) ^ 0x8000).toChar
      assertEquals(at, i, Arrays.mismatch(u16, u16b))
      val i64 = i32.map(_.toLong)
      val i64b = i64.clone()
      i64b(i) ^= Long.MinValue
      assertEquals(at, i, Arrays.mismatch(i64, i64b))
      val bool = i32.map(_ > 0)
      val boolB = bool.clone()
      boolB(i) = !boolB(i)
      assertEquals(at, i, Arrays.mismatch(bool, boolB))
    }

  @Test def mismatchOfVeryLongArrays(): Unit = {
    val n = 700001
    val a = ints(n).map(_.toByte)
    val b = a.clone()
    assertEquals(-1, Arrays.mismatch(a, b))
    for (i <- Seq(0, 65536, 262143, 262144, 262145, 524287, 524288, n - 1)) {
      b(i) = (b(i) ^ 1).toByte
      assertEquals(i, Arrays.mismatch(a, b))
      assertEquals(i, ByteBuffer.wrap(a).mismatch(ByteBuffer.wrap(b)))
      b(i) = a(i)
    }
  }

  @Test def rangesOfWiderVeryLongArrays(): Unit = {
    val n = 100001
    val i32 = ints(n + 3)
    val i32b = Array.fill(7)(0) ++ i32
    val i64 = i32.map(_.toLong)
    val i64b = Array.fill(7)(0L) ++ i64
    val u16 = i32.map(_.toChar)
    val u16b = Array.fill(7)('a') ++ u16
    assertTrue(Arrays.equals(i32, 3, n + 3, i32b, 10, n + 10))
    assertTrue(Arrays.equals(i64, 3, n + 3, i64b, 10, n + 10))
    assertTrue(Arrays.equals(u16, 3, n + 3, u16b, 10, n + 10))
    for (i <- Seq(0, 1, 32767, 32768, 32769, 65535, 65536, 98304, n - 1)) {
      i32b(10 + i) ^= 1
      i64b(10 + i) ^= Long.MinValue
      u16b(10 + i) = (u16b(10 + i) ^ 0x100).toChar
      assertEquals(i, Arrays.mismatch(i32, 3, n + 3, i32b, 10, n + 10))
      assertEquals(i, Arrays.mismatch(i64, 3, n + 3, i64b, 10, n + 10))
      assertEquals(i, Arrays.mismatch(u16, 3, n + 3, u16b, 10, n + 10))
      assertFalse(Arrays.equals(i32, 3, n + 3, i32b, 10, n + 10))
      assertFalse(Arrays.equals(i64, 3, n + 3, i64b, 10, n + 10))
      assertFalse(Arrays.equals(u16, 3, n + 3, u16b, 10, n + 10))
      i32b(10 + i) ^= 1
      i64b(10 + i) ^= Long.MinValue
      u16b(10 + i) = (u16b(10 + i) ^ 0x100).toChar
    }
  }

  @Test def mismatchOfDirectBuffersAndViews(): Unit =
    for (n <- Seq(1, 8, 9, 33, 100); i <- Seq(0, n / 2, n - 1)) {
      val a = ints(n)
      val direct = ByteBuffer.allocateDirect(4 * n)
      a.foreach(direct.putInt(_))
      direct.flip()
      val view = direct.asIntBuffer()
      assertEquals(-1, view.mismatch(IntBuffer.wrap(a)))
      a(i) ^= 0x100
      assertEquals(i, view.mismatch(IntBuffer.wrap(a)))
      assertEquals(i, IntBuffer.wrap(a).mismatch(view))
    }

  /** Two NaN with different bits are equal, zeros are not for arrays but are
   *  for buffers.
   */
  @Test def mismatchOfFloatingPointNumbers(): Unit =
    for (n <- Seq(3, 8, 9, 33, 100); i <- 0 until n - 2) {
      val at = s"length $n, at $i"
      val f = ints(n).map(_.toFloat)
      val g = f.clone()
      f(i) = java.lang.Float.intBitsToFloat(0x7fc00000)
      g(i) = java.lang.Float.intBitsToFloat(0x7fc00001)
      assertEquals(at, -1, Arrays.mismatch(f, g))
      assertEquals(at, 0, Arrays.compare(f, g))
      assertEquals(at, -1, FloatBuffer.wrap(f).mismatch(FloatBuffer.wrap(g)))
      f(i + 1) = 0.0f
      g(i + 1) = -0.0f
      assertEquals(at, i + 1, Arrays.mismatch(f, g))
      assertTrue(at, Arrays.compare(f, g) > 0)
      assertEquals(at, -1, FloatBuffer.wrap(f).mismatch(FloatBuffer.wrap(g)))
      g(n - 1) += 1e9f
      assertEquals(at, n - 1, FloatBuffer.wrap(f).mismatch(FloatBuffer.wrap(g)))

      val d = ints(n).map(_.toDouble)
      val e = d.clone()
      d(i) = java.lang.Double.longBitsToDouble(0x7ff8000000000000L)
      e(i) = java.lang.Double.longBitsToDouble(0x7ff8000000000001L)
      assertEquals(at, -1, Arrays.mismatch(d, e))
      assertEquals(at, -1, DoubleBuffer.wrap(d).mismatch(DoubleBuffer.wrap(e)))
      d(i + 1) = 0.0
      e(i + 1) = -0.0
      assertEquals(at, i + 1, Arrays.mismatch(d, e))
      assertEquals(at, -1, DoubleBuffer.wrap(d).mismatch(DoubleBuffer.wrap(e)))
      e(n - 1) += 1
      assertEquals(
        at,
        n - 1,
        DoubleBuffer.wrap(d).mismatch(DoubleBuffer.wrap(e))
      )
    }
}
