package org.scalanative.testsuite.javalib.util

import java.nio.{ByteBuffer, ByteOrder, CharBuffer, DoubleBuffer, IntBuffer}
import java.util.Arrays

import org.junit.Assert._
import org.junit.Test

/** Methods that process several elements at a time have to agree with a plain
 *  loop for all lengths, wherever two ranges differ.
 */
class ArraysLongRangesTest {

  private val MaxLength = 150

  // Long enough to be processed in several pieces
  private val VeryLong = 700001

  private def bytes(n: Int, seed: Int = 7): Array[Byte] =
    Array.tabulate(n)(i => ((i + seed) * 0x9e3779b1 >>> 24).toByte)

  private def ints(n: Int): Array[Int] =
    Array.tabulate(n)(i => (i + 7) * 0x9e3779b1)

  private def checkEquals[T](
      n: Int,
      positions: Iterable[Int]
  )(
      a: Array[T],
      copy: () => Array[T],
      change: (Array[T], Int) => Unit,
      equal: (Array[T], Array[T]) => Boolean
  ): Unit = {
    val b = copy()
    assertTrue(s"equal, length $n", equal(a, b))
    positions.foreach { i =>
      val saved = a(i)
      change(a, i)
      assertFalse(s"length $n, differ at $i", equal(a, b))
      a(i) = saved
    }
    assertTrue(s"equal again, length $n", equal(a, b))
  }

  private def checkEqualsOfAllTypes(n: Int, positions: Iterable[Int]) = {
    val i32 = ints(n)
    locally {
      val a = i32.map(_.toByte)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Byte], i) => a(i) = (a(i) ^ 0x80).toByte,
        Arrays.equals(_: Array[Byte], _: Array[Byte])
      )
    }
    locally {
      val a = i32.map(_.toShort)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Short], i) => a(i) = (a(i) ^ 0x100).toShort,
        Arrays.equals(_: Array[Short], _: Array[Short])
      )
    }
    locally {
      val a = i32.map(_.toChar)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Char], i) => a(i) = (a(i) ^ 0x8000).toChar,
        Arrays.equals(_: Array[Char], _: Array[Char])
      )
    }
    locally {
      val a = i32.map(_ > 0)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Boolean], i) => a(i) = !a(i),
        Arrays.equals(_: Array[Boolean], _: Array[Boolean])
      )
    }
    checkEquals(n, positions)(
      i32,
      () => i32.clone(),
      (a: Array[Int], i) => a(i) ^= 0x1000000,
      Arrays.equals(_: Array[Int], _: Array[Int])
    )
    locally {
      val a = i32.map(_.toLong * 0x100000001L)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Long], i) => a(i) ^= Long.MinValue,
        Arrays.equals(_: Array[Long], _: Array[Long])
      )
    }
    locally {
      val a = i32.map(_.toFloat)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Float], i) => a(i) = -a(i),
        Arrays.equals(_: Array[Float], _: Array[Float])
      )
    }
    locally {
      val a = i32.map(_.toDouble)
      checkEquals(n, positions)(
        a,
        () => a.clone(),
        (a: Array[Double], i) => a(i) = -a(i),
        Arrays.equals(_: Array[Double], _: Array[Double])
      )
    }
  }

  @Test def equalsAtEveryPosition(): Unit =
    for (n <- 0 to MaxLength) checkEqualsOfAllTypes(n, 0 until n)

  @Test def equalsOfVeryLongArrays(): Unit =
    checkEqualsOfAllTypes(
      VeryLong,
      Seq(0, 32767, 32768, 65535, 65536, 262143, 262144, 524288, VeryLong - 1)
    )

  @Test def equalsOfFloatingPointNumbers(): Unit =
    for (n <- Seq(1, 2, 8, 33, 100); i <- Seq(0, n / 2, n - 1)) {
      val a = Array.fill(n)(1.0f)
      val b = a.clone()
      a(i) = java.lang.Float.intBitsToFloat(0x7fc00000)
      b(i) = java.lang.Float.intBitsToFloat(0x7fc00001)
      assertTrue(s"NaN, $n, $i", Arrays.equals(a, b))
      a(i) = 0.0f
      b(i) = -0.0f
      assertFalse(s"zeros, $n, $i", Arrays.equals(a, b))
      val c = Array.fill(n)(1.0)
      val d = c.clone()
      c(i) = java.lang.Double.longBitsToDouble(0x7ff8000000000000L)
      d(i) = java.lang.Double.longBitsToDouble(0x7ff8000000000001L)
      assertTrue(s"NaN, $n, $i", Arrays.equals(c, d))
      c(i) = 0.0
      d(i) = -0.0
      assertFalse(s"zeros, $n, $i", Arrays.equals(c, d))
    }

  private def checkHashCode(n: Int): Unit = {
    def expected(element: Int => Int): Int = {
      var h = 1
      var i = 0
      while (i < n) { h = 31 * h + element(i); i += 1 }
      h
    }
    val i32 = ints(n)
    val i8 = i32.map(_.toByte)
    val i16 = i32.map(_.toShort)
    val u16 = i32.map(_.toChar)
    val i64 = i32.map(_.toLong * 0x100000001L)
    val bool = i32.map(_ > 0)
    val f32 = i32.map(_.toFloat)
    val f64 = i32.map(_.toDouble)
    assertEquals(s"Int $n", expected(i32(_)), Arrays.hashCode(i32))
    assertEquals(s"Byte $n", expected(i8(_).toInt), Arrays.hashCode(i8))
    assertEquals(s"Short $n", expected(i16(_).toInt), Arrays.hashCode(i16))
    assertEquals(s"Char $n", expected(u16(_).toInt), Arrays.hashCode(u16))
    assertEquals(
      s"Long $n",
      expected(i => (i64(i) ^ (i64(i) >>> 32)).toInt),
      Arrays.hashCode(i64)
    )
    assertEquals(
      s"Boolean $n",
      expected(i => if (bool(i)) 1231 else 1237),
      Arrays.hashCode(bool)
    )
    assertEquals(
      s"Float $n",
      expected(i => java.lang.Float.floatToIntBits(f32(i))),
      Arrays.hashCode(f32)
    )
    assertEquals(
      s"Double $n",
      expected { i =>
        val bits = java.lang.Double.doubleToLongBits(f64(i))
        (bits ^ (bits >>> 32)).toInt
      },
      Arrays.hashCode(f64)
    )
  }

  @Test def hashCodeOfAllLengths(): Unit =
    for (n <- 0 to 2 * MaxLength) checkHashCode(n)

  @Test def hashCodeOfVeryLongArrays(): Unit = {
    checkHashCode(VeryLong)
    for (n <- Seq(65536, 131072, 262144, 262145)) checkHashCode(n)
  }

  private def stringOf(n: Int, wide: Boolean): String = {
    val chars = bytes(n).map(b => (b & 0xff).toChar)
    if (wide && n > 0) chars(n - 1) = '\u4e01'
    new String(chars)
  }

  @Test def stringHashCode(): Unit =
    for {
      n <- (0 to 2 * MaxLength) ++ Seq(131072, 262145, VeryLong)
      wide <- Seq(false, true)
    } {
      val s = stringOf(n, wide)
      var h = 0
      var i = 0
      while (i < n) { h = 31 * h + s.charAt(i); i += 1 }
      assertEquals(s"length $n, wide $wide", h, s.hashCode())
      // and of a string that starts within the storage of another
      val outer = "x" + s + "y"
      assertEquals(
        s"substring, length $n, wide $wide",
        h,
        outer.substring(1, n + 1).hashCode()
      )
    }

  @Test def stringCompareTo(): Unit =
    for {
      n <- (0 to MaxLength) ++ Seq(VeryLong)
      wide <- Seq(false, true)
    } {
      val s = stringOf(n, wide)
      val chars = s.toCharArray()
      assertEquals(s"equal, $n", 0, s.compareTo(new String(chars)))
      assertEquals(s"prefix, $n", -2, s.compareTo(s + "ab"))
      assertEquals(s"longer, $n", 2, (s + "ab").compareTo(s))
      val positions =
        if (n <= MaxLength) 0 until n
        else Seq(0, 131079, 131080, 262151, 262152, n - 1)
      positions.foreach { i =>
        val saved = chars(i)
        chars(i) = (saved ^ 0x81).toChar
        val other = new String(chars)
        chars(i) = saved
        val expected = saved - (saved ^ 0x81)
        assertEquals(s"length $n, at $i", expected, s.compareTo(other))
        assertEquals(
          s"substrings, length $n, at $i",
          expected,
          ("abc" + s).substring(3).compareTo(("d" + other + "e").substring(1))
        )
        assertFalse(s.equals(other))
      }
    }

  @Test def stringIndexOfString(): Unit = {
    def plainIndexOf(s: String, part: String, from: Int): Int = {
      var i = from
      while (i <= s.length - part.length) {
        var j = 0
        while (j < part.length && s.charAt(i + j) == part.charAt(j)) j += 1
        if (j == part.length) return i
        i += 1
      }
      -1
    }

    // Few different chars, so that beginnings and ends of the parts are common
    val text = bytes(4000).map(b => "aab\u00e9" (b & 3)).mkString
    val prefix = "ab" // the text is not at the beginning of its array
    val source = (prefix + text).substring(prefix.length)
    for {
      n <- Seq(5, 16, 17, 31, 32, 33, 34, 47, 48, 49, 50, 64, 65, 100, 1000)
      partLength <- Seq(1, 2, 3, 5, 9, 17, 40)
      start <- Seq(0, 1, 500, n / 2, n - partLength, n - partLength + 1)
      if start >= 0
      from <- Seq(0, 1, n / 3, n - 1)
    } {
      val s = source.substring(0, n)
      val part = source.substring(start, start + partLength)
      assertEquals(
        s"length $n, part of $partLength at $start from $from",
        plainIndexOf(s, part, from),
        s.indexOf(part, from)
      )
    }

    // The part starts and ends like most places of the text
    val same = "a" * VeryLong
    assertEquals(-1, same.indexOf("aba"))
    assertEquals(-1, same.indexOf("b" + "a" * 20))
    assertEquals(VeryLong, (same + "ba").indexOf("ba"))
    assertEquals(VeryLong - 1, (same + "ba").indexOf("aba"))
    assertEquals(3, ("ba" + same + "b").indexOf(same.substring(1) + "b"))

    // A first char that is far from the next one
    val far = "xy" + "a" * 9000 + "xz" + same + "xw"
    assertEquals(9002, far.indexOf("xz"))
    assertEquals(9004 + VeryLong, far.indexOf("xw"))
    assertEquals(-1, far.indexOf("xv"))
  }

  @Test def bufferCompareTo(): Unit =
    for (n <- 0 to MaxLength) {
      val a = bytes(n + 5)
      // the same bytes, from other positions
      val b = new Array[Byte](n + 9)
      System.arraycopy(a, 2, b, 4, n)
      def first = ByteBuffer.wrap(a, 2, n)
      def second = ByteBuffer.wrap(b, 4, n)
      assertEquals(s"length $n", first, second)
      assertEquals(s"slices, length $n", first.slice(), second.slice())
      assertEquals(
        s"read only, length $n",
        first.asReadOnlyBuffer(),
        second.slice()
      )
      assertEquals(
        s"longer, $n",
        -1,
        first.compareTo(ByteBuffer.wrap(b, 4, n + 1))
      )
      assertNotEquals(first, ByteBuffer.wrap(b, 4, n + 1))
      for (i <- 0 until n) {
        val saved = b(4 + i)
        b(4 + i) = (saved ^ 0x40).toByte
        val expected = Integer.signum(saved.compare(b(4 + i)))
        assertEquals(
          s"length $n, at $i",
          expected,
          Integer.signum(first.compareTo(second))
        )
        assertEquals(
          s"slices, length $n, at $i",
          expected,
          Integer.signum(first.slice().compareTo(second.slice()))
        )
        assertNotEquals(first, second)
        b(4 + i) = saved
      }
    }

  @Test def bufferCompareToOfOtherTypes(): Unit =
    for (n <- Seq(1, 7, 8, 16, 33, 100); i <- Seq(0, n / 2, n - 1)) {
      val a = ints(n)
      val b = a.clone()
      b(i) -= 1
      assertTrue(IntBuffer.wrap(a).compareTo(IntBuffer.wrap(b)) > 0)
      val c = a.map(_.toChar)
      val d = c.clone()
      d(i) = (d(i) ^ 0x100).toChar
      assertEquals(
        Integer.signum(c(i).compare(d(i))),
        Integer.signum(CharBuffer.wrap(c).compareTo(CharBuffer.wrap(d)))
      )
      val e = a.map(_.toDouble)
      val f = e.clone()
      e(i) = java.lang.Double.longBitsToDouble(0x7ff8000000000000L)
      f(i) = java.lang.Double.longBitsToDouble(0x7ff8000000000001L)
      assertEquals(DoubleBuffer.wrap(e), DoubleBuffer.wrap(f))
      e(i) = 0.0
      f(i) = -0.0
      assertEquals(DoubleBuffer.wrap(e), DoubleBuffer.wrap(f))
      f(n - 1) = Double.NaN
      assertTrue(DoubleBuffer.wrap(e).compareTo(DoubleBuffer.wrap(f)) < 0)
    }

  @Test def bufferCompareToOfDirectBuffersAndViews(): Unit =
    for {
      n <- Seq(1, 7, 8, 9, 33, 100)
      i <- Seq(0, n / 2, n - 1)
      order <- Seq(ByteOrder.BIG_ENDIAN, ByteOrder.LITTLE_ENDIAN)
    } {
      val a = ints(n)
      val direct = ByteBuffer.allocateDirect(4 * n).order(order)
      val heap = ByteBuffer.allocate(4 * n).order(order)
      a.foreach { x => direct.putInt(x); heap.putInt(x) }
      direct.flip()
      heap.flip()
      assertEquals(direct, heap)
      assertEquals(heap, direct)
      assertEquals(IntBuffer.wrap(a), direct.asIntBuffer())
      assertEquals(heap.asIntBuffer(), IntBuffer.wrap(a))
      assertEquals(heap.asIntBuffer(), direct.asIntBuffer())
      heap.putInt(4 * i, a(i) - 1)
      assertNotEquals(direct, heap)
      assertTrue(IntBuffer.wrap(a).compareTo(heap.asIntBuffer()) > 0)
      assertTrue(heap.asIntBuffer().compareTo(direct.asIntBuffer()) < 0)
    }
}
