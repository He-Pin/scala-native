package scala.scalanative.runtime

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.unsafe._

private object DerivedPointerGCTest {
  final class Holder(var value: Long, var count: Int, var label: String)

  @noinline
  def makeHolder(value: Long, count: Int, label: String): Holder =
    new Holder(value, count, label)

  @noinline
  def churnAndGc(rounds: Int): Long = {
    var acc = 0L
    var r = 0
    while (r < rounds) {
      var i = 0
      while (i < 64) {
        val arr = new scala.Array[Long](128)
        arr(0) = (r * 100 + i).toLong
        arr(127) = (r + i).toLong
        acc += arr(0) + arr(127)
        i += 1
      }
      System.gc()
      r += 1
    }
    acc
  }

  @noinline
  def readWriteDerivedOnly(
      valuePtr: Ptr[Long],
      countPtr: Ptr[Int],
      expectedValue: Long,
      expectedCount: Int,
      newValue: Long,
      newCount: Int
  ): Long = {
    val _ = churnAndGc(4)
    assertEquals(expectedValue, !valuePtr)
    assertEquals(expectedCount, !countPtr)
    !valuePtr = newValue
    !countPtr = newCount
    val _ = churnAndGc(4)
    assertEquals(newValue, !valuePtr)
    assertEquals(newCount, !countPtr)
    !valuePtr + (!countPtr).toLong
  }

  @noinline
  def testLiveBaseRawPtr(idx: Int): Long = {
    val base = makeHolder(0x123456780000L + idx.toLong, idx, s"live-$idx")
    val valuePtr = fromRawPtr[Long](Intrinsics.classFieldRawPtr(base, "value"))
    val countPtr = fromRawPtr[Int](Intrinsics.classFieldRawPtr(base, "count"))

    val _ = churnAndGc(4)
    assertEquals(0x123456780000L + idx.toLong, !valuePtr)
    assertEquals(idx, !countPtr)
    assertEquals(base.value, !valuePtr)
    assertEquals(base.count, !countPtr)

    val updatedValue = 0xabcdef000000L + idx.toLong
    val updatedCount = idx + 1000
    !valuePtr = updatedValue
    !countPtr = updatedCount

    val _ = churnAndGc(4)
    assertEquals(updatedValue, base.value)
    assertEquals(updatedCount, base.count)
    assertEquals(base.value, !valuePtr)
    assertEquals(base.count, !countPtr)
    assertEquals(s"live-$idx", base.label)
    base.value + base.count.toLong
  }

  @noinline
  def testDerivedOnlyRawPtr(idx: Int): Long = {
    val holder = makeHolder(0x70000000L + idx.toLong, idx * 3, s"derived-$idx")
    val valuePtr = fromRawPtr[Long](Intrinsics.classFieldRawPtr(holder, "value"))
    val countPtr = fromRawPtr[Int](Intrinsics.classFieldRawPtr(holder, "count"))
    // Base reference `holder` is not used after taking the derived raw pointers.
    readWriteDerivedOnly(
      valuePtr,
      countPtr,
      expectedValue = 0x70000000L + idx.toLong,
      expectedCount = idx * 3,
      newValue = 0x90000000L + idx.toLong,
      newCount = idx * 3 + 77
    )
  }

  @noinline
  def testLocalDerivedOnlyRawPtr(idx: Int): Long = {
    val holder = makeHolder(0x50000000L + idx.toLong, idx + 11, s"local-$idx")
    val valuePtr = fromRawPtr[Long](Intrinsics.classFieldRawPtr(holder, "value"))
    val countPtr = fromRawPtr[Int](Intrinsics.classFieldRawPtr(holder, "count"))
    val _ = churnAndGc(4)
    assertEquals(0x50000000L + idx.toLong, !valuePtr)
    assertEquals(idx + 11, !countPtr)
    !valuePtr = 0x60000000L + idx.toLong
    !countPtr = idx + 22
    val _ = churnAndGc(4)
    assertEquals(0x60000000L + idx.toLong, !valuePtr)
    assertEquals(idx + 22, !countPtr)
    !valuePtr + (!countPtr).toLong
  }
}

class DerivedPointerGCTest {
  import DerivedPointerGCTest._

  @Test def classFieldRawPtrWithLiveBaseSurvivesGC(): Unit = {
    var i = 0
    while (i < 16) {
      val expected = (0xabcdef000000L + i.toLong) + (i + 1000).toLong
      assertEquals(expected, testLiveBaseRawPtr(i))
      i += 1
    }
  }

  @Test def classFieldRawPtrDerivedOnlySurvivesGC(): Unit = {
    var i = 0
    while (i < 16) {
      val expected = (0x90000000L + i.toLong) + (i * 3 + 77).toLong
      assertEquals(expected, testDerivedOnlyRawPtr(i))
      val localExpected = (0x60000000L + i.toLong) + (i + 22).toLong
      assertEquals(localExpected, testLocalDerivedOnlyRawPtr(i))
      i += 1
    }
  }
}
