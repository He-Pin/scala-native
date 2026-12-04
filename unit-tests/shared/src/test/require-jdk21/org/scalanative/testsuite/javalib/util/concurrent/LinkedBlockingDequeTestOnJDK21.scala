package org.scalanative.testsuite.javalib.util.concurrent

import java.util.concurrent.{BlockingDeque, LinkedBlockingDeque}
import java.util.function.Consumer
import java.util.{ArrayList, Spliterator}

import org.junit.Assert._
import org.junit.Assume.assumeFalse
import org.junit.Test

import org.scalanative.testsuite.utils.Platform

class LinkedBlockingDequeTestOnJDK21 {
  @Test def reversedViewThroughBlockingDeque(): Unit = {
    val q: BlockingDeque[String] = new LinkedBlockingDeque[String](3)
    q.addFirst("first")
    q.addLast("last")

    val reversed = q.reversed()
    assertEquals("last", reversed.removeFirst())
    reversed.addLast("new first")
    assertEquals("new first", q.takeFirst())
    assertEquals("first", q.takeLast())
    assertTrue(q.isEmpty())
  }

  @Test def addAndOfferThroughFullReversedView(): Unit = {
    val q: BlockingDeque[AnyRef] = new LinkedBlockingDeque[AnyRef](2)
    val resident = new Object()
    val added = new Object()
    val rejected = new Object()
    q.addLast(resident)

    val reversed = q.reversed()
    assertTrue(reversed.add(added))
    assertSame(added, q.getFirst())
    assertSame(resident, q.getLast())

    assertFalse(reversed.offer(rejected))
    assertThrows(
      classOf[IllegalStateException],
      () => reversed.addLast(rejected)
    )
    assertThrows(
      classOf[IllegalStateException],
      () => {
        val _ = reversed.add(rejected)
      }
    )
    assertEquals(2, q.size())
    assertSame(added, q.getFirst())
    assertSame(resident, q.getLast())
  }

  @Test def occurrenceRemovalThroughReversedView(): Unit = {
    val q: BlockingDeque[Integer] = new LinkedBlockingDeque[Integer]()
    for (n <- Seq(1, 2, 1, 3, 1)) q.add(Integer.valueOf(n))

    val reversed = q.reversed()
    assertTrue(reversed.removeFirstOccurrence(1))
    assertEquals(Integer.valueOf(3), q.getLast())
    assertTrue(reversed.removeLastOccurrence(1))
    assertEquals(Integer.valueOf(2), q.getFirst())
    assertEquals(3, q.size())
  }

  @Test def reversedSpliteratorUsesLiveEncounterOrder(): Unit = {
    val q: BlockingDeque[AnyRef] = new LinkedBlockingDeque[AnyRef](3)
    val first = new Object()
    val second = new Object()
    val added = new Object()
    q.addLast(first)
    q.addLast(second)

    val reversed = q.reversed()
    val split = reversed.spliterator()
    assertTrue(split.hasCharacteristics(Spliterator.ORDERED))
    q.addLast(added)
    if (split.hasCharacteristics(Spliterator.SIZED))
      assertEquals(3L, split.getExactSizeIfKnown())

    val seen = new ArrayList[AnyRef]()
    val record: Consumer[AnyRef] = value => {
      val _ = seen.add(value)
    }
    val prefix = split.trySplit()
    if (prefix != null) {
      assertTrue(prefix.hasCharacteristics(Spliterator.ORDERED))
      prefix.forEachRemaining(record)
    }
    split.forEachRemaining(record)

    assertEquals(3, seen.size())
    assertSame(added, seen.get(0))
    assertSame(second, seen.get(1))
    assertSame(first, seen.get(2))
    assertTrue(
      reversed
        .parallelStream()
        .spliterator()
        .hasCharacteristics(
          Spliterator.ORDERED
        )
    )
  }

  @Test def refusedReversedSplitKeepsSingleton(): Unit = {
    assumeFalse(Platform.executingInJVM)
    val q: BlockingDeque[AnyRef] = new LinkedBlockingDeque[AnyRef](1)
    val element = new Object()
    q.addLast(element)
    val split = q.reversed().spliterator()

    assertNull(split.trySplit())
    var seen: AnyRef = null
    assertTrue(split.tryAdvance(value => seen = value))
    assertSame(element, seen)
    assertFalse(split.tryAdvance(_ => fail("duplicated element")))
  }

  @Test def reversedSplitAndAdvanceKeepEachElement(): Unit = {
    assumeFalse(Platform.executingInJVM)
    val size = 160
    val q: BlockingDeque[Integer] = new LinkedBlockingDeque[Integer](size)
    for (i <- 0 until size) q.addLast(Integer.valueOf(i))

    val split = q.reversed().spliterator()
    val seen = new ArrayList[Integer]()
    val record: Consumer[Integer] = value => {
      val _ = seen.add(value)
    }
    for (_ <- 0 until 2) {
      val child = split.trySplit()
      assertNotNull(child)
      assertTrue(child.hasCharacteristics(Spliterator.ORDERED))
      val before = seen.size()
      child.forEachRemaining(record)
      assertTrue(seen.size() > before)
      assertTrue(split.tryAdvance(record))
    }
    split.forEachRemaining(record)
    assertTrue(split.estimateSize() >= 0L)

    assertEquals(size, seen.size())
    for (i <- 0 until size)
      assertEquals(Integer.valueOf(size - i - 1): AnyRef, seen.get(i): AnyRef)
  }
}
