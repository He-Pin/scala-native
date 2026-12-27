package scala.scalanative.runtime.gc

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.runtime.{Intrinsics, fromRawPtr, toRawPtr}
import scala.scalanative.unsafe._

/** A reference that only `stackalloc` memory holds has to survive a collection
 *  and still be readable from there, as the `expected` operand of a
 *  compare-and-swap loop is.
 */
class RawStackSlotRootsTest {
  import RawStackSlotRootsTest._

  @Test def slotFilledByCallee(): Unit = {
    val slot = stackalloc[Ptr[Byte]]()
    var i = 0
    while (i < Rounds) {
      storeFreshObject(slot, i)
      collect()
      assertEquals("round " + i, i, loadObject(slot).value)
      i += 1
    }
  }

  @Test def slotFilledInPlace(): Unit = {
    val slot = stackalloc[Ptr[Byte]]()
    var i = 0
    while (i < Rounds) {
      !slot = addressOf(new Box(i))
      collect()
      assertEquals("round " + i, i, loadObject(slot).value)
      i += 1
    }
  }

  @Test def wordsOfStruct(): Unit = {
    val slot = stackalloc[CStruct3[CInt, Ptr[Byte], Ptr[Byte]]]()
    var i = 0
    while (i < Rounds) {
      slot._1 = i
      slot._2 = addressOf(new Box(i))
      storeFreshObject(slot.at3, -i)
      collect()
      assertEquals(i, slot._1)
      assertEquals("round " + i, i, loadObject(slot.at2).value)
      assertEquals("round " + i, -i, loadObject(slot.at3).value)
      i += 1
    }
  }

  @Test def wordsOfLargeBuffer(): Unit = {
    val size = 200
    val slots = stackalloc[Ptr[Byte]](size)
    var round = 0
    while (round < 3) {
      var i = 0
      while (i < size) {
        if (i % 2 == 0) slots(i) = addressOf(new Box(round + i))
        else storeFreshObject(slots + i, round + i)
        i += 1
      }
      collect()
      i = 0
      while (i < size) {
        assertEquals("word " + i, round + i, loadObject(slots + i).value)
        i += 1
      }
      round += 1
    }
  }

  @Test def copiedWord(): Unit = {
    val from = stackalloc[Ptr[Byte]](4)
    val to = stackalloc[Ptr[Byte]](4)
    var i = 0
    while (i < Rounds) {
      storeFreshObject(from + (i & 3), i)
      to(3 - (i & 3)) = from(i & 3)
      from(i & 3) = null
      collect()
      assertEquals("round " + i, i, loadObject(to + (3 - (i & 3))).value)
      i += 1
    }
  }
}

object RawStackSlotRootsTest {
  final class Box(val value: Int)

  private final val Rounds = 20
  @volatile private var sink: AnyRef = null

  /** Leaves garbage where a lost object was, then collects again. */
  @noinline def collect(): Unit = {
    System.gc()
    var i = 0
    while (i < 20000) {
      sink = new Box(Int.MinValue)
      i += 1
    }
    System.gc()
  }

  @inline def addressOf(obj: Box): Ptr[Byte] =
    fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(obj))

  @noinline def storeFreshObject(slot: Ptr[Ptr[Byte]], value: Int): Unit =
    !slot = addressOf(new Box(value))

  @noinline def loadObject(slot: Ptr[Ptr[Byte]]): Box =
    Intrinsics.castRawPtrToObject(toRawPtr(!slot)).asInstanceOf[Box]
}
