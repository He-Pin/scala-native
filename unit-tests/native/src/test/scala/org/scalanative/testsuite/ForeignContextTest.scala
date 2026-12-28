package org.scalanative.testsuite

import org.junit.Assert._
import org.junit.Test

import _root_.scala.scalanative.runtime.{Intrinsics, fromRawPtr, toRawPtr}
import _root_.scala.scalanative.unsafe._

/** The address of an object given to a library that keeps it stays valid for as
 *  long as the object is reachable, also when the collector moves objects.
 */
class ForeignContextTest {
  import ForeignContextTest._

  @Test def addressPassedDirectly(): Unit =
    check((index, context) =>
      Library.setContext(
        index,
        fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(context))
      )
    )

  @Test def addressReturnedByMethod(): Unit =
    check((index, context) => Library.setContext(index, toPtr(context)))

  @Test def addressPassedAsInteger(): Unit =
    check((index, context) =>
      Library.setData(
        index,
        Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(context))
      )
    )

  @Test def addressPassedThroughStackSlot(): Unit =
    check { (index, context) =>
      val slot = stackalloc[Ptr[Byte]]()
      !slot = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(context))
      Library.setContext(index, !slot)
    }

  private def check(register: (Int, Context) => Int): Unit = {
    val contexts = new Array[Context](Count)
    var i = 0
    while (i < Count) {
      contexts(i) = new Context(i)
      register(i, contexts(i))
      i += 1
    }
    var round = 0
    while (round < 3) {
      churn()
      System.gc()
      round += 1
    }
    i = 0
    while (i < Count) {
      val context = contexts(i)
      assertEquals(
        s"address of context $i",
        address(context),
        Library.getContext(i).toLong
      )
      assertSame(context, fromLibrary(i))
      assertEquals(i, fromLibrary(i).value)
      i += 1
    }
  }
}

object ForeignContextTest {
  final val Count = 256

  final class Context(val value: Int)

  @volatile private var sink: AnyRef = null

  @noinline private def toPtr(obj: AnyRef): Ptr[Byte] =
    fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(obj))

  @noinline private def fromLibrary(i: Int): Context =
    Intrinsics
      .castRawPtrToObject(toRawPtr(Library.getContext(i)))
      .asInstanceOf[Context]

  @noinline private def address(obj: AnyRef): Long =
    Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(obj))

  @noinline private def churn(): Unit = {
    var i = 0
    while (i < 100000) {
      sink = new Array[Byte](64)
      i += 1
    }
    sink = null
  }

  @extern private object Library {
    @name("test_library_set_context")
    def setContext(index: CInt, context: Ptr[Byte]): CInt = extern
    @name("test_library_set_data")
    def setData(index: CInt, data: CLongLong): CInt = extern
    @name("test_library_get_context")
    def getContext(index: CInt): Ptr[Byte] = extern
  }
}
