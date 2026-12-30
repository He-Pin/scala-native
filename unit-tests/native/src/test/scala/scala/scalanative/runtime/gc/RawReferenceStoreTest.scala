package scala.scalanative.runtime.gc

import org.junit.Assert._
import org.junit.Assume._
import org.junit.Test

import scala.scalanative.annotation.nooptimize
import scala.scalanative.concurrent.atomic._
import scala.scalanative.libc.stdatomic
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.{
  GC, Intrinsics, ObjectArray, RawPtr, fromRawPtr
}

object RawReferenceStoreTest {
  final class Payload(val x: Long, val y: Long)
  final class Junk(val a: Long)

  // The slot and the value come from the caller: the compiler knows neither
  // the object written into nor that the value is a reference (PR #5291).
  @noinline @nooptimize def put(slot: RawPtr, value: RawPtr): Unit =
    Intrinsics.storeRawPtr(slot, value)

  @noinline @nooptimize def fill(array: Array[AnyRef], i: Int, v: Int): Unit =
    put(
      array.asInstanceOf[ObjectArray].atRaw(i),
      Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
    )

  @noinline @nooptimize def putObj(slot: RawPtr, value: Object): Unit =
    Intrinsics.storeObject(slot, value)

  @noinline @nooptimize def fillObj(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit =
    putObj(
      array.asInstanceOf[ObjectArray].atRaw(i),
      new Payload(v, ~v.toLong)
    )

  // Intra-method `Ptrtoint` -> integer `Op.Store` (`storeLong` / `storeRawSize`)
  // where the reference is converted to an integer in the same method and
  // written directly into a raw heap slot.
  @noinline @nooptimize def fillPtrToIntLong(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit = {
    val slot = array.asInstanceOf[ObjectArray].atRaw(i)
    val rawAddr =
      Intrinsics.castRawPtrToLong(
        Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
      )
    Intrinsics.storeLong(slot, rawAddr)
  }

  @noinline @nooptimize def fillPtrToIntSize(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit = {
    val slot = array.asInstanceOf[ObjectArray].atRaw(i)
    val rawSize =
      if (LinktimeInfo.is32BitPlatform)
        Intrinsics.castIntToRawSize(
          Intrinsics.castRawPtrToInt(
            Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
          )
        )
      else
        Intrinsics.castLongToRawSize(
          Intrinsics.castRawPtrToLong(
            Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
          )
        )
    Intrinsics.storeRawSize(slot, rawSize)
  }

  @noinline @nooptimize def fillPtrToIntMutableVar(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit = {
    val slot = array.asInstanceOf[ObjectArray].atRaw(i)
    var rawSize =
      if (LinktimeInfo.is32BitPlatform)
        Intrinsics.castIntToRawSize(
          Intrinsics.castRawPtrToInt(
            Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
          )
        )
      else
        Intrinsics.castLongToRawSize(
          Intrinsics.castRawPtrToLong(
            Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
          )
        )
    if ((v & 1) == 999999) {
      rawSize = Intrinsics.castIntToRawSize(0)
    }
    Intrinsics.storeRawSize(slot, rawSize)
  }

  // Failed atomic CAS where `expected` points into a tenured heap slot and the
  // target slot holds the sole reference to a young object before being cleared.
  @noinline @nooptimize def fillFailedCasIntptr(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit = {
    val expectedSlot = array.asInstanceOf[ObjectArray].atRaw(i)
    Intrinsics.storeRawPtr(expectedSlot, null)
    val atomicSlot = Intrinsics.stackalloc[RawPtr]()
    val witness = Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
    Intrinsics.storeRawPtr(atomicSlot, witness)
    val swapped =
      stdatomic
        .atomic_compare_exchange_strong[scala.scalanative.unsafe.Ptr[Byte]](
          fromRawPtr[scala.scalanative.unsafe.Ptr[Byte]](atomicSlot),
          fromRawPtr[scala.scalanative.unsafe.Ptr[Byte]](expectedSlot),
          null
        )
    assertFalse(swapped)
    Intrinsics.storeRawPtr(atomicSlot, null)
  }

  @noinline @nooptimize def fillFailedCasRef(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit = {
    val expectedSlot = array.asInstanceOf[ObjectArray].atRaw(i)
    Intrinsics.storeRawPtr(expectedSlot, null)
    val atomicSlot = Intrinsics.stackalloc[RawPtr]()
    val witness = Intrinsics.castObjectToRawPtr(new Payload(v, ~v.toLong))
    Intrinsics.storeRawPtr(atomicSlot, witness)
    val swapped =
      stdatomic.atomic_compare_exchange_strong_ref[AnyRef](
        fromRawPtr[AnyRef](atomicSlot),
        fromRawPtr[AnyRef](expectedSlot),
        null
      )
    assertFalse(swapped)
    Intrinsics.storeRawPtr(atomicSlot, null)
  }

  @noinline @nooptimize def fillNirAtomicOps(
      array: Array[AnyRef],
      i: Int,
      v: Int
  ): Unit = {
    val payload = new Payload(v, ~v.toLong)
    (i & 3) match {
      case 0 => array(i).atomic.store(payload, MemoryOrder.Release)
      case 1 =>
        val _ = array(i).atomic.exchange(payload, MemoryOrder.AcqRel)
      case 2 =>
        val cur = array(i).atomic.load(MemoryOrder.Acquire)
        assertTrue(array(i).atomic.compareAndSet(cur, payload))
      case _ =>
        val cur = array(i).atomic.load(MemoryOrder.Relaxed)
        assertSame(cur, array(i).atomic.compareAndExchange(cur, payload))
    }
  }

  @noinline @nooptimize def churn(count: Int): Long = {
    var sum = 0L
    var i = 0
    while (i < count) { sum += new Junk(i).a; i += 1 }
    sum
  }

  // Allocates until the GC has collected twice; false when the heap is so
  // large that it does not within the bound.
  def churnUntilCollected(): Boolean = {
    def collections = GC.getStatsCollectionTotal().toLong
    val before = collections
    var batches = 0
    while (collections < before + 2 && batches < 256) {
      churn(250000)
      batches += 1
    }
    collections >= before + 2
  }
}

class RawReferenceStoreTest {
  import RawReferenceStoreTest._

  /* A generational collector has to learn about a reference stored into an
   * object that survived earlier collections, also when the store is a raw
   * pointer store.
   */
  @Test def referencesStoredThroughRawPointersSurvive(): Unit = {
    assumeFalse("requires a collecting GC", LinktimeInfo.gc.isNone)
    assumeFalse(
      "raw 64-bit pointer stores into ObjectArray require uncompressed references",
      LinktimeInfo.isCompressedRefsEnabled
    )
    verifyStoreSurvives(fill)
  }

  @Test def referencesStoredThroughStoreObjectSurvive(): Unit = {
    assumeFalse("requires a collecting GC", LinktimeInfo.gc.isNone)
    verifyStoreSurvives(fillObj)
  }

  @Test def referencesStoredThroughIntraMethodPtrToIntSurvive(): Unit = {
    assumeFalse("requires a collecting GC", LinktimeInfo.gc.isNone)
    assumeFalse(
      "raw pointer-sized integer stores into ObjectArray require uncompressed references",
      LinktimeInfo.isCompressedRefsEnabled
    )
    if (!LinktimeInfo.is32BitPlatform) {
      verifyStoreSurvives(fillPtrToIntLong)
    }
    verifyStoreSurvives(fillPtrToIntSize)
    verifyStoreSurvives(fillPtrToIntMutableVar)
  }

  @Test def referencesWrittenByFailedCasIntptrIntoOldExpectedSlotSurvive()
      : Unit = {
    assumeFalse("requires a collecting GC", LinktimeInfo.gc.isNone)
    assumeFalse(
      "wide expectedPtr into ObjectArray requires uncompressed references",
      LinktimeInfo.isCompressedRefsEnabled
    )
    verifyStoreSurvives(fillFailedCasIntptr)
  }

  @Test def referencesWrittenByFailedCasRefIntoOldExpectedSlotSurvive()
      : Unit = {
    assumeFalse("requires a collecting GC", LinktimeInfo.gc.isNone)
    assumeFalse(
      "wide expectedPtr into ObjectArray requires uncompressed references",
      LinktimeInfo.isCompressedRefsEnabled
    )
    verifyStoreSurvives(fillFailedCasRef)
  }

  @Test def referencesStoredThroughNirAtomicsSurvive(): Unit = {
    assumeFalse("requires a collecting GC", LinktimeInfo.gc.isNone)
    verifyStoreSurvives(fillNirAtomicOps)
  }

  private def verifyStoreSurvives(
      store: (Array[AnyRef], Int, Int) => Unit
  ): Unit = {
    val array = new Array[AnyRef](512)
    System.gc()
    System.gc()
    var round = 0
    while (round < 4) {
      var i = 0
      while (i < array.length) { store(array, i, i + round); i += 1 }
      if (!churnUntilCollected()) {
        // Trigger collections explicitly when default max heap is large.
        GC.collect()
        GC.collect()
      }
      i = 0
      while (i < array.length) {
        val expected = i + round
        array(i) match {
          case p: Payload =>
            assertEquals(s"round=$round i=$i", expected.toLong, p.x)
            assertEquals(s"round=$round i=$i", ~expected.toLong, p.y)
          case other => fail(s"round=$round i=$i: $other")
        }
        i += 1
      }
      round += 1
    }
  }
}
