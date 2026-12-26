package scala.scalanative
package unsafe

import java.util.concurrent.atomic.AtomicBoolean

import scala.scalanative.runtime.{
  BooleanArray, ByteArray, CharArray, DoubleArray, FloatArray, GC, IntArray,
  Intrinsics, LongArray, RawPtr, ShortArray, fromRawPtr
}

/** A scoped pinning handle that temporarily prevents a moving garbage collector
 *  (such as Helix) from relocating the wrapped object until [[unpin]] is
 *  called, without permanently pinning its GC region.
 *
 *  Prefer [[usePinned]] to ensure deterministic unpinning even when an
 *  exception is thrown. Callers must not suspend a virtual thread while holding
 *  an active [[Pinned]] handle.
 */
final class Pinned[T <: AnyRef] private (
    private val pinnedRaw: RawPtr,
    private val pinnedObj: T
) {
  private val unpinned = new AtomicBoolean(false)

  /** Returns the pinned Scala object reference.
   *
   *  @throws java.lang.IllegalStateException
   *    if this handle has already been unpinned.
   */
  def get: T = {
    if (unpinned.get()) {
      throw new IllegalStateException("Pinned handle has already been unpinned")
    }
    pinnedObj
  }

  /** Returns the native address of the pinned object.
   *
   *  @throws java.lang.IllegalStateException
   *    if this handle has already been unpinned.
   */
  def addressOf: CVoidPtr = {
    if (unpinned.get()) {
      throw new IllegalStateException("Pinned handle has already been unpinned")
    }
    fromRawPtr[Byte](pinnedRaw)
  }

  /** Returns `true` if [[unpin]] has already been called. */
  def isUnpinned: Boolean = unpinned.get()

  /** Releases the transient pin. Calling [[unpin]] more than once is a safe
   *  no-op.
   */
  def unpin(): Unit = {
    if (unpinned.compareAndSet(false, true)) {
      GC.reachabilityFence(pinnedObj)
      GC.unpinScoped(pinnedRaw)
    }
  }
}

object Pinned {

  /** Acquires a scoped transient pin for `obj`.
   *
   *  Callers must invoke [[Pinned.unpin]] (ideally via [[usePinned]]) to allow
   *  the object's GC region to be evacuated and reclaimed again.
   */
  def create[T <: AnyRef](obj: T): Pinned[T] = {
    if (obj eq null) {
      throw new NullPointerException("Cannot pin null")
    }
    val raw = GC.pinScoped(Intrinsics.castObjectToRawPtr(obj))
    val resolved = Intrinsics.castRawPtrToObject(raw).asInstanceOf[T]
    new Pinned[T](raw, resolved)
  }

  implicit final class PinnedByteArrayOps(
      private val self: Pinned[Array[Byte]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Byte] =
      self.get.asInstanceOf[ByteArray].at(index)
  }

  implicit final class PinnedBooleanArrayOps(
      private val self: Pinned[Array[Boolean]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Boolean] =
      self.get.asInstanceOf[BooleanArray].at(index)
  }

  implicit final class PinnedCharArrayOps(
      private val self: Pinned[Array[Char]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Char] =
      self.get.asInstanceOf[CharArray].at(index)
  }

  implicit final class PinnedShortArrayOps(
      private val self: Pinned[Array[Short]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Short] =
      self.get.asInstanceOf[ShortArray].at(index)
  }

  implicit final class PinnedIntArrayOps(
      private val self: Pinned[Array[Int]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Int] =
      self.get.asInstanceOf[IntArray].at(index)
  }

  implicit final class PinnedLongArrayOps(
      private val self: Pinned[Array[Long]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Long] =
      self.get.asInstanceOf[LongArray].at(index)
  }

  implicit final class PinnedFloatArrayOps(
      private val self: Pinned[Array[Float]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Float] =
      self.get.asInstanceOf[FloatArray].at(index)
  }

  implicit final class PinnedDoubleArrayOps(
      private val self: Pinned[Array[Double]]
  ) extends AnyVal {
    @inline def addressOfElement(index: Int): Ptr[Double] =
      self.get.asInstanceOf[DoubleArray].at(index)
  }
}
