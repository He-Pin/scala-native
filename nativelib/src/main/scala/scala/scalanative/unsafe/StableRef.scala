package scala.scalanative
package unsafe

import scala.scalanative.runtime.{GC, Intrinsics}

/** A stable off-heap indirect reference to a Scala object that can be passed
 *  through C `void *` userdata pointers (e.g. `CFuncPtr` callbacks) while
 *  allowing moving collectors (such as Helix) to relocate and compact the
 *  underlying object with zero region pinning.
 *
 *  Every [[StableRef]] acts as a strong GC root until [[dispose]] is called.
 *  Failing to dispose a [[StableRef]] retains its target indefinitely.
 */
final class StableRef[T <: AnyRef] private (private val handle: CVoidPtr)
    extends AnyVal {

  /** Returns the current Scala object referenced by this handle.
   *
   *  @throws java.lang.IllegalStateException
   *    if this handle has already been disposed.
   */
  def get: T = {
    val raw = GC.stableRefGet(handle)
    if (raw == null) {
      throw new IllegalStateException("StableRef has already been disposed")
    }
    Intrinsics.castRawPtrToObject(raw).asInstanceOf[T]
  }

  /** Returns the stable off-heap pointer value suitable for C `void *` userdata
   *  fields. Recover the handle via [[StableRef.fromCVoidPtr]].
   */
  @inline def asCVoidPtr: CVoidPtr = handle

  /** Disposes this handle, releasing its strong GC root and recycling its
   *  off-heap indirect slot. Calling [[dispose]] more than once is a safe
   *  no-op.
   */
  def dispose(): Unit = GC.stableRefDispose(handle)
}

object StableRef {

  /** Allocates a new [[StableRef]] keeping `value` strongly reachable until
   *  [[StableRef.dispose]] is called.
   *
   *  @throws java.lang.NullPointerException
   *    if `value` is `null`.
   */
  def create[T <: AnyRef](value: T): StableRef[T] = {
    if (value eq null) {
      throw new NullPointerException("Cannot create StableRef for null")
    }
    val h = GC.stableRefCreate(Intrinsics.castObjectToRawPtr(value))
    if (h == null) {
      throw new OutOfMemoryError("Failed to allocate StableRef slot")
    }
    new StableRef[T](h)
  }

  /** Reconstructs a [[StableRef]] from a pointer previously obtained via
   *  [[StableRef.asCVoidPtr]].
   *
   *  @throws java.lang.NullPointerException
   *    if `ptr` is `null`.
   */
  def fromCVoidPtr[T <: AnyRef](ptr: CVoidPtr): StableRef[T] = {
    if (ptr == null) {
      throw new NullPointerException(
        "Cannot create StableRef from null pointer"
      )
    }
    new StableRef[T](ptr)
  }
}
