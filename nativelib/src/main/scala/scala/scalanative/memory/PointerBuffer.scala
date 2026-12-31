package scala.scalanative.memory

import java.nio._

import scala.language.implicitConversions

import scala.scalanative.javalibintf.{PointerBuffer => Intf}
import scala.scalanative.unsafe._

/** Factory methods to create direct buffers from valid memory pointers.
 *
 *  All buffers created by the methods of this object are direct buffers with
 *  the native byte order of the platform.
 */
object PointerBuffer {

  /** Wraps a [[scala.scalanative.unsafe.Ptr]] pointing to memory of given size
   *  expressed in number of bytes, in a direct
   *  [[java.nio.ByteBuffer ByteBuffer]]
   */
  def wrap(ptr: Ptr[Byte], size: Int): ByteBuffer =
    Intf.wrapPointerByte(ptr, size)

  /** Allocates a zeroed off-heap direct [[java.nio.ByteBuffer ByteBuffer]]
   *  aligned to `alignment` bytes (power of two, or `0` for automatic alignment
   *  where buffers `>= pageSize` are OS page-aligned for `io_uring` /
   *  `O_DIRECT`). Tracked against `MaxDirectMemorySize` and automatically freed
   *  via `Cleaner` when unreachable unless released earlier with
   *  [[freeDirect]].
   */
  def allocateDirectAligned(size: Int, alignment: Int): ByteBuffer =
    Intf.allocateDirectAligned(size, alignment)

  /** Deterministically and idempotently frees the off-heap backing memory of a
   *  direct [[java.nio.ByteBuffer ByteBuffer]] allocated via
   *  `ByteBuffer.allocateDirect` or [[allocateDirectAligned]], immediately
   *  returning its quota to `MaxDirectMemorySize` without waiting for GC.
   *
   *  Unsafe contract: the caller must guarantee that neither `buffer` nor any
   *  slice, duplicate, or typed view derived from it is accessed after this
   *  call. Safe to invoke multiple times or concurrently with GC cleanup.
   */
  def freeDirect(buffer: ByteBuffer): Boolean =
    Intf.freeDirect(buffer)

  /** Effective maximum off-heap direct buffer memory limit in bytes. */
  def maxDirectMemory(): Long =
    Intf.maxDirectMemory()

  /** Currently reserved off-heap direct buffer memory in bytes. */
  def reservedDirectMemory(): Long =
    Intf.reservedDirectMemory()
}

/** Additional operations on a [[java.nio.Buffer Buffer]] with interoperability
 *  with ScalaNative PointerBuffers.
 */
final class PointerBufferOps[ElementType] private (private val buffer: Buffer)
    extends AnyVal {

  /** Tests whether this direct buffer has a valid associated
   *  [[scala.scalanative.unsafe.Ptr]].
   *
   *  If this buffer is read-only, returns false.
   */
  def hasPointer(): Boolean =
    Intf.hasPointer(buffer)

  /** [[scala.scalanative.unsafe.Ptr]] backing this direct buffer _(optional
   *  operation)_.
   *
   *  @throws UnsupportedOperationException
   *    If this buffer does not have a backing [[scala.scalanative.unsafe.Ptr]],
   *    i.e., !hasPointer().
   */
  def pointer(): Ptr[ElementType] =
    Intf.pointer(buffer).asInstanceOf[Ptr[ElementType]]
}

/** Extensions to [[java.nio.Buffer Buffer]]s for interoperability with
 *  ScalaNative pointers.
 */
object PointerBufferOps {
  implicit def bufferOps(buffer: Buffer): PointerBufferOps[_] =
    new PointerBufferOps(buffer)

  implicit def byteBufferOps(buffer: ByteBuffer): PointerBufferOps[Byte] =
    new PointerBufferOps(buffer)

  implicit def charBufferOps(buffer: CharBuffer): PointerBufferOps[Char] =
    new PointerBufferOps(buffer)

  implicit def shortBufferOps(buffer: ShortBuffer): PointerBufferOps[Short] =
    new PointerBufferOps(buffer)

  implicit def intBufferOps(buffer: IntBuffer): PointerBufferOps[Int] =
    new PointerBufferOps(buffer)

  implicit def longBufferOps(buffer: LongBuffer): PointerBufferOps[Long] =
    new PointerBufferOps(buffer)

  implicit def floatBufferOps(buffer: FloatBuffer): PointerBufferOps[Float] =
    new PointerBufferOps(buffer)

  implicit def doubleBufferOps(buffer: DoubleBuffer): PointerBufferOps[Double] =
    new PointerBufferOps(buffer)
}
