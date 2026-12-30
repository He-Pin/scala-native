package scala.scalanative.javalibintf

import java.nio._

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.unsafe._

object PointerBuffer {

  def wrapPointerByte(ptr: Any, length: Int): ByteBuffer =
    ByteBuffer.wrapPointerByte(ptr.asInstanceOf[Ptr[Byte]], length)

  def hasPointer(buffer: Buffer): Boolean =
    buffer.hasPointer()

  def pointer(buffer: Buffer): Any =
    buffer.pointer()

  def allocateDirectAligned(size: Int, alignment: Int): ByteBuffer =
    ByteBuffer.allocateDirectAligned(size, alignment)

  def freeDirect(buffer: ByteBuffer): Boolean =
    ByteBuffer.freeDirect(buffer)

  def maxDirectMemory(): Long =
    ByteBuffer.maxDirectMemory()

  def reservedDirectMemory(): Long =
    ByteBuffer.reservedDirectMemory()

}
