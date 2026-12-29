// format: off

// BEWARE: This file is generated - direct edits will be lost.
// Do not edit this it directly other than to remove
// personally identifiable information in sourceLocation lines.
// All direct edits to this file will be lost the next time it
// is generated.
//
// To generate this file manually execute the python scripts/gyb.py
// script under the project root. For example, from the project root:
//
//   scripts/gyb.py \
//     nativelib/src/main/scala/scala/scalanative/runtime/Arrays.scala.gyb \
//     --line-directive '' \
//     -o nativelib/src/main/scala/scala/scalanative/runtime/Arrays.scala
//
//  After executing the script, you may want to edit this file to remove
//  personally or build-system specific identifiable information.
//
//  The order elements in the output file depends upon the Python version
//  used to execute the gyb.py. Arrays.scala.gyb has a BEWARE: comment near
//  types.items() which gives details.
//
//  Python >= 3.6 should give a reproducible output order and reduce trivial
//  & annoying git differences.

package scala.scalanative
package runtime

import scalanative.unsafe._
import scalanative.unsigned._
import scalanative.annotation.alwaysinline
import scala.scalanative.memory.SafeZone
import scala.scalanative.runtime.Intrinsics._
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.meta.LinktimeInfo.isMultithreadingEnabled

sealed abstract class Array[T]
    extends java.io.Serializable
    with java.lang.Cloneable {

  /** Number of elements of the array. */
  @inline def length: Int = {
    // Mostly unused, typically Array.length is emitted as nir.Op.ArrayLength op
    val rawptr = castObjectToRawPtr(this)
    val lenptr = elemRawPtr(rawptr, MemoryLayout.Array.LengthOffset)
    loadInt(lenptr)
  }

  /** Size between elements in the array. */
  def stride: Int

  /** Pointer to the element. */
  @inline def at(i: Int): Ptr[T] = fromRawPtr[T](atRaw(i))

  /** Pointer to the element without a bounds check. */
  @inline def atUnsafe(i: Int): Ptr[T] = fromRawPtr[T](atRawUnsafe(i))

  /** Raw pointer to the element. */
  def atRaw(i: Int): RawPtr

  /** Raw pointer to the element without a bounds check. */
  def atRawUnsafe(i: Int): RawPtr

  /** Loads element at i, throws ArrayIndexOutOfBoundsException. */
  def apply(i: Int): T

  /** Stores value to element i, throws ArrayIndexOutOfBoundsException. */
  def update(i: Int, value: T): Unit

  /** Create a shallow copy of given array. */
  override def clone(): Array[T] = ??? // overriden in concrete classes
}

object Array {

  /** Address of element `index` of `array`, whose elements are
   *  `1 << log2ElemSize` bytes, without a type, null or bounds check. For javalib internals, e.g. java.lang.String,
   *  whose storage is an array of one of several types.
   */
  @alwaysinline def unsafeElemRawPtr(
      array: AnyRef,
      index: Int,
      log2ElemSize: Int
  ): RawPtr =
    elemRawPtr(
      castObjectToRawPtr(array),
      castLongToRawSize(
        MemoryLayout.Array.ValuesOffset.toLong + (index.toLong << log2ElemSize)
      )
    )

  def copy(from: AnyRef,
           fromPos: Int,
           to: AnyRef,
           toPos: Int,
           len: Int): Unit = {
    if (from == null || to == null) {
      throw new NullPointerException()
    } else if (!from.isInstanceOf[Array[_]]) {
      throwNotAnArray("from", from)
    } else if (!to.isInstanceOf[Array[_]]) {
      throwNotAnArray("to", to)
    } else {
      copy(from.asInstanceOf[Array[_]],
           fromPos,
           to.asInstanceOf[Array[_]],
           toPos,
           len)
    }
  }

  def copy(from: Array[_],
           fromPos: Int,
           to: Array[_],
           toPos: Int,
           len: Int): Unit = {
    if (from == null || to == null) {
      throw new NullPointerException()
    }
    val sameClass = ObjectHeader.rtti(castObjectToRawPtr(from)) ==
      ObjectHeader.rtti(castObjectToRawPtr(to))
    if (!sameClass &&
        !(from.isInstanceOf[ObjectArray] && to.isInstanceOf[ObjectArray])) {
      // Arrays of different primitives, or of primitives and references
      throwIncompatible(from, to)
    } else if (len < 0) {
      throw new ArrayIndexOutOfBoundsException("length is negative")
    } else if (len == 0) {
      ()
    } else if (fromPos < 0 || len > from.length - fromPos) {
      throwOutOfBounds(fromPos, from.length)
    } else if (toPos < 0 || len > to.length - toPos) {
      throwOutOfBounds(toPos, to.length)
    } else if (sameClass || isAssignable(from, to)) {
      val fromPtr = from.atRawUnsafe(fromPos)
      val toPtr   = to.atRawUnsafe(toPos)
      if (LinktimeInfo.gc.isHelix) {
        if (to.isInstanceOf[ObjectArray]) {
          GC.arraycopyRefs(toPtr, fromPtr, castIntToRawSizeUnsigned(len))
        } else {
          val size = to.stride * len
          ffi.memmove(toPtr, fromPtr, castIntToRawSizeUnsigned(size)): Unit
        }
      } else {
        val size    = to.stride * len
        ffi.memmove(toPtr, fromPtr, castIntToRawSizeUnsigned(size)): Unit
      }
    } else {
      checkedCopy(from.asInstanceOf[ObjectArray], fromPos,
                  to.asInstanceOf[ObjectArray], toPos, len)
    }
  }

  @noinline private def throwNotAnArray(what: String, value: AnyRef): Nothing =
    throw storeError("Cannot copy " + what + " ", value, ", not an array", null)

  @noinline private def throwIncompatible(from: Array[_], to: Array[_]): Nothing =
    throw storeError("Cannot copy from an array of class ", from,
                     " to an array of class ", to)

  // Names the classes of `first` and of `second`, unless null. Shared to keep
  // the error paths small.
  @noinline private def storeError(prefix: String,
                                   first: AnyRef,
                                   middle: String,
                                   second: AnyRef): ArrayStoreException = {
    val message = new java.lang.StringBuilder(prefix)
    message.append(first.getClass.getName).append(middle)
    if (second != null) message.append(second.getClass.getName)
    new ArrayStoreException(message.toString)
  }

  // Whether every element of `from` can be stored in `to`
  @noinline private def isAssignable(from: Array[_], to: Array[_]): Boolean =
    to.getClass.isAssignableFrom(from.getClass)

  // Copies elements until one cannot be stored in `to`, then throws
  @noinline private def checkedCopy(from: ObjectArray,
                                    fromPos: Int,
                                    to: ObjectArray,
                                    toPos: Int,
                                    len: Int): Unit = {
    val component = to.getClass.getComponentType
    // Consecutive elements often have the same class: test it only when it
    // changes
    var checked: RawPtr = null
    var i = 0
    while (i < len) {
      val elem = loadObject(from.atRawUnsafe(fromPos + i))
      if (elem != null) {
        val cls = ObjectHeader.rtti(castObjectToRawPtr(elem))
        if (cls != checked) {
          if (!component.isInstance(elem))
            throw storeError("Cannot store an instance of ", elem,
                             " in an array of class ", to)
          checked = cls
        }
      }
      storeObject(to.atRawUnsafe(toPos + i), elem)
      i += 1
    }
  }

  @deprecated(
     "Incorrect results, will be removed. Use `java.util.Arrays` instead",
     "0.5.9")
  def compare(left: AnyRef,
              leftPos: Int,
              right: AnyRef,
              rightPos: Int,
              len: Int): Int = {
    if (left == null || right == null) {
      throw new NullPointerException()
    } else if (!left.isInstanceOf[Array[_]]) {
      throw new IllegalArgumentException("left argument must be an array")
    } else if (!right.isInstanceOf[Array[_]]) {
      throw new IllegalArgumentException("right argument must be an array")
    } else {
      compare(left.asInstanceOf[Array[_]],
              leftPos,
              right.asInstanceOf[Array[_]],
              rightPos,
              len)
    }
  }

  @deprecated(
     "Incorrect results, will be removed. Use `java.util.Arrays` instead",
     "0.5.9")
  def compare(left: Array[_],
              leftPos: Int,
              right: Array[_],
              rightPos: Int,
              len: Int): Int = {
    if (left == null || right == null) {
      throw new NullPointerException()
    } else if (left.getClass != right.getClass) {
      throw new ArrayStoreException("Invalid array comparison.")
    } else if (len < 0) {
      throw new ArrayIndexOutOfBoundsException("length is negative")
    } else if (leftPos < 0 || len > left.length - leftPos) {
      throwOutOfBounds(leftPos, left.length)
    } else if (rightPos < 0 || len > right.length - rightPos) {
      throwOutOfBounds(rightPos, right.length)
    } else if (len == 0) {
      0
    } else {
      val leftPtr  = left.atRaw(leftPos)
      val rightPtr = right.atRaw(rightPos)
      ffi.memcmp(leftPtr, rightPtr, castIntToRawSizeUnsigned(len * left.stride))
    }
  }
}


final class BooleanArray private () extends Array[Boolean] {

  @inline def stride: Int = 1

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 1L * i.toLong))
  }

  @inline def apply(i: Int): Boolean = loadBoolean(atRaw(i))

  @inline def update(i: Int, value: Boolean): Unit = storeBoolean(atRaw(i), value)

  @inline override def clone(): BooleanArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[BooleanArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(1)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(1))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(1L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[BooleanArray]
    array
  }
}

object BooleanArray {

  @inline def alloc(length: Int): BooleanArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[BooleanArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray1(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(1))
    val array = castRawPtrToObject(arr).asInstanceOf[BooleanArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): BooleanArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[BooleanArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 1L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[BooleanArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 1)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): BooleanArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(1L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class CharArray private () extends Array[Char] {

  @inline def stride: Int = 2

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 2L * i.toLong))
  }

  @inline def apply(i: Int): Char = loadChar(atRaw(i))

  @inline def update(i: Int, value: Char): Unit = storeChar(atRaw(i), value)

  @inline override def clone(): CharArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[CharArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(2)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(2))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(2L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[CharArray]
    array
  }
}

object CharArray {

  @inline def alloc(length: Int): CharArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[CharArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray2(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(2))
    val array = castRawPtrToObject(arr).asInstanceOf[CharArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): CharArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[CharArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 2L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[CharArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 2)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): CharArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(2L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class ByteArray private () extends Array[Byte] {

  @inline def stride: Int = 1

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 1L * i.toLong))
  }

  @inline def apply(i: Int): Byte = loadByte(atRaw(i))

  @inline def update(i: Int, value: Byte): Unit = storeByte(atRaw(i), value)

  @inline override def clone(): ByteArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[ByteArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(1)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(1))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(1L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[ByteArray]
    array
  }
}

object ByteArray {

  @inline def alloc(length: Int): ByteArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[ByteArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray1(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(1))
    val array = castRawPtrToObject(arr).asInstanceOf[ByteArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): ByteArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[ByteArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 1L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[ByteArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 1)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): ByteArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(1L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class ShortArray private () extends Array[Short] {

  @inline def stride: Int = 2

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 2L * i.toLong))
  }

  @inline def apply(i: Int): Short = loadShort(atRaw(i))

  @inline def update(i: Int, value: Short): Unit = storeShort(atRaw(i), value)

  @inline override def clone(): ShortArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[ShortArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(2)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(2))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(2L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[ShortArray]
    array
  }
}

object ShortArray {

  @inline def alloc(length: Int): ShortArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[ShortArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray2(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(2))
    val array = castRawPtrToObject(arr).asInstanceOf[ShortArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): ShortArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[ShortArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 2L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[ShortArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 2)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): ShortArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(2L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class IntArray private () extends Array[Int] {

  @inline def stride: Int = 4

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 4L * i.toLong))
  }

  @inline def apply(i: Int): Int = loadInt(atRaw(i))

  @inline def update(i: Int, value: Int): Unit = storeInt(atRaw(i), value)

  @inline override def clone(): IntArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[IntArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(4)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(4))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(4L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[IntArray]
    array
  }
}

object IntArray {

  @inline def alloc(length: Int): IntArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[IntArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray4(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(4))
    val array = castRawPtrToObject(arr).asInstanceOf[IntArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): IntArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[IntArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 4L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[IntArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 4)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): IntArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(4L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class LongArray private () extends Array[Long] {

  @inline def stride: Int = 8

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 8L * i.toLong))
  }

  @inline def apply(i: Int): Long = loadLong(atRaw(i))

  @inline def update(i: Int, value: Long): Unit = storeLong(atRaw(i), value)

  @inline override def clone(): LongArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[LongArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(8)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(8))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(8L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[LongArray]
    array
  }
}

object LongArray {

  @inline def alloc(length: Int): LongArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[LongArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray8(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(8))
    val array = castRawPtrToObject(arr).asInstanceOf[LongArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): LongArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[LongArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 8L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[LongArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 8)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): LongArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(8L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class FloatArray private () extends Array[Float] {

  @inline def stride: Int = 4

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 4L * i.toLong))
  }

  @inline def apply(i: Int): Float = loadFloat(atRaw(i))

  @inline def update(i: Int, value: Float): Unit = storeFloat(atRaw(i), value)

  @inline override def clone(): FloatArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[FloatArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(4)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(4))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(4L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[FloatArray]
    array
  }
}

object FloatArray {

  @inline def alloc(length: Int): FloatArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[FloatArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray4(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(4))
    val array = castRawPtrToObject(arr).asInstanceOf[FloatArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): FloatArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[FloatArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 4L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[FloatArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 4)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): FloatArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(4L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class DoubleArray private () extends Array[Double] {

  @inline def stride: Int = 8

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 8L * i.toLong))
  }

  @inline def apply(i: Int): Double = loadDouble(atRaw(i))

  @inline def update(i: Int, value: Double): Unit = storeDouble(atRaw(i), value)

  @inline override def clone(): DoubleArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[DoubleArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfPrim(
          arrcls,
          src,
          castIntToRawSize(0),
          lenSize,
          lenSize,
          castIntToRawSize(8)
        )
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(8))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(8L * length.toLong)
        )
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[DoubleArray]
    array
  }
}

object DoubleArray {

  @inline def alloc(length: Int): DoubleArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[DoubleArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocArray8(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(8))
    val array = castRawPtrToObject(arr).asInstanceOf[DoubleArray]
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): DoubleArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[DoubleArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 8L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[DoubleArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), 8)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): DoubleArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(8L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}

final class ObjectArray private () extends Array[Object] {

  @inline def stride: Int = (if (LinktimeInfo.isCompressedRefsEnabled) 4 else castRawSizeToInt(Intrinsics.sizeOf[RawPtr]))

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + stride.toLong * i.toLong))
  }

  @inline def apply(i: Int): Object = loadObject(atRaw(i))

  // Derives the element address from `this` in place, so that code generation
  // sees the containing heap array directly without relying on inlining `atRaw`.
  @inline def update(i: Int, value: Object): Unit =
    if (i < 0 || i >= length) throwOutOfBounds(i, length)
    else {
      val rawptr = castObjectToRawPtr(this)
      val offset = castLongToRawSize(
        MemoryLayout.Array.ValuesOffset.toLong + stride.toLong * i.toLong
      )
      storeObject(elemRawPtr(rawptr, offset), value)
    }

  @inline override def clone(): ObjectArray = {
    val src     = castObjectToRawPtr(this)
    // Keeps the class of this array, which can be a subclass of ObjectArray
    val arrcls  = ObjectHeader.rtti(src)
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        GC.copyOfRefs(arrcls, src, castIntToRawSize(0), lenSize, lenSize)
      } else {
        val raw = GC.alloc_array(arrcls, lenSize, castIntToRawSize(stride))
        ffi.memcpy(
          elemRawPtr(raw, MemoryLayout.Array.ValuesOffset),
          elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
          castLongToRawSize(stride.toLong * length.toLong)
        ): Unit
        raw
      }
    val array = castRawPtrToObject(arr).asInstanceOf[ObjectArray]
    array
  }
}

object ObjectArray {

  @inline private def elementStride: Int =
    if (LinktimeInfo.isCompressedRefsEnabled) 4
    else castRawSizeToInt(Intrinsics.sizeOf[RawPtr])

  @inline def alloc(length: Int): ObjectArray =
    alloc(length, castObjectToRawPtr(classOf[ObjectArray]))

  @inline def alloc(length: Int, zone: SafeZone): ObjectArray =
    alloc(length, castObjectToRawPtr(classOf[ObjectArray]), zone)

  @inline def snapshot(length: Int, data: RawPtr): ObjectArray =
    snapshot(length, castObjectToRawPtr(classOf[ObjectArray]), data)

  // Allocates an array of the same class as `array`, which must not be null
  @inline def allocLike(array: ObjectArray, length: Int): ObjectArray =
    alloc(length, ObjectHeader.rtti(castObjectToRawPtr(array)))

  // `arrayClass` is the RTTI of the array class, see ArrayClasses
  @inline def alloc(length: Int, arrayClass: RawPtr): ObjectArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) {
        if (LinktimeInfo.isCompressedRefsEnabled ||
            LinktimeInfo.is32BitPlatform)
          GC.helixAllocArray4(arrayClass, lenSize)
        else
          GC.helixAllocArray8(arrayClass, lenSize)
      } else {
        GC.alloc_array(arrayClass, lenSize, castIntToRawSize(elementStride))
      }
    castRawPtrToObject(arr).asInstanceOf[ObjectArray]
  }

  @inline def alloc(length: Int, arrayClass: RawPtr, zone: SafeZone): ObjectArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + elementStride.toLong * length.toLong)
    val arr = zone.allocImpl(arrayClass, arrsize)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    storeInt(elemRawPtr(arr, MemoryLayout.Array.StrideOffset), elementStride)
    castRawPtrToObject(arr).asInstanceOf[ObjectArray]
  }

  @inline def snapshot(length: Int, arrayClass: RawPtr, data: RawPtr): ObjectArray = {
    val arr  = alloc(length, arrayClass)
    if(length > 0) {
      if (LinktimeInfo.isCompressedRefsEnabled) {
        val ptrSize = castRawSizeToInt(Intrinsics.sizeOf[RawPtr])
        var i = 0
        while (i < length) {
          val elem = castRawPtrToObject(
            loadRawPtr(elemRawPtr(data, castLongToRawSize(ptrSize.toLong * i.toLong)))
          )
          storeObject(arr.atRawUnsafe(i), elem)
          i += 1
        }
      } else {
        val dst  = arr.atRawUnsafe(0)
        if (LinktimeInfo.gc.isHelix) {
          GC.arraycopyRefs(dst, data, castIntToRawSizeUnsigned(length))
        } else {
          val size = castLongToRawSize(elementStride.toLong * length.toLong)
          ffi.memcpy(dst, data, size): Unit
        }
      }
    }
    arr
  }
}

/** Implementation of Array[Byte] potentially containing pointers to other GC allocated objects. Unlike [[ByteArray]] it is conservatively scanned. When running with Immix or Commix GC allows to set [[scannableLimit]] of maximal number of bytes to scan.  */
final class BlobArray private () extends Array[Byte] {
  @alwaysinline private def limitPtr: RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, MemoryLayout.Array.StrideOffset)
  }
  /** Maximal number of elements to scan by the garbage collector (best effort) */
  @inline def scannableLimit: Int = -loadInt(limitPtr)
  /** Set maximal number of elements to scan by the garbage collector (best effort), new limit needs to smaller or equal to length of array  */
  @inline def scannableLimit_=(v: Int): Unit = {
    if(v < 0 || v > length) throwOutOfBounds(v, length)
    else setScannableLimitUnsafe(v)
  }
  /** Set maximal number of elements to scan by the garbage collector (best effort), new limit needs to smaller or equal to length of array. This version of scannableLimit setter is not checking the bound of argument. */
  @inline def setScannableLimitUnsafe(v: Int): Unit = storeInt(limitPtr, -v)

  /** Set maximal number of elements to scan by the garbage collector (best effort), new limit needs to smaller or equal to length of array  */
  @inline def withScannableLimit(v: Int): this.type = {
    scannableLimit = v
    this
  }

  @inline def stride: Int = 1

  @inline def atRaw(i: Int): RawPtr =
    if (i < 0 || i >= length) {
      throwOutOfBounds(i, length)
    } else {
      atRawUnsafe(i)
    }

  @inline def atRawUnsafe(i: Int): RawPtr = {
    val rawptr = castObjectToRawPtr(this)
    elemRawPtr(rawptr, castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 1L * i.toLong))
  }

  @inline def apply(i: Int): Byte = loadByte(atRaw(i))

  @inline def update(i: Int, value: Byte): Unit = storeByte(atRaw(i), value)

  @inline override def clone(): BlobArray = {
    val src     = castObjectToRawPtr(this)
    val arrcls  = castObjectToRawPtr(classOf[BlobArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocBlobArray(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(1))
    ffi.memcpy(
      elemRawPtr(arr, MemoryLayout.Array.ValuesOffset),
      elemRawPtr(src, MemoryLayout.Array.ValuesOffset),
      castLongToRawSize(1L * length.toLong)
    )
    val array = castRawPtrToObject(arr).asInstanceOf[BlobArray]
    array.setScannableLimitUnsafe(this.scannableLimit)
    array
  }
}

object BlobArray {

  @inline def alloc(length: Int): BlobArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = castObjectToRawPtr(classOf[BlobArray])
    val lenSize = castIntToRawSizeUnsigned(length)
    val arr =
      if (LinktimeInfo.gc.isHelix) GC.helixAllocBlobArray(arrcls, lenSize)
      else GC.alloc_array(arrcls, lenSize, castIntToRawSize(1))
    val array = castRawPtrToObject(arr).asInstanceOf[BlobArray]
    array.setScannableLimitUnsafe(length)
    array
  }

  @inline def alloc(length: Int, zone: SafeZone): BlobArray = {
    if (length < 0) {
      throw new NegativeArraySizeException
    }
    val arrcls  = classOf[BlobArray]
    val arrsize = castLongToRawSize(MemoryLayout.Array.ValuesOffset.toLong + 1L * length.toLong)
    val arr = zone.allocImpl(castObjectToRawPtr(arrcls), arrsize)
    val array = castRawPtrToObject(arr).asInstanceOf[BlobArray]
    storeInt(elemRawPtr(arr, MemoryLayout.Array.LengthOffset), length)
    array.setScannableLimitUnsafe(length)
    array
  }

  @inline def snapshot(length: Int, data: RawPtr): BlobArray = {
    val arr  = alloc(length)
    if(length > 0) {
      val dst  = arr.atRawUnsafe(0)
      val src  = data
      val size = castLongToRawSize(1L * length.toLong)
      ffi.memcpy(dst, src, size): Unit
    }
    arr
  }
}
