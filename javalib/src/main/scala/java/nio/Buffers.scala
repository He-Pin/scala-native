// format: off
package java.nio

// Ported from Scala.js
// Also has JDK 11 & 16 Additions for Scala Native
import scala.scalanative.unsafe
import scala.scalanative.unsafe.UnsafeRichArray
import scala.scalanative.runtime.{RawPtr, fromRawPtr, toRawPtr}
import scala.scalanative.runtime.Intrinsics
import scala.scalanative.annotation.alwaysinline

import java.{util => ju}

object ByteBuffer {
  private final val HashSeed = -547316498 // "java.nio.ByteBuffer".##

  def allocate(capacity: Int): ByteBuffer = wrap(new Array[Byte](capacity))

  @inline private def compareElems(x: Byte, y: Byte): Int =
    java.lang.Byte.compare(x, y)

  def allocateDirect(capacity: Int): ByteBuffer = DirectMemory.allocate(capacity, 0)

  def wrap(array: Array[Byte], offset: Int, length: Int): ByteBuffer =
    HeapByteBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Byte]): ByteBuffer =  wrap(array, 0, array.length)


    // Extended API
  def wrapPointerByte(array: unsafe.Ptr[Byte], length: Int): ByteBuffer =
    PointerByteBuffer.wrap(array, length)

  def allocateDirectAligned(capacity: Int, alignment: Int): ByteBuffer =
    DirectMemory.allocate(capacity, alignment)

  def freeDirect(buffer: ByteBuffer): Boolean =
    DirectMemory.freeDirect(buffer)

  def maxDirectMemory(): Long =
    DirectMemory.maxDirectMemory()

  def reservedDirectMemory(): Long =
    DirectMemory.reservedDirectMemory()
}

abstract class ByteBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Byte],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[ByteBuffer]
  {
  private[nio] type ElementType = Byte
  private[nio] type BufferType = ByteBuffer

  private[nio] var _isBigEndian: Boolean = true

  /** @since JDK 11 */
  @noinline
  def mismatch(that: ByteBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: ByteBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 1 &&
          ByteBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          0
        )
      while (i < len &&
          ByteBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          ByteBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[ByteBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Byte], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Byte], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.ByteArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): ByteBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): ByteBuffer

  def duplicate(): ByteBuffer

  def asReadOnlyBuffer(): ByteBuffer

  def get(): Byte = load(getPosAndAdvanceRead())

  def put(elem: Byte): ByteBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Byte = load(validateIndex(index))

  def put(index: Int, elem: Byte): ByteBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Byte], offset: Int, length: Int): ByteBuffer = GenBuffer[ByteBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Byte]): ByteBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Byte], offset: Int, length: Int): ByteBuffer = GenBuffer[ByteBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Byte]): ByteBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Byte], offset: Int, length: Int): ByteBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Byte]): ByteBuffer =
    get(dst, 0, dst.length)


  @noinline
  def put(src: ByteBuffer): ByteBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: ByteBuffer, offset: Int, length: Int): ByteBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: ByteBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 1
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 1
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Byte], offset: Int, length: Int): ByteBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Byte]): ByteBuffer =
    put(src, 0, src.length)


  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Byte] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): ByteBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): ByteBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): ByteBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): ByteBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): ByteBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): ByteBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): ByteBuffer = {
    super.rewind()
    this
  }

  def compact(): ByteBuffer

  def isDirect(): Boolean


  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = ByteBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: ByteBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: ByteBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        ByteBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  final def order(): ByteOrder =
    if (_isBigEndian) ByteOrder.BIG_ENDIAN
    else ByteOrder.LITTLE_ENDIAN
  final def order(bo: ByteOrder): ByteBuffer = {
    if (bo == null)
      throw new NullPointerException
    _isBigEndian = bo == ByteOrder.BIG_ENDIAN
    this
  }
  // Since JDK 9
  final def alignedSlice(unitSize: Int): ByteBuffer = {
    val pos = position()
    val lim = limit()
    val alignedPos = alignmentOffset(pos, unitSize) match {
      case n if n > 0 => pos + (unitSize - n)
      case _ => pos
    }
    val alignedLimit = (lim - alignmentOffset(lim, unitSize))
    if(alignedPos > lim || alignedLimit < pos) slice(pos, 0)
    else slice(alignedPos, alignedLimit - alignedPos)
  }
   // Since JDK 9
  final def alignmentOffset(index: Int, unitSize: Int): Int = {
    require(index >= 0, "Index less then zero: " + index)
    require(unitSize >= 1 && (unitSize & (unitSize - 1)) == 0, "Unit size not a power of two: " + unitSize)
    if(unitSize > 1 && !isDirect()) throw new UnsupportedOperationException("Unit size unsupported for non-direct buffers: " + unitSize)
    ((this.address.toLong + index) & (unitSize -1)).toInt
  }

  def asCharBuffer(): CharBuffer
  def getChar(): Char = loadChar(getPosAndAdvanceRead(2))
  def putChar(value: Char): ByteBuffer = {
    ensureNotReadOnly()
    storeChar(getPosAndAdvanceWrite(2), value)
  }
  def getChar(index: Int): Char = loadChar(validateIndex(index, 2))
  def putChar(index: Int, value: Char): ByteBuffer = {
    ensureNotReadOnly()
    storeChar(validateIndex(index, 2), value)
  }
  @alwaysinline private def loadChar(index: Int): Char = {
    val value = Intrinsics.loadChar(Intrinsics.elemRawPtr(rawAddress, index))
    val maybeReversed = if (isBigEndian) java.lang.Character.reverseBytes(value) else value
    maybeReversed
  }
  @alwaysinline private def storeChar(index: Int, value: Char): ByteBuffer = {
    val maybeReversed = if (isBigEndian) java.lang.Character.reverseBytes(value) else value
    Intrinsics.storeChar(Intrinsics.elemRawPtr(rawAddress, index), maybeReversed)
    this
  }
  def asShortBuffer(): ShortBuffer
  def getShort(): Short = loadShort(getPosAndAdvanceRead(2))
  def putShort(value: Short): ByteBuffer = {
    ensureNotReadOnly()
    storeShort(getPosAndAdvanceWrite(2), value)
  }
  def getShort(index: Int): Short = loadShort(validateIndex(index, 2))
  def putShort(index: Int, value: Short): ByteBuffer = {
    ensureNotReadOnly()
    storeShort(validateIndex(index, 2), value)
  }
  @alwaysinline private def loadShort(index: Int): Short = {
    val value = Intrinsics.loadShort(Intrinsics.elemRawPtr(rawAddress, index))
    val maybeReversed = if (isBigEndian) java.lang.Short.reverseBytes(value) else value
    maybeReversed
  }
  @alwaysinline private def storeShort(index: Int, value: Short): ByteBuffer = {
    val maybeReversed = if (isBigEndian) java.lang.Short.reverseBytes(value) else value
    Intrinsics.storeShort(Intrinsics.elemRawPtr(rawAddress, index), maybeReversed)
    this
  }
  def asIntBuffer(): IntBuffer
  def getInt(): Int = loadInt(getPosAndAdvanceRead(4))
  def putInt(value: Int): ByteBuffer = {
    ensureNotReadOnly()
    storeInt(getPosAndAdvanceWrite(4), value)
  }
  def getInt(index: Int): Int = loadInt(validateIndex(index, 4))
  def putInt(index: Int, value: Int): ByteBuffer = {
    ensureNotReadOnly()
    storeInt(validateIndex(index, 4), value)
  }
  @alwaysinline private def loadInt(index: Int): Int = {
    val value = Intrinsics.loadInt(Intrinsics.elemRawPtr(rawAddress, index))
    val maybeReversed = if (isBigEndian) java.lang.Integer.reverseBytes(value) else value
    maybeReversed
  }
  @alwaysinline private def storeInt(index: Int, value: Int): ByteBuffer = {
    val maybeReversed = if (isBigEndian) java.lang.Integer.reverseBytes(value) else value
    Intrinsics.storeInt(Intrinsics.elemRawPtr(rawAddress, index), maybeReversed)
    this
  }
  def asLongBuffer(): LongBuffer
  def getLong(): Long = loadLong(getPosAndAdvanceRead(8))
  def putLong(value: Long): ByteBuffer = {
    ensureNotReadOnly()
    storeLong(getPosAndAdvanceWrite(8), value)
  }
  def getLong(index: Int): Long = loadLong(validateIndex(index, 8))
  def putLong(index: Int, value: Long): ByteBuffer = {
    ensureNotReadOnly()
    storeLong(validateIndex(index, 8), value)
  }
  @alwaysinline private def loadLong(index: Int): Long = {
    val value = Intrinsics.loadLong(Intrinsics.elemRawPtr(rawAddress, index))
    val maybeReversed = if (isBigEndian) java.lang.Long.reverseBytes(value) else value
    maybeReversed
  }
  @alwaysinline private def storeLong(index: Int, value: Long): ByteBuffer = {
    val maybeReversed = if (isBigEndian) java.lang.Long.reverseBytes(value) else value
    Intrinsics.storeLong(Intrinsics.elemRawPtr(rawAddress, index), maybeReversed)
    this
  }
  def asFloatBuffer(): FloatBuffer
  def getFloat(): Float = loadFloat(getPosAndAdvanceRead(4))
  def putFloat(value: Float): ByteBuffer = {
    ensureNotReadOnly()
    storeFloat(getPosAndAdvanceWrite(4), value)
  }
  def getFloat(index: Int): Float = loadFloat(validateIndex(index, 4))
  def putFloat(index: Int, value: Float): ByteBuffer = {
    ensureNotReadOnly()
    storeFloat(validateIndex(index, 4), value)
  }
  @alwaysinline private def loadFloat(index: Int): Float = {
    val value = Intrinsics.loadInt(Intrinsics.elemRawPtr(rawAddress, index))
    val maybeReversed = if (isBigEndian) java.lang.Integer.reverseBytes(value) else value
    java.lang.Float.intBitsToFloat(maybeReversed)
  }
  @alwaysinline private def storeFloat(index: Int, value: Float): ByteBuffer = {
    val integerValue = java.lang.Float.floatToIntBits(value)
    val maybeReversed = if (isBigEndian) java.lang.Integer.reverseBytes(integerValue) else integerValue
    Intrinsics.storeInt(Intrinsics.elemRawPtr(rawAddress, index), maybeReversed)
    this
  }
  def asDoubleBuffer(): DoubleBuffer
  def getDouble(): Double = loadDouble(getPosAndAdvanceRead(8))
  def putDouble(value: Double): ByteBuffer = {
    ensureNotReadOnly()
    storeDouble(getPosAndAdvanceWrite(8), value)
  }
  def getDouble(index: Int): Double = loadDouble(validateIndex(index, 8))
  def putDouble(index: Int, value: Double): ByteBuffer = {
    ensureNotReadOnly()
    storeDouble(validateIndex(index, 8), value)
  }
  @alwaysinline private def loadDouble(index: Int): Double = {
    val value = Intrinsics.loadLong(Intrinsics.elemRawPtr(rawAddress, index))
    val maybeReversed = if (isBigEndian) java.lang.Long.reverseBytes(value) else value
    java.lang.Double.longBitsToDouble(maybeReversed)
  }
  @alwaysinline private def storeDouble(index: Int, value: Double): ByteBuffer = {
    val integerValue = java.lang.Double.doubleToLongBits(value)
    val maybeReversed = if (isBigEndian) java.lang.Long.reverseBytes(integerValue) else integerValue
    Intrinsics.storeLong(Intrinsics.elemRawPtr(rawAddress, index), maybeReversed)
    this
  }


  // Internal API
  override private[nio] def isBigEndian: Boolean = _isBigEndian

  @inline
  private[nio] def load(index: Int): Byte = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Byte): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Byte],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Byte],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

object CharBuffer {
  private final val HashSeed = -182887236 // "java.nio.CharBuffer".##

  def allocate(capacity: Int): CharBuffer = wrap(new Array[Char](capacity))

  @inline private def compareElems(x: Char, y: Char): Int =
    java.lang.Character.compare(x, y)


  def wrap(array: Array[Char], offset: Int, length: Int): CharBuffer =
    HeapCharBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Char]): CharBuffer =  wrap(array, 0, array.length)

  def wrap(csq: CharSequence, start: Int, end: Int): CharBuffer =
    StringCharBuffer.wrap(csq, 0, csq.length(), start, end - start)

  def wrap(csq: CharSequence): CharBuffer = wrap(csq, 0, csq.length())

    // Extended API
}

abstract class CharBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Char],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[CharBuffer]
    with CharSequence
    with Appendable
    with Readable
  {
  private[nio] type ElementType = Char
  private[nio] type BufferType = CharBuffer


  /** @since JDK 11 */
  @noinline
  def mismatch(that: CharBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: CharBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 2 &&
          CharBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          1
        )
      while (i < len &&
          CharBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          CharBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[CharBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Char], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Char], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.CharArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): CharBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): CharBuffer

  def duplicate(): CharBuffer

  def asReadOnlyBuffer(): CharBuffer

  def get(): Char = load(getPosAndAdvanceRead())

  def put(elem: Char): CharBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Char = load(validateIndex(index))

  def put(index: Int, elem: Char): CharBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Char], offset: Int, length: Int): CharBuffer = GenBuffer[CharBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Char]): CharBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Char], offset: Int, length: Int): CharBuffer = GenBuffer[CharBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Char]): CharBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Char], offset: Int, length: Int): CharBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Char]): CharBuffer =
    get(dst, 0, dst.length)

  // Since: JDK25
  override def getChars(
      srcBegin: Int,
      srcEnd: Int,
      dst: Array[Char],
      dstBegin: Int
  ): Unit = {
    ju.Objects.checkFromToIndex(
      srcBegin,
      srcEnd,
      this.limit() - this.position()
    )

    get(position() + srcBegin, dst, dstBegin, srcEnd - srcBegin)
  }

  @noinline
  def put(src: CharBuffer): CharBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: CharBuffer, offset: Int, length: Int): CharBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: CharBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 2
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 2
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Char], offset: Int, length: Int): CharBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Char]): CharBuffer =
    put(src, 0, src.length)

  def put(src: String, start: Int, end: Int): CharBuffer =
    put(CharBuffer.wrap(src, start, end))

  final def put(src: String): CharBuffer =
    put(src, 0, src.length)

  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Char] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): CharBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): CharBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): CharBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): CharBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): CharBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): CharBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): CharBuffer = {
    super.rewind()
    this
  }

  def compact(): CharBuffer

  def isDirect(): Boolean

  // Since JDK 15
  override final def isEmpty(): Boolean = remaining() == 0

  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = CharBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: CharBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: CharBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        CharBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  def order(): ByteOrder

  override def toString(): String = {
    if (_array != null) {
      // even if read-only
      new String(_array, position() + _offset, remaining())
    } else {
      val chars = new Array[Char](remaining())
      val savedPos = position()
      get(chars)
      position(savedPos)
      new String(chars)
    }
  }

  final def length(): Int = remaining()

  final def charAt(index: Int): Char = get(position() + index)

  def subSequence(start: Int, end: Int): CharBuffer

  def append(csq: CharSequence): CharBuffer =
    put(csq.toString())

  def append(csq: CharSequence, start: Int, end: Int): CharBuffer =
    put(csq.subSequence(start, end).toString())

  def append(c: Char): CharBuffer =
    put(c)

  def read(target: CharBuffer): Int = {
    // Attention: this method must not change this buffer's position
    val n = remaining()
    if (n == 0) -1
    else if (_array != null) {
      // even if read-only
      genBuffer.generic_put(_array, _offset, n)
      n
    } else {
      val savedPos = position()
      target.put(this)
      position(savedPos)
      n
    }
  }

  // Internal API

  @inline
  private[nio] def load(index: Int): Char = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Char): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Char],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Char],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

object ShortBuffer {
  private final val HashSeed = 383731478 // "java.nio.ShortBuffer".##

  def allocate(capacity: Int): ShortBuffer = wrap(new Array[Short](capacity))

  @inline private def compareElems(x: Short, y: Short): Int =
    java.lang.Short.compare(x, y)


  def wrap(array: Array[Short], offset: Int, length: Int): ShortBuffer =
    HeapShortBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Short]): ShortBuffer =  wrap(array, 0, array.length)


    // Extended API
}

abstract class ShortBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Short],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[ShortBuffer]
  {
  private[nio] type ElementType = Short
  private[nio] type BufferType = ShortBuffer


  /** @since JDK 11 */
  @noinline
  def mismatch(that: ShortBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: ShortBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 2 &&
          ShortBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          1
        )
      while (i < len &&
          ShortBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          ShortBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[ShortBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Short], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Short], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.ShortArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): ShortBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): ShortBuffer

  def duplicate(): ShortBuffer

  def asReadOnlyBuffer(): ShortBuffer

  def get(): Short = load(getPosAndAdvanceRead())

  def put(elem: Short): ShortBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Short = load(validateIndex(index))

  def put(index: Int, elem: Short): ShortBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Short], offset: Int, length: Int): ShortBuffer = GenBuffer[ShortBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Short]): ShortBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Short], offset: Int, length: Int): ShortBuffer = GenBuffer[ShortBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Short]): ShortBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Short], offset: Int, length: Int): ShortBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Short]): ShortBuffer =
    get(dst, 0, dst.length)


  @noinline
  def put(src: ShortBuffer): ShortBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: ShortBuffer, offset: Int, length: Int): ShortBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: ShortBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 2
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 2
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Short], offset: Int, length: Int): ShortBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Short]): ShortBuffer =
    put(src, 0, src.length)


  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Short] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): ShortBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): ShortBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): ShortBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): ShortBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): ShortBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): ShortBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): ShortBuffer = {
    super.rewind()
    this
  }

  def compact(): ShortBuffer

  def isDirect(): Boolean


  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = ShortBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: ShortBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: ShortBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        ShortBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  def order(): ByteOrder


  // Internal API

  @inline
  private[nio] def load(index: Int): Short = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Short): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Short],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Short],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

object IntBuffer {
  private final val HashSeed = 39599817 // "java.nio.IntBuffer".##

  def allocate(capacity: Int): IntBuffer = wrap(new Array[Int](capacity))

  @inline private def compareElems(x: Int, y: Int): Int =
    java.lang.Integer.compare(x, y)


  def wrap(array: Array[Int], offset: Int, length: Int): IntBuffer =
    HeapIntBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Int]): IntBuffer =  wrap(array, 0, array.length)


    // Extended API
}

abstract class IntBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Int],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[IntBuffer]
  {
  private[nio] type ElementType = Int
  private[nio] type BufferType = IntBuffer


  /** @since JDK 11 */
  @noinline
  def mismatch(that: IntBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: IntBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 4 &&
          IntBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          2
        )
      while (i < len &&
          IntBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          IntBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[IntBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Int], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Int], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.IntArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): IntBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): IntBuffer

  def duplicate(): IntBuffer

  def asReadOnlyBuffer(): IntBuffer

  def get(): Int = load(getPosAndAdvanceRead())

  def put(elem: Int): IntBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Int = load(validateIndex(index))

  def put(index: Int, elem: Int): IntBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Int], offset: Int, length: Int): IntBuffer = GenBuffer[IntBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Int]): IntBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Int], offset: Int, length: Int): IntBuffer = GenBuffer[IntBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Int]): IntBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Int], offset: Int, length: Int): IntBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Int]): IntBuffer =
    get(dst, 0, dst.length)


  @noinline
  def put(src: IntBuffer): IntBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: IntBuffer, offset: Int, length: Int): IntBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: IntBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 4
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 4
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Int], offset: Int, length: Int): IntBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Int]): IntBuffer =
    put(src, 0, src.length)


  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Int] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): IntBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): IntBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): IntBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): IntBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): IntBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): IntBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): IntBuffer = {
    super.rewind()
    this
  }

  def compact(): IntBuffer

  def isDirect(): Boolean


  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = IntBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: IntBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: IntBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        IntBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  def order(): ByteOrder


  // Internal API

  @inline
  private[nio] def load(index: Int): Int = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Int): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Int],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Int],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

object LongBuffer {
  private final val HashSeed = -1709696158 // "java.nio.LongBuffer".##

  def allocate(capacity: Int): LongBuffer = wrap(new Array[Long](capacity))

  @inline private def compareElems(x: Long, y: Long): Int =
    java.lang.Long.compare(x, y)


  def wrap(array: Array[Long], offset: Int, length: Int): LongBuffer =
    HeapLongBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Long]): LongBuffer =  wrap(array, 0, array.length)


    // Extended API
}

abstract class LongBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Long],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[LongBuffer]
  {
  private[nio] type ElementType = Long
  private[nio] type BufferType = LongBuffer


  /** @since JDK 11 */
  @noinline
  def mismatch(that: LongBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: LongBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 8 &&
          LongBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          3
        )
      while (i < len &&
          LongBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          LongBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[LongBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Long], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Long], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.LongArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): LongBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): LongBuffer

  def duplicate(): LongBuffer

  def asReadOnlyBuffer(): LongBuffer

  def get(): Long = load(getPosAndAdvanceRead())

  def put(elem: Long): LongBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Long = load(validateIndex(index))

  def put(index: Int, elem: Long): LongBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Long], offset: Int, length: Int): LongBuffer = GenBuffer[LongBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Long]): LongBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Long], offset: Int, length: Int): LongBuffer = GenBuffer[LongBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Long]): LongBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Long], offset: Int, length: Int): LongBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Long]): LongBuffer =
    get(dst, 0, dst.length)


  @noinline
  def put(src: LongBuffer): LongBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: LongBuffer, offset: Int, length: Int): LongBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: LongBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 8
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 8
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Long], offset: Int, length: Int): LongBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Long]): LongBuffer =
    put(src, 0, src.length)


  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Long] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): LongBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): LongBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): LongBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): LongBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): LongBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): LongBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): LongBuffer = {
    super.rewind()
    this
  }

  def compact(): LongBuffer

  def isDirect(): Boolean


  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = LongBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: LongBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: LongBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        LongBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  def order(): ByteOrder


  // Internal API

  @inline
  private[nio] def load(index: Int): Long = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Long): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Long],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Long],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

object FloatBuffer {
  private final val HashSeed = 1920204022 // "java.nio.FloatBuffer".##

  def allocate(capacity: Int): FloatBuffer = wrap(new Array[Float](capacity))

  /* As specified by `compareTo`: like `java.lang.Float.compare`, except that
   * -0.0 and 0.0 are equal.
   */
  @inline private def compareElems(x: Float, y: Float): Int =
    if (x < y) -1
    else if (x > y) 1
    else if (x == y) 0
    else if (java.lang.Float.isNaN(x)) { if (java.lang.Float.isNaN(y)) 0 else 1 }
    else -1


  def wrap(array: Array[Float], offset: Int, length: Int): FloatBuffer =
    HeapFloatBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Float]): FloatBuffer =  wrap(array, 0, array.length)


    // Extended API
}

abstract class FloatBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Float],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[FloatBuffer]
  {
  private[nio] type ElementType = Float
  private[nio] type BufferType = FloatBuffer


  /** @since JDK 11 */
  @noinline
  def mismatch(that: FloatBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: FloatBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 4 &&
          FloatBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          2
        )
      // Elements with different bits can be equal
      while (i < len &&
          FloatBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          FloatBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[FloatBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Float], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Float], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.FloatArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): FloatBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): FloatBuffer

  def duplicate(): FloatBuffer

  def asReadOnlyBuffer(): FloatBuffer

  def get(): Float = load(getPosAndAdvanceRead())

  def put(elem: Float): FloatBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Float = load(validateIndex(index))

  def put(index: Int, elem: Float): FloatBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Float], offset: Int, length: Int): FloatBuffer = GenBuffer[FloatBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Float]): FloatBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Float], offset: Int, length: Int): FloatBuffer = GenBuffer[FloatBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Float]): FloatBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Float], offset: Int, length: Int): FloatBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Float]): FloatBuffer =
    get(dst, 0, dst.length)


  @noinline
  def put(src: FloatBuffer): FloatBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: FloatBuffer, offset: Int, length: Int): FloatBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: FloatBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 4
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 4
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Float], offset: Int, length: Int): FloatBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Float]): FloatBuffer =
    put(src, 0, src.length)


  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Float] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): FloatBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): FloatBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): FloatBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): FloatBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): FloatBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): FloatBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): FloatBuffer = {
    super.rewind()
    this
  }

  def compact(): FloatBuffer

  def isDirect(): Boolean


  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = FloatBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: FloatBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: FloatBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        FloatBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  def order(): ByteOrder


  // Internal API

  @inline
  private[nio] def load(index: Int): Float = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Float): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Float],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Float],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

object DoubleBuffer {
  private final val HashSeed = 2140173175 // "java.nio.DoubleBuffer".##

  def allocate(capacity: Int): DoubleBuffer = wrap(new Array[Double](capacity))

  /* As specified by `compareTo`: like `java.lang.Double.compare`, except that
   * -0.0 and 0.0 are equal.
   */
  @inline private def compareElems(x: Double, y: Double): Int =
    if (x < y) -1
    else if (x > y) 1
    else if (x == y) 0
    else if (java.lang.Double.isNaN(x)) { if (java.lang.Double.isNaN(y)) 0 else 1 }
    else -1


  def wrap(array: Array[Double], offset: Int, length: Int): DoubleBuffer =
    HeapDoubleBuffer.wrap(array, 0, array.length, offset, length, false)

  def wrap(array: Array[Double]): DoubleBuffer =  wrap(array, 0, array.length)


    // Extended API
}

abstract class DoubleBuffer private[nio] (
    _capacity: Int,
    override private[nio] val _array: Array[Double],
    private[nio] val _offset: Int,
    _address: unsafe.CVoidPtr,
) extends Buffer(_capacity, _address)
    with Comparable[DoubleBuffer]
  {
  private[nio] type ElementType = Double
  private[nio] type BufferType = DoubleBuffer


  /** @since JDK 11 */
  @noinline
  def mismatch(that: DoubleBuffer): Int = {
    val thisStart = this.position()
    val thisRemaining = this.limit() - thisStart
    val thatStart = that.position()
    val thatRemaining = that.limit() - thatStart
    val shortestLength = Math.min(thisRemaining, thatRemaining)
    val i = firstDifference(thisStart, that, thatStart, shortestLength)
    if (i < shortestLength) i
    else if (thisRemaining == thatRemaining) -1
    else shortestLength
  }

  /** Index, from the starts, of the first of `len` elements of the buffers that
   *  differs as by `compareTo`, or `len`. The caller reads each position once,
   *  so that the ranges are inside the buffers whatever other threads do.
   */
  @inline private def firstDifference(
      thisStart: Int,
      that: DoubleBuffer,
      thatStart: Int,
      len: Int
  ): Int = {
    val thisArray = this._array // even if read-only
    val thatArray = that._array
    var i = 0
    if (thisArray != null && thatArray != null) {
      val thisOffset = this._offset + thisStart
      val thatOffset = that._offset + thatStart
      if (len >= java.lang.BulkOps.MinBytes / 8 &&
          DoubleBuffer.compareElems(thisArray(thisOffset), thatArray(thatOffset)) == 0)
        i = java.lang.BulkOps.mismatch(
          thisArray,
          thisOffset,
          thatArray,
          thatOffset,
          len,
          3
        )
      // Elements with different bits can be equal
      while (i < len &&
          DoubleBuffer.compareElems(thisArray(thisOffset + i), thatArray(thatOffset + i)) == 0)
        i += 1
    } else {
      while (i < len &&
          DoubleBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i)) == 0)
        i += 1
    }
    i
  }

  private def genBuffer = GenBuffer[DoubleBuffer](this)

  private[nio] def this(_capacity: Int, _array: Array[Double], _offset: Int) = this(_capacity, _array, _offset, null: unsafe.CVoidPtr)
  private[nio] def this(_capacity: Int, address: unsafe.CVoidPtr) = this(_capacity, null: Array[Double], -1, address)

  @alwaysinline override private[nio] def rawAddress: RawPtr =
    if (_array != null) _array.asInstanceOf[scala.scalanative.runtime.DoubleArray].atRawUnsafe(_offset)
    else _rawAddress

  def slice(): DoubleBuffer

  /** @since JDK 13 */

  def slice(index: Int, length: Int): DoubleBuffer

  def duplicate(): DoubleBuffer

  def asReadOnlyBuffer(): DoubleBuffer

  def get(): Double = load(getPosAndAdvanceRead())

  def put(elem: Double): DoubleBuffer ={
    ensureNotReadOnly()
    store(getPosAndAdvanceWrite(), elem)
    this
  }

  def get(index: Int): Double = load(validateIndex(index))

  def put(index: Int, elem: Double): DoubleBuffer = {
    ensureNotReadOnly()
    store(validateIndex(index), elem)
    this
  }

  // Since: JDK 13
  def get(index: Int, dst: Array[Double], offset: Int, length: Int): DoubleBuffer = GenBuffer[DoubleBuffer](this).generic_get(index, dst, offset, length)
  def get(index: Int, dst: Array[Double]): DoubleBuffer = get(index, dst, 0, dst.length)

  // Since: JDK13
  def put(index: Int, src: Array[Double], offset: Int, length: Int): DoubleBuffer = GenBuffer[DoubleBuffer](this).generic_put(index, src, offset, length)
  def put(index: Int, src: Array[Double]): DoubleBuffer = put(index, src, 0, src.length)

  @noinline
  def get(dst: Array[Double], offset: Int, length: Int): DoubleBuffer =
    genBuffer.generic_get(dst, offset, length)

  def get(dst: Array[Double]): DoubleBuffer =
    get(dst, 0, dst.length)


  @noinline
  def put(src: DoubleBuffer): DoubleBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    val srcLimit = src.limit()
    val srcPos = src.position()
    val length = srcLimit - srcPos
    val selfPos = getPosAndAdvanceWrite(length)
    src.position(srcLimit)
    copyFrom(src, srcPos, selfPos, length)
    this
  }

  // Since: JDK16
  def put(index: Int, src: DoubleBuffer, offset: Int, length: Int): DoubleBuffer = {
    if (src eq this)
      throw new IllegalArgumentException
    ensureNotReadOnly()
    ju.Objects.checkFromIndexSize(index, length, limit())
    ju.Objects.checkFromIndexSize(offset, length, src.limit())
    copyFrom(src, offset, index, length)
    this
  }

  /** Copies `length` elements of `src` starting at absolute index `srcIndex`
   *  to this buffer at absolute index `selfIndex`; indices are unchecked.
   *
   *  Buffers may share storage (e.g. two views of one ByteBuffer, or a pointer
   *  buffer over a heap array), so the copy behaves as if it went through an
   *  intermediate buffer: `System.arraycopy` and `memmove` handle overlap, and
   *  the element loop runs backwards when the destination is above the source.
   */
  private def copyFrom(
      src: DoubleBuffer,
      srcIndex: Int,
      selfIndex: Int,
      length: Int
  ): Unit = {
    val srcArray = src._array // even if read-only
    if (srcArray != null) {
      store(selfIndex, srcArray, src._offset + srcIndex, length)
    } else if (_array != null) {
      src.load(srcIndex, _array, _offset + selfIndex, length)
    } else {
      val selfAddr = Intrinsics.castRawPtrToLong(rawAddress) + selfIndex.toLong * 8
      val srcAddr = Intrinsics.castRawPtrToLong(src.rawAddress) + srcIndex.toLong * 8
      if (selfAddr > srcAddr) {
        var i = length - 1
        while (i >= 0) {
          store(selfIndex + i, src.load(srcIndex + i))
          i -= 1
        }
      } else {
        var i = 0
        while (i < length) {
          store(selfIndex + i, src.load(srcIndex + i))
          i += 1
        }
      }
    }
  }

  @noinline
  def put(src: Array[Double], offset: Int, length: Int): DoubleBuffer =
    genBuffer.generic_put(src, offset, length)

  final def put(src: Array[Double]): DoubleBuffer =
    put(src, 0, src.length)


  @inline final def hasArray(): Boolean =
    genBuffer.generic_hasArray()

  @inline final def array(): Array[Double] =
    genBuffer.generic_array()

  @inline final def arrayOffset(): Int =
    genBuffer.generic_offset()

  @inline override def position(newPosition: Int): DoubleBuffer = {
    super.position(newPosition)
    this
  }

  @inline override def limit(newLimit: Int): DoubleBuffer = {
    super.limit(newLimit)
    this
  }

  @inline override def mark(): DoubleBuffer = {
    super.mark()
    this
  }

  @inline override def reset(): DoubleBuffer = {
    super.reset()
    this
  }

  @inline override def clear(): DoubleBuffer = {
    super.clear()
    this
  }

  @inline override def flip(): DoubleBuffer = {
    super.flip()
    this
  }

  @inline override def rewind(): DoubleBuffer = {
    super.rewind()
    this
  }

  def compact(): DoubleBuffer

  def isDirect(): Boolean


  // toString(): String inherited from Buffer

  @noinline
  override def hashCode(): Int = {
    import scala.util.hashing.MurmurHash3.{mix, finalizeHash}
    val start = position()
    val end = limit()
    var h = DoubleBuffer.HashSeed
    val array = _array // even if read-only
    if (array != null) {
      val offset = _offset
      var i = start
      while (i != end) {
        h = mix(h, array(offset + i).##)
        i += 1
      }
    } else {
      var i = start
      while (i != end) {
        h = mix(h, load(i).##)
        i += 1
      }
    }
    finalizeHash(h, end - start)
  }

  override def equals(that: Any): Boolean = that match {
    case that: DoubleBuffer =>
      remaining() == that.remaining() && compareTo(that) == 0
    case _                => false
  }

  @noinline
  def compareTo(that: DoubleBuffer): Int = {
    if (this eq that) 0
    else {
      val thisStart = this.position()
      val thisRemaining = this.limit() - thisStart
      val thatStart = that.position()
      val thatRemaining = that.limit() - thatStart
      val shortestLength = Math.min(thisRemaining, thatRemaining)
      val i = firstDifference(thisStart, that, thatStart, shortestLength)
      if (i < shortestLength)
        DoubleBuffer.compareElems(this.load(thisStart + i), that.load(thatStart + i))
      else Integer.compare(thisRemaining, thatRemaining)
    }
  }

  def order(): ByteOrder


  // Internal API

  @inline
  private[nio] def load(index: Int): Double = this.data(index)

  @inline
  private[nio] def store(index: Int, elem: Double): Unit = this.data(index) = elem

  private[nio] def load(
      startIndex: Int,
      dst: Array[Double],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      dst(offset + i) = load(startIndex + i)
      i += 1
    }
  }

  private[nio] def store(
      startIndex: Int,
      src: Array[Double],
      offset: Int,
      length: Int
  ): Unit = {
    var i = 0
    while (i < length) {
      store(startIndex + i, src(offset + i))
      i += 1
    }
  }
}

