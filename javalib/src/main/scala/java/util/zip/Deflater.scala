package java.util.zip

import java.lang.ref.Reference

import scala.scalanative.ffi.zlib
import scala.scalanative.ffi.zlibOps._
import scala.scalanative.libc._
import scala.scalanative.runtime.{GC, Intrinsics, RawPtr}
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

// Ported from Apache Harmony
class Deflater(private var compressLevel: Int, noHeader: Boolean)
    extends AutoCloseable {

  def this(compressLevel: Int) = this(compressLevel, noHeader = false)
  def this() = this(Deflater.DEFAULT_COMPRESSION)

  if (compressLevel < Deflater.DEFAULT_COMPRESSION || compressLevel > Deflater.BEST_COMPRESSION) {
    throw new IllegalArgumentException()
  }

  private var flushParm = Deflater.NO_FLUSH
  private var isFinished = false
  private var strategy = Deflater.DEFAULT_STRATEGY
  // Keep inputBuffer reachable as a normal GC-traced reference across deflate
  // calls (zero permanent pin); transient pinning is scoped strictly around
  // each synchronous zlib call.
  private var inputBuffer: Array[Byte] = null
  private var stream: zlib#z_streamp =
    Deflater.createStream(compressLevel, strategy, noHeader)
  private var inRead: Int = 0
  private var inLength: Int = 0
  private var inOffset: Int = 0

  def deflate(buf: Array[Byte]): Int =
    deflate(buf, 0, buf.length)

  def deflate(buf: Array[Byte], off: Int, nbytes: Int): Int =
    deflate(buf, off, nbytes, flushParm)

  def deflate(buf: Array[Byte], off: Int, nbytes: Int, flushParam: Int): Int = {
    if (stream == null) {
      throw new IllegalStateException()
    }
    // avoid int overflow, check null buf
    if (off > buf.length || nbytes < 0 || off < 0 || buf.length - off < nbytes) {
      throw new ArrayIndexOutOfBoundsException()
    }
    // put a stub buffer, no effect
    if (inputBuffer == null) {
      setInput(Deflater.STUB_INPUT_BUFFER)
    }
    val flush = if (flushParm == zlib.Z_FINISH) flushParm else flushParam
    deflateImpl(buf, off, nbytes, flush)
  }

  private def deflateImpl(
      buf: Array[Byte],
      off: Int,
      len: Int,
      flushParam: Int
  ): Int = {
    val inBytes = inRead
    val sin = stream.totalIn.toInt
    val sout = stream.totalOut.toInt
    val inBuf = inputBuffer
    // PITFALL: Compute the unread input position from `stream.availableIn`
    // (`inOffset + (inLength - availIn)`), NOT `inRead`, because `Z_FINISH`
    // leaves `inRead` unchanged across partial output calls while zlib still
    // advances `avail_in`.
    val availIn = stream.availableIn.toInt
    val needPinIn = inBuf != null && availIn > 0
    val needPinOut = len > 0
    // PITFALL: Never hold `GC.pinScoped` across `setInput` -> `end()`, because
    // Scala Native does not run `finalize()` and any caller that omits `end()`
    // would permanently leak `r->transientPinCount > 0`. Pinning strictly around
    // the synchronous `ZlibScoped.deflateScoped` call is zero-leak and allows
    // moving GCs to relocate `inputBuffer` freely between calls.
    val pinnedIn: RawPtr =
      if (needPinIn) GC.pinScoped(Intrinsics.castObjectToRawPtr(inBuf))
      else Intrinsics.castObjectToRawPtr(null)
    val err =
      try {
        val pinnedInArr: Array[Byte] =
          if (needPinIn)
            Intrinsics.castRawPtrToObject(pinnedIn).asInstanceOf[Array[Byte]]
          else null
        val pinnedOut: RawPtr =
          if (needPinOut) GC.pinScoped(Intrinsics.castObjectToRawPtr(buf))
          else Intrinsics.castObjectToRawPtr(null)
        try {
          val pinnedOutArr: Array[Byte] =
            if (needPinOut)
              Intrinsics.castRawPtrToObject(pinnedOut).asInstanceOf[Array[Byte]]
            else null
          val nextInPtr =
            if (needPinIn) pinnedInArr.at(inOffset + (inLength - availIn))
            else Deflater.emptyPtr
          val nextOutPtr =
            if (needPinOut) pinnedOutArr.at(off)
            else Deflater.emptyPtr
          ZlibScoped.deflateScoped(
            stream,
            nextInPtr,
            availIn.toUInt,
            nextOutPtr,
            len.toUInt,
            flushParam
          )
        } finally {
          if (needPinOut) {
            Reference.reachabilityFence(
              Intrinsics.castRawPtrToObject(pinnedOut)
            )
            GC.unpinScoped(pinnedOut)
          }
        }
      } finally {
        if (needPinIn) {
          Reference.reachabilityFence(Intrinsics.castRawPtrToObject(pinnedIn))
          GC.unpinScoped(pinnedIn)
        }
      }

    if (err == zlib.Z_MEM_ERROR) {
      throw new OutOfMemoryError()
    } else if (err == zlib.Z_STREAM_END) {
      isFinished = true
      val totalOut = stream.totalOut.toInt
      totalOut - sout
    } else {
      if (flushParam != zlib.Z_FINISH) {
        val totalIn = stream.totalIn.toInt
        inRead = totalIn - sin + inBytes
      }
      val totalOut = stream.totalOut.toInt
      totalOut - sout
    }
  }

  def end(): Unit = {
    if (stream != null) {
      zlib.deflateEnd(stream)
      inRead = 0
      inLength = 0
      inOffset = 0
      inputBuffer = null
      stdlib.free(stream.asInstanceOf[Ptr[Byte]])
      stream = null
    }
  }

  override def finalize(): Unit =
    end()

  def finish(): Unit =
    flushParm = zlib.Z_FINISH

  def finished(): Boolean =
    isFinished

  def getAdler(): Int =
    if (stream == null) {
      throw new IllegalStateException()
    } else {
      stream.adler.toInt
    }

  def getTotalIn(): Int =
    if (stream == null) {
      throw new IllegalStateException()
    } else {
      stream.totalIn.toInt
    }

  def getTotalOut(): Int =
    if (stream == null) {
      throw new IllegalStateException()
    } else {
      stream.totalOut.toInt
    }

  def needsInput(): Boolean =
    inputBuffer == null || inRead == inLength

  def reset(): Unit =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      flushParm = zlib.Z_NO_FLUSH
      isFinished = false
      inOffset = 0
      inLength = 0
      inRead = 0
      inputBuffer = null
      stream.nextIn = null
      stream.availableIn = 0.toUInt
      stream.nextOut = null
      stream.availableOut = 0.toUInt
      zlib.deflateReset(stream)
    }

  def setDictionary(buf: Array[Byte]): Unit =
    setDictionary(buf, 0, buf.length)

  def setDictionary(buf: Array[Byte], off: Int, nbytes: Int): Unit =
    if (stream == null) {
      throw new IllegalStateException()
    } else if (off <= buf.length && nbytes >= 0 && off >= 0 && buf.length - off >= nbytes) {
      val err =
        if (nbytes == 0) {
          zlib.deflateSetDictionary(stream, Deflater.emptyPtr, 0.toUInt)
        } else {
          val pinned = GC.pinScoped(Intrinsics.castObjectToRawPtr(buf))
          try {
            val pinnedArr =
              Intrinsics.castRawPtrToObject(pinned).asInstanceOf[Array[Byte]]
            zlib.deflateSetDictionary(stream, pinnedArr.at(off), nbytes.toUInt)
          } finally {
            Reference.reachabilityFence(Intrinsics.castRawPtrToObject(pinned))
            GC.unpinScoped(pinned)
          }
        }
      if (err != zlib.Z_OK) {
        throw new IllegalArgumentException(err.toString)
      }
    } else {
      throw new ArrayIndexOutOfBoundsException()
    }

  def setInput(buf: Array[Byte]): Unit =
    setInput(buf, 0, buf.length)

  def setInput(buf: Array[Byte], off: Int, nbytes: Int): Unit =
    if (stream == null) {
      throw new IllegalStateException()
    } else if (off <= buf.length && nbytes >= 0 && off >= 0 && buf.length - off >= nbytes) {
      inOffset = off
      inLength = nbytes
      inRead = 0
      if (inputBuffer == null) {
        stream.nextIn = null
        stream.availableIn = 0.toUInt
        stream.nextOut = null
        stream.availableOut = 0.toUInt
        val err = zlib.deflateParams(stream, compressLevel, strategy)
        if (err != zlib.Z_OK) {
          throw new IllegalStateException(err.toString)
        }
      }
      inputBuffer = buf
      stream.nextIn = null
      stream.availableIn = nbytes.toUInt
    } else {
      throw new ArrayIndexOutOfBoundsException()
    }

  def setLevel(level: Int): Unit =
    if (level < Deflater.DEFAULT_COMPRESSION || level > Deflater.BEST_COMPRESSION) {
      throw new IllegalArgumentException()
    } else {
      compressLevel = level
    }

  def setStrategy(strategy: Int): Unit =
    if (strategy < Deflater.DEFAULT_STRATEGY || strategy > Deflater.HUFFMAN_ONLY) {
      throw new IllegalArgumentException()
    } else {
      this.strategy = strategy
    }

  def getBytesRead(): Long =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      stream.totalIn.toLong
    }

  def getBytesWritten(): Long =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      stream.totalOut.toLong
    }

  /** @since JDK 25 */
  override def close(): Unit = end()
}

object Deflater {
  final val BEST_COMPRESSION: Int = zlib.Z_BEST_COMPRESSION
  final val BEST_SPEED: Int = zlib.Z_BEST_SPEED
  final val DEFAULT_COMPRESSION: Int = zlib.Z_DEFAULT_COMPRESSION
  final val DEFAULT_STRATEGY: Int = zlib.Z_DEFAULT_STRATEGY
  final val DEFLATED: Int = zlib.Z_DEFLATED
  final val FILTERED: Int = zlib.Z_FILTERED
  final val FULL_FLUSH: Int = zlib.Z_FULL_FLUSH
  final val HUFFMAN_ONLY: Int = zlib.Z_HUFFMAN_ONLY
  final val NO_COMPRESSION: Int = zlib.Z_NO_COMPRESSION
  final val NO_FLUSH: Int = zlib.Z_NO_FLUSH
  final val SYNC_FLUSH: Int = zlib.Z_SYNC_FLUSH

  // Off-heap 1-byte dummy pointer for zero-length slices so zlib sees a
  // non-null buffer without permanently pinning a GC heap region.
  private final val emptyPtr: Ptr[Byte] = stdlib.calloc(1.toUSize, 1.toUSize)

  private final val STUB_INPUT_BUFFER: Array[Byte] = new Array[Byte](0)

  private def createStream(
      level: Int,
      strategy: Int,
      noHeader: Boolean
  ): zlib#z_streamp = {
    val stream = stdlib
      .calloc(1.toUSize, z_stream.size)
      .asInstanceOf[zlib#z_streamp]
    val wbits =
      if (noHeader) 15 / -1
      else 15
    val err = zlib.deflateInit2(
      stream,
      level,
      zlib.Z_DEFLATED, // Only supported ZLIB method
      wbits, // Window bits to use. 15 is fastest but consumes most memory
      9, // Memory allocation for internal compression state. 9 uses the most.
      strategy
    )
    if (err != zlib.Z_OK) {
      stdlib.free(stream.asInstanceOf[Ptr[Byte]])
      throw new ZipException(err.toString)
    }
    stream
  }
}

@extern
@define("__SCALANATIVE_JAVALIB_Z")
private[zip] object ZlibScoped {
  @name("scalanative_deflate_scoped")
  def deflateScoped(
      strm: zlib#z_streamp,
      nextIn: Ptr[Byte],
      availIn: CUnsignedInt,
      nextOut: Ptr[Byte],
      availOut: CUnsignedInt,
      flush: CInt
  ): CInt = extern

  @name("scalanative_inflate_scoped")
  def inflateScoped(
      strm: zlib#z_streamp,
      nextIn: Ptr[Byte],
      availIn: CUnsignedInt,
      nextOut: Ptr[Byte],
      availOut: CUnsignedInt,
      flush: CInt
  ): CInt = extern
}
