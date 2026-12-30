package java.util.zip

import java.lang.ref.Reference
import java.nio.charset.StandardCharsets

import scala.scalanative.ffi.zlib
import scala.scalanative.ffi.zlibOps._
import scala.scalanative.libc._
import scala.scalanative.runtime.{GC, Intrinsics, RawPtr}
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

// Ported from Apache Harmony

class Inflater(noHeader: Boolean) extends AutoCloseable {

  private var isFinished: Boolean = false

  private[zip] var inLength: Int = 0
  private[zip] var inRead: Int = 0
  private var inOffset: Int = 0
  private var doesNeedDictionary: Boolean = false
  // Keep inputBuffer reachable as a normal GC-traced reference across inflate
  // calls (preserving reachability without permanently pinning); transient
  // pinning is scoped strictly around each synchronous zlib call.
  private var inputBuffer: Array[Byte] = null
  private var stream: zlib#z_streamp = Inflater.createStream(noHeader)

  def this() = this(noHeader = false)

  def end(): Unit = {
    if (stream != null) {
      zlib.inflateEnd(stream)
      inRead = 0
      inLength = 0
      inOffset = 0
      inputBuffer = null
      stdlib.free(stream.asInstanceOf[Ptr[Byte]])
      stream = null
    }
  }

  override protected def finalize(): Unit =
    end()

  def finished(): Boolean =
    isFinished

  def getAdler(): Int =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      stream.adler.toInt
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

  def getRemaining(): Int =
    inLength - inRead

  def getTotalIn(): Int =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      val totalIn = getBytesRead()
      if (totalIn <= Int.MaxValue) totalIn.toInt
      else Int.MaxValue
    }

  def getTotalOut(): Int =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      val totalOut = getBytesWritten()
      if (totalOut <= Int.MaxValue) totalOut.toInt
      else Int.MaxValue
    }

  def inflate(buf: Array[Byte]): Int =
    inflate(buf, 0, buf.length)

  def inflate(buf: Array[Byte], off: Int, nbytes: Int): Int = {
    // avoid int overflow, check null buf
    if (off > buf.length || nbytes < 0 || off < 0 || buf.length - off < nbytes) {
      throw new ArrayIndexOutOfBoundsException()
    } else if (stream == null) {
      throw new NullPointerException()
    } else {
      val neededDict = doesNeedDictionary
      doesNeedDictionary = false
      val result = inflateImpl(buf, off, nbytes)
      if (doesNeedDictionary && neededDict) {
        throw new DataFormatException("Needs dictionary")
      }
      result
    }
  }

  def needsDictionary(): Boolean =
    doesNeedDictionary

  def needsInput(): Boolean =
    inRead == inLength

  def reset(): Unit =
    if (stream == null) {
      throw new NullPointerException()
    } else {
      isFinished = false
      doesNeedDictionary = false
      inLength = 0
      inRead = 0
      inOffset = 0
      inputBuffer = null
      stream.nextIn = null
      stream.availableIn = 0.toUInt
      stream.nextOut = null
      stream.availableOut = 0.toUInt
      val err = zlib.inflateReset(stream)
      if (err != zlib.Z_OK) {
        throw new ZipException(err.toString)
      }
    }

  def setDictionary(buf: Array[Byte]): Unit =
    setDictionary(buf, 0, buf.length)

  def setDictionary(buf: Array[Byte], off: Int, nbytes: Int): Unit = {
    if (stream == null) {
      throw new NullPointerException()
    } else if (off > buf.length || nbytes < 0 || off < 0 || buf.length - off < nbytes) {
      throw new ArrayIndexOutOfBoundsException()
    } else {
      val err =
        if (nbytes == 0) {
          zlib.inflateSetDictionary(stream, Inflater.emptyPtr, 0.toUInt)
        } else {
          val pinned = GC.pinScoped(Intrinsics.castObjectToRawPtr(buf))
          try {
            val pinnedArr =
              Intrinsics.castRawPtrToObject(pinned).asInstanceOf[Array[Byte]]
            zlib.inflateSetDictionary(stream, pinnedArr.at(off), nbytes.toUInt)
          } finally {
            Reference.reachabilityFence(Intrinsics.castRawPtrToObject(pinned))
            GC.unpinScoped(pinned)
          }
        }
      if (err != zlib.Z_OK) {
        throw new IllegalArgumentException(err.toString)
      }
    }
  }

  def setInput(buf: Array[Byte]): Unit =
    setInput(buf, 0, buf.length)

  def setInput(buf: Array[Byte], off: Int, nbytes: Int): Unit =
    if (stream == null) {
      throw new NullPointerException()
    } else if (off <= buf.length && nbytes >= 0 && off >= 0 && buf.length - off >= nbytes) {
      inRead = 0
      inLength = nbytes
      inOffset = off
      inputBuffer = buf
      stream.nextIn = null
      stream.availableIn = nbytes.toUInt
    } else {
      throw new ArrayIndexOutOfBoundsException()
    }

  private def inflateImpl(buf: Array[Byte], off: Int, nbytes: Int): Int = {
    val sin = stream.totalIn
    val sout = stream.totalOut
    val inBuf = inputBuffer
    // PITFALL: Derive the unread input cursor from `stream.availableIn`
    // (`inOffset + (inLength - availIn)`), matching zlib's exact consumption
    // state across partial `inflate` calls, `Z_NEED_DICT`, and `Z_BUF_ERROR`.
    val availIn = stream.availableIn.toInt
    val needPinIn = inBuf != null && availIn > 0
    val needPinOut = nbytes > 0
    // PITFALL: Acquire and release `GC.pinScoped` strictly around the
    // synchronous `ZlibScoped.inflateScoped` call (which binds and clears
    // `z_stream.next_in`/`next_out` inside C). Holding a scoped pin from
    // `setInput` until `end()` would leak `r->transientPinCount > 0` whenever
    // a caller omits `end()`.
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
            else if (inBuf != null) Inflater.emptyPtr
            else null
          val nextOutPtr =
            if (needPinOut) pinnedOutArr.at(off)
            else Inflater.emptyPtr
          ZlibScoped.inflateScoped(
            stream,
            nextInPtr,
            availIn.toUInt,
            nextOutPtr,
            nbytes.toUInt,
            zlib.Z_SYNC_FLUSH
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

    if (err != zlib.Z_OK) {
      if (err == zlib.Z_STREAM_ERROR || err == zlib.Z_BUF_ERROR) {
        0
      } else if (err == zlib.Z_STREAM_END || err == zlib.Z_NEED_DICT) {
        val totalIn = stream.totalIn
        inRead += (totalIn - sin).toInt

        if (err == zlib.Z_STREAM_END) {
          isFinished = true
        } else {
          doesNeedDictionary = true
        }
        val totalOut = stream.totalOut
        (totalOut - sout).toInt
      } else {
        throw new DataFormatException(
          Inflater.zlibStatusToString(
            err,
            Option(stream.msg)
              .map(cstr => fromCString(cstr, StandardCharsets.UTF_8))
              .filter(_.nonEmpty)
          )
        )
      }
    } else {
      val totalIn = stream.totalIn
      val totalOut = stream.totalOut
      inRead += (totalIn - sin).toInt
      (totalOut - sout).toInt
    }
  }

  /** @since JDK 25 */
  override def close(): Unit = end()
}

private object Inflater {
  // Off-heap 1-byte dummy pointer for zero-length slices so zlib sees a
  // non-null buffer without permanently pinning a GC heap region.
  val emptyPtr: Ptr[Byte] = stdlib.calloc(1.toUSize, 1.toUSize)

  def createStream(noHeader: Boolean): zlib#z_streamp = {
    val stream = stdlib
      .calloc(1.toUSize, z_stream.size)
      .asInstanceOf[zlib#z_streamp]
    val wbits: Int =
      if (noHeader) 15 / -1
      else 15
    val err = zlib.inflateInit2(stream, wbits)
    if (err != zlib.Z_OK) {
      stdlib.free(stream.asInstanceOf[Ptr[Byte]])
      throw new ZipException(err.toString)
    }
    stream
  }

  private[Inflater] def zlibStatusToString(
      status: Int,
      msg: Option[String]
  ): String = {
    val errorName =
      if (status == zlib.Z_OK) " (Z_OK)"
      else if (status == zlib.Z_STREAM_END) " (Z_STREAM_END)"
      else if (status == zlib.Z_NEED_DICT) " (Z_NEED_DICT)"
      else if (status == zlib.Z_ERRNO) " (Z_ERRNO)"
      else if (status == zlib.Z_STREAM_ERROR) " (Z_STREAM_ERROR)"
      else if (status == zlib.Z_DATA_ERROR) " (Z_DATA_ERROR)"
      else if (status == zlib.Z_MEM_ERROR) " (Z_MEM_ERROR)"
      else if (status == zlib.Z_BUF_ERROR) " (Z_BUF_ERROR)"
      else if (status == zlib.Z_VERSION_ERROR) " (Z_VERSION_ERROR)"
      else ""
    val fullMsg = msg.map(m => s" - $m").getOrElse("")
    s"zlib status $status$errorName$fullMsg"
  }

}
