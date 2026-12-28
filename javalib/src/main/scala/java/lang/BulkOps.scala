package java.lang

import scala.annotation.switch

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.runtime.{
  Array => RuntimeArray, Intrinsics, RawPtr, RawSize, ffi
}
import scala.scalanative.unsafe._

/** Loops over the elements of primitive arrays, for arrays long enough to pay
 *  for a call to code that vectorizes.
 *
 *  Arrays are passed with the base 2 logarithm of their element size. Callers
 *  check the ranges.
 *
 *  The C code does not reach a safepoint, so a long range is passed in pieces:
 *  a collection does not wait for the whole of it, and addresses into the
 *  arrays are taken again for each.
 */
private[java] object BulkOps {

  /** Shorter ranges, in bytes, are left to a loop in Scala. */
  final val MinBytes = 32

  private final val PieceBytesLog2 = 18

  @alwaysinline private def addressOf(
      array: AnyRef,
      index: Int,
      log2ElemSize: Int
  ): RawPtr = RuntimeArray.unsafeElemRawPtr(array, index, log2ElemSize)

  /** Whether `len` elements of `a` from `aFrom` have the same bits as those of
   *  `b` from `bFrom`.
   */
  @noinline def sameBits(
      a: AnyRef,
      aFrom: Int,
      b: AnyRef,
      bFrom: Int,
      len: Int,
      log2ElemSize: Int
  ): scala.Boolean = {
    val piece = 1 << (PieceBytesLog2 - log2ElemSize)
    var i = 0
    while (len - i > piece) {
      if (!samePiece(a, aFrom + i, b, bFrom + i, piece, log2ElemSize))
        return false
      i += piece
    }
    samePiece(a, aFrom + i, b, bFrom + i, len - i, log2ElemSize)
  }

  @alwaysinline private def samePiece(
      a: AnyRef,
      aFrom: Int,
      b: AnyRef,
      bFrom: Int,
      len: Int,
      log2ElemSize: Int
  ): scala.Boolean =
    ffi.memcmp(
      addressOf(a, aFrom, log2ElemSize),
      addressOf(b, bFrom, log2ElemSize),
      Intrinsics.castIntToRawSizeUnsigned(len << log2ElemSize)
    ) == 0

  /** Index, from the start of the ranges, of the first of `len` elements of `a`
   *  from `aFrom` with other bits than that of `b` from `bFrom`, or `len`.
   */
  @noinline def mismatch(
      a: AnyRef,
      aFrom: Int,
      b: AnyRef,
      bFrom: Int,
      len: Int,
      log2ElemSize: Int
  ): Int = {
    val piece = 1 << (PieceBytesLog2 - log2ElemSize)
    var i = 0
    while (i < len) {
      val n = Math.min(piece, len - i)
      val sameBytes = Intrinsics.castRawSizeToInt(
        BulkOpsC.mismatch(
          addressOf(a, aFrom + i, log2ElemSize),
          addressOf(b, bFrom + i, log2ElemSize),
          Intrinsics.castIntToRawSizeUnsigned(n << log2ElemSize)
        )
      )
      val same = sameBytes >> log2ElemSize
      i += same
      if (same < n) return i
    }
    len
  }

  /** The first index from `from`, below `until`, of a byte `first` that has a
   *  byte `last` at `distance` after it, or `until`. The range has to be short.
   */
  @alwaysinline def findEnds(
      a: AnyRef,
      from: Int,
      until: Int,
      distance: Int,
      first: Int,
      last: Int
  ): Int =
    from + Intrinsics.castRawSizeToInt(
      BulkOpsC.findEnds(
        addressOf(a, from, 0),
        Intrinsics.castIntToRawSizeUnsigned(until - from),
        Intrinsics.castIntToRawSizeUnsigned(distance),
        first,
        last
      )
    )

  // Element types of `hash`
  final val Latin1 = 0
  final val Bytes = 1
  final val Chars = 2
  final val Shorts = 3
  final val Ints = 4

  /** `initial` with `hash = 31 * hash + element` applied for each of `len`
   *  elements of `a` from `from`, which are of type `elemType`.
   */
  @noinline def hash(
      a: AnyRef,
      from: Int,
      len: Int,
      initial: Int,
      elemType: Int
  ): Int = {
    val log2ElemSize =
      if (elemType <= Bytes) 0 else if (elemType <= Shorts) 1 else 2
    val piece = 1 << (PieceBytesLog2 - log2ElemSize)
    var hash = initial
    var i = 0
    while (i < len) {
      val n = Math.min(piece, len - i)
      val size = Intrinsics.castIntToRawSizeUnsigned(n)
      val start = addressOf(a, from + i, log2ElemSize)
      hash = (elemType: @switch) match {
        case Latin1 => BulkOpsC.hashU8(start, size, hash)
        case Bytes  => BulkOpsC.hashI8(start, size, hash)
        case Chars  => BulkOpsC.hashU16(start, size, hash)
        case Shorts => BulkOpsC.hashI16(start, size, hash)
        case _      => BulkOpsC.hashI32(start, size, hash)
      }
      i += n
    }
    hash
  }
}

@extern
@define("__SCALANATIVE_JAVALIB_BULK_OPS")
private[lang] object BulkOpsC {
  @name("scalanative_bulk_mismatch")
  def mismatch(a: RawPtr, b: RawPtr, len: RawSize): RawSize =
    extern

  @name("scalanative_bulk_find_ends")
  def findEnds(
      a: RawPtr,
      starts: RawSize,
      distance: RawSize,
      first: Int,
      last: Int
  ): RawSize = extern

  @name("scalanative_bulk_hash_u8")
  def hashU8(a: RawPtr, len: RawSize, initial: Int): Int = extern

  @name("scalanative_bulk_hash_i8")
  def hashI8(a: RawPtr, len: RawSize, initial: Int): Int = extern

  @name("scalanative_bulk_hash_u16")
  def hashU16(a: RawPtr, len: RawSize, initial: Int): Int = extern

  @name("scalanative_bulk_hash_i16")
  def hashI16(a: RawPtr, len: RawSize, initial: Int): Int = extern

  @name("scalanative_bulk_hash_i32")
  def hashI32(a: RawPtr, len: RawSize, initial: Int): Int = extern
}
