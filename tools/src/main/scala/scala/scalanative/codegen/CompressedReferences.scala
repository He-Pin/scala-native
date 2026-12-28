package scala.scalanative
package codegen

/** 32-bit compressed object references for Helix GC on 64-bit targets with
 *  build-time 3-tier adaptive addressing:
 *    - `maxHeapSize <= ~31 GiB` (or unspecified): `Shift = 3` (8-byte
 *      alignment, maximum object density)
 *    - `~31 GiB < maxHeapSize <= ~62 GiB`: `Shift = 4` (16-byte alignment,
 *      retains 32-bit reference slots and halves bitmap footprint)
 *    - `maxHeapSize > ~62 GiB` (e.g. 64 GiB .. 1 TiB+): wide 64-bit pointers
 *
 *  Managed reference fields (excluding `wideRefClasses`) and `ObjectArray`
 *  elements are stored as 4-byte `uint32_t` shifted indices:
 *    - `0` -> `null`
 *    - `1 .. 0x000FFFFF` -> uninhabited low guard band (rejects small 32-bit
 *      integers and upper 32-bit halves of 64-bit pointers in custom-root
 *      scans)
 *    - `0x00100000 .. 0xF7FFFFFF` -> GC heap (`heapDecodeBase + (enc <<
 *      shift)`, ~31 GiB for Shift=3, ~62 GiB for Shift=4)
 *    - `0xF8000000 .. 0xFFEFFFFF` -> static sections (`staticDecodeBase + (enc
 *      << shift)`, up to 1016 MiB for Shift=3, 2032 MiB for Shift=4)
 *    - `0xFFF00000 .. 0xFFFFFFFF` -> cold 2-level radix off-heap fallback table
 *      (1M slots)
 *
 *  Zero-based references (`build.HelixLLVMConfig.usesZeroBasedRefs`) of a
 *  position dependent executable have no bases: an object is `enc << shift`,
 *  below 2 GiB in a static section and above in the heap. The off-heap table
 *  stays where it is.
 *
 *  Must stay strictly in sync with `HELIX_COMPRESSED_*` in
 *  `nativelib/src/main/resources/scala-native/gc/helix/HelixConstants.h`.
 */
private[scalanative] object CompressedReferences {

  /** 8-byte alignment shift (`1 << 3 = 8`, heaps up to ~31 GiB). */
  final val DefaultShift = 3

  /** 16-byte alignment shift (`1 << 4 = 16`, heaps up to ~62 GiB). */
  final val LargeHeapShift = 4

  final val SizeInBytes = 4L
  final val AlignmentInBytes = 4L

  /** Tag boundaries matching `HelixConstants.h`. */
  final val HeapMinEnc = 0x00100000
  final val StaticTag = 0xf8000000
  final val OffheapTag = 0xfff00000

  def maxHeapBytesForShift(shift: Int): Long = {
    require(
      shift == DefaultShift || shift == LargeHeapShift,
      s"Unsupported compressed reference shift: $shift"
    )
    (java.lang.Integer.toUnsignedLong(StaticTag) -
      java.lang.Integer.toUnsignedLong(HeapMinEnc)) << shift
  }

  /** Lowest address of the heap under zero-based references. The sections of a
   *  position dependent executable lie below.
   */
  final val ZeroBasedHeapMinAddress: Long = 1L << 31

  /** The largest heap that zero-based references reach. */
  def maxZeroBasedHeapBytes(shift: Int): Long =
    (java.lang.Integer.toUnsignedLong(OffheapTag) << shift) -
      ZeroBasedHeapMinAddress

  /** Maximum GC heap size addressable with Shift=3 (31 GiB - 8 MiB). */
  final val MaxHeapBytesShift3: Long = maxHeapBytesForShift(DefaultShift)

  /** Maximum GC heap size addressable with Shift=4 (62 GiB - 16 MiB). */
  final val MaxHeapBytesShift4: Long = maxHeapBytesForShift(LargeHeapShift)

  /** Bit ORed into `Rtti.refFieldOffsets` entries that remain 64-bit wide even
   *  when compressed references are enabled (`java.lang.String.value`,
   *  `java.lang.Class`, and stack-allocated lambda shapes). Must match
   *  `HELIX_REF_OFFSET_WIDE_BIT` in `HelixConstants.h`.
   */
  final val WideRefOffsetBit = 0x40000000

  final val CDefine = "SCALANATIVE_HELIX_COMPRESSED_REFS"
  final val CShiftDefine = "SCALANATIVE_HELIX_COMPRESSED_SHIFT"
  final val CZeroBaseDefine = "SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE"

  /** True iff fields/array elements of `ty` are stored as 32-bit compressed
   *  references when compressed references are enabled. Matches every type
   *  recorded by `MemoryLayout.referenceFieldsOffsets`.
   */
  def isCompressedFieldType(ty: nir.Type): Boolean =
    ty.isInstanceOf[nir.Type.RefKind]

  private def internalPropertyEnabled: Option[Boolean] =
    sys.props
      .get("scalanative.internal.compressedReferences")
      .flatMap(build.BooleanOption.tryParse(_).toOption)

  /** Selects the active compressed-reference alignment shift (`Some(3)` or
   *  `Some(4)`), or `None` when 64-bit wide references are used.
   */
  def shiftFor(
      config: build.NativeConfig,
      env: String => Option[String] = name => Option(System.getenv(name))
  ): Option[Int] = {
    val is32Bit = scala.util.Try(config.is32BitPlatform).getOrElse(false)
    if (is32Bit || config.gc != build.GC.helix) {
      None
    } else {
      val resolved =
        build.GarbageCollectorConfig.Settings.resolve(config, env).values
      val enabledOpt = resolved.compressedReferences.orElse(
        internalPropertyEnabled
      )
      if (enabledOpt.contains(false)) {
        None
      } else {
        resolved.compressedReferencesShift match {
          case Some(shift)
              if shift == DefaultShift || shift == LargeHeapShift =>
            if (resolved.maxHeapSize.forall(
                  _.bytes <= maxHeapBytesForShift(shift)
                ))
              Some(shift)
            else None
          case Some(_) =>
            None
          case None =>
            resolved.maxHeapSize match {
              case None =>
                Some(DefaultShift)
              case Some(max) if max.bytes <= MaxHeapBytesShift3 =>
                Some(DefaultShift)
              case Some(max) if max.bytes <= MaxHeapBytesShift4 =>
                Some(LargeHeapShift)
              case Some(_) =>
                None
            }
        }
      }
    }
  }

  /** True iff compressed references are enabled for `config`. */
  def isUsed(config: build.NativeConfig): Boolean =
    shiftFor(config).isDefined

  /** Internal JVM-property switches affecting layout, for build checksums
   *  (mirrors `ClassReference`). `GarbageCollectorConfig` settings and their
   *  environment variables are already hashed separately by `Build`.
   */
  def switches: Seq[Boolean] = Seq(internalPropertyEnabled.getOrElse(true))

  def compileOptions(config: build.NativeConfig): Seq[String] =
    shiftFor(config).toSeq.flatMap { shift =>
      Seq(s"-D$CDefine=1", s"-D$CShiftDefine=$shift")
    }
}
