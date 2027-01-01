// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

/** Helix GC barrier IR constants, signatures, safepoint-free dataflow state, and shared barrier lowering predicates extracted from [[Lower]].
 */
private[scalanative] object HelixBarriers {
  private def Extern(id: String): nir.Global.Member =
    nir.Global.Top("__extern").member(nir.Sig.Extern(id))

  private val zero = nir.Val.Int(0)

  final case class HelixBlockState(
      freshYoung: Set[nir.Local],
      freshSatbFree: Set[nir.Local],
      ctorFreshThisActive: Boolean,
      freshUnescapedObjs: Map[nir.Local, Set[nir.Global.Member]],
      freshUnescapedArrs: Map[nir.Local, Set[Int]],
      safepointFreeLoadedRefs: Set[nir.Local],
      safepointFreeDirectRefPtrs: Set[nir.Local],
      cachedIsEvac: Option[nir.Val],
      cachedIsMarking: Option[nir.Val],
      cachedCardTableBias: Option[nir.Val],
      knownFinalFields: Map[(nir.Local, nir.Global.Member), nir.Val],
      knownMutableFields: Map[(nir.Local, nir.Global.Member), nir.Val]
  )
  object HelixBlockState {
    val Empty: HelixBlockState =
      HelixBlockState(
        Set.empty,
        Set.empty,
        false,
        Map.empty,
        Map.empty,
        Set.empty,
        Set.empty,
        None,
        None,
        None,
        Map.empty,
        Map.empty
      )
  }

  // Above this lowered NIR instruction count (e.g. massive static table
  // initializers like 50k-entry arrays), emit branchless 1-call barriers so
  // CFG basic-block count stays linear and LLVM -O2 compiles in milliseconds.
  // Compact 1-branch LVB/SATB gates keep IR small enough to inline across
  // large optimized interpreter/match loops up to 32k NIR instructions.
  final val HelixInlineBarrierMaxInsts = 32768
  // Threshold for inlining the cold `isEvac != 0` `(ptr - heapBase) <_u
  // heapSize` + `csetTable[rIdx] != 0` pre-filter directly at each LVB site.
  // Global non-loop inlining stays disabled (0) to protect `.text` and L1
  // I-cache on cold startup/init code, while `HelixInlineLoopCsetFilterMaxInsts`
  // selectively enables the cold-tail pre-filter inside natural loops
  // (`loopMemberBlocks`) so hot interpreter/serialization loops filter 95%+
  // non-CSet references before crossing the TU call to `load_barrier`.
  final val HelixInlineCsetFilterMaxInsts = 0
  final val HelixInlineLoopCsetFilterMaxInsts = 512

  def externName(g: nir.Global): Option[String] = g match {
    case nir.Global.Member(_, sig) =>
      sig.unmangled match {
        case nir.Sig.Extern(name) => Some(name)
        case _                    => None
      }
    case _ => None
  }

  def isHelixReferenceType(ty: nir.Type): Boolean = ty match {
    case nir.Type.Unit | nir.Type.Null | nir.Type.Nothing => false
    case _: nir.Type.RefKind                              => true
    case _                                                => false
  }

  def isHelixConstantNonHeap(v: nir.Val): Boolean = v match {
    case nir.Val.Null | _: nir.Val.String | _: nir.Val.Global | _: nir.Val.Zero | _: nir.Val.Const | _: nir.Val.ClassOf =>
      true
    case _ => false
  }

  def genHelixStateFieldPtr(
      buf: nir.InstructionBuilder,
      fieldIdx: nir.Val.Int,
      unwind: nir.Next
  )(implicit srcPosition: nir.SourcePosition, scopeId: nir.ScopeId): nir.Val =
    buf.elem(GCHelixStateStructTy, GCHelixState, Seq(zero, fieldIdx), unwind)

  // Helix GC barriers and pinning
  val GCPinName = "scalanative_GC_pin"
  // Single cache-line barrier state struct (matches `HelixBarrierState` in
  // `gc/helix/HelixHeap.h`).
  val GCHelixStateName = Extern("scalanative_GC_helix_state")
  val GCHelixState = nir.Val.Global(GCHelixStateName, nir.Type.Ptr)
  val GCHelixStateStructTy = nir.Type.StructValue(
    Seq(
      nir.Type.Byte, // 0: evacActive
      nir.Type.Byte, // 1: markingActive
      nir.Type.Byte, // 2: weakProcFlags
      nir.Type.Byte, // 3: regionShift
      nir.Type.Size, // 4: heapBase
      nir.Type.Size, // 5: heapSize
      nir.Type.Size, // 6: heapDecodeBase (heapBase - (HEAP_MIN_ENC << shift))
      nir.Type.Size, // 7: staticDecodeBase (staticBase - (STATIC_TAG << shift))
      nir.Type.Ptr, // 8: csetTable
      nir.Type.Ptr, // 9: cardTable
      nir.Type.Ptr // 10: cardTableBias (cardTable - (heapBase >> 9))
    )
  )
  val GCHelixStateEvacIdx = nir.Val.Int(0)
  val GCHelixStateMarkingIdx = nir.Val.Int(1)
  val GCHelixStateWeakProcFlagsIdx = nir.Val.Int(2)
  val GCHelixStateRegionShiftIdx = nir.Val.Int(3)
  val GCHelixStateHeapBaseIdx = nir.Val.Int(4)
  val GCHelixStateHeapSizeIdx = nir.Val.Int(5)
  val GCHelixStateHeapDecodeBaseIdx = nir.Val.Int(6)
  val GCHelixStateStaticDecodeBaseIdx = nir.Val.Int(7)
  val GCHelixStateCSetTableIdx = nir.Val.Int(8)
  val GCHelixStateCardTableIdx = nir.Val.Int(9)
  val GCHelixStateCardTableBiasIdx = nir.Val.Int(10)

  val GCHelixLoadBarrierName = Extern("scalanative_GC_helix_load_barrier")
  val GCHelixLoadBarrierSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Ptr), nir.Type.Ptr)

  /** The signature of the load barriers in this build.
   *
   *  References are in an address space of their own under precise statepoint
   *  mode, so there the declaration has to return one too: LLVM forgets what it
   *  knows of a function (that it is no safepoint and leaves the heap alone)
   *  at a call that has another type.
   */
  def helixLoadBarrierSig(implicit meta: Metadata): nir.Type.Function =
    if (HelixStatepointGate.isPreciseStatepointMode(meta))
      GCHelixLoadBarrierSig.copy(ret = nir.Rt.Object)
    else GCHelixLoadBarrierSig
  val GCHelixLoadBarrier = nir.Val.Global(GCHelixLoadBarrierName, nir.Type.Ptr)
  val GCHelixLoadBarrierFastName = Extern("scalanative_GC_helix_load_barrier_fast")
  val GCHelixLoadBarrierFast =
    nir.Val.Global(GCHelixLoadBarrierFastName, nir.Type.Ptr)
  val GCHelixLoadBarrierWideName = Extern("scalanative_GC_helix_load_barrier_wide")
  val GCHelixLoadBarrierWide =
    nir.Val.Global(GCHelixLoadBarrierWideName, nir.Type.Ptr)
  val GCHelixLoadBarrierWideFastName =
    Extern("scalanative_GC_helix_load_barrier_wide_fast")
  val GCHelixLoadBarrierWideFast =
    nir.Val.Global(GCHelixLoadBarrierWideFastName, nir.Type.Ptr)

  val GCHelixSatbBarrierName = Extern("scalanative_GC_helix_satb_barrier")
  val GCHelixSatbBarrierSig =
    nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Unit)
  val GCHelixSatbBarrier = nir.Val.Global(GCHelixSatbBarrierName, nir.Type.Ptr)
  val GCHelixSatbFastName = Extern("scalanative_GC_helix_satb_fast")
  val GCHelixSatbFast = nir.Val.Global(GCHelixSatbFastName, nir.Type.Ptr)
  val GCHelixSatbBarrierWideName = Extern("scalanative_GC_helix_satb_barrier_wide")
  val GCHelixSatbBarrierWide =
    nir.Val.Global(GCHelixSatbBarrierWideName, nir.Type.Ptr)
  val GCHelixSatbWideFastName = Extern("scalanative_GC_helix_satb_wide_fast")
  val GCHelixSatbWideFast =
    nir.Val.Global(GCHelixSatbWideFastName, nir.Type.Ptr)
  val GCHelixCardFastName = Extern("scalanative_GC_helix_card_fast")
  val GCHelixCardFast = nir.Val.Global(GCHelixCardFastName, nir.Type.Ptr)
  val GCHelixLoadRefCompressedColdName =
    Extern("scalanative_GC_helix_load_ref_compressed_cold")
  val GCHelixLoadRefCompressedColdSig =
    nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr)

  /** Its signature in this build, see `helixLoadBarrierSig`. */
  def helixLoadRefCompressedColdSig(implicit meta: Metadata): nir.Type.Function =
    if (HelixStatepointGate.isPreciseStatepointMode(meta))
      GCHelixLoadRefCompressedColdSig.copy(ret = nir.Rt.Object)
    else GCHelixLoadRefCompressedColdSig
  val GCHelixLoadRefCompressedCold =
    nir.Val.Global(GCHelixLoadRefCompressedColdName, nir.Type.Ptr)
  val GCHelixStoreRefCompressedColdName =
    Extern("scalanative_GC_helix_store_ref_compressed_cold")
  val GCHelixStoreRefCompressedColdSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Ptr), nir.Type.Unit)
  val GCHelixStoreRefCompressedCold =
    nir.Val.Global(GCHelixStoreRefCompressedColdName, nir.Type.Ptr)

  val GCHelixCompressOffheapName = Extern("scalanative_GC_helix_compress_offheap")
  val GCHelixCompressOffheapSig =
    nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Int)
  val GCHelixCompressOffheap =
    nir.Val.Global(GCHelixCompressOffheapName, nir.Type.Ptr)
  val GCHelixDecompressOffheapName =
    Extern("scalanative_GC_helix_decompress_offheap")
  val GCHelixDecompressOffheapSig =
    nir.Type.Function(Seq(nir.Type.Int), nir.Type.Ptr)
  val GCHelixDecompressOffheap =
    nir.Val.Global(GCHelixDecompressOffheapName, nir.Type.Ptr)
  // Only for compressed references, thus for 64-bit targets
  val offheapCodecs: Set[nir.Global] =
    Set(GCHelixCompressOffheapName, GCHelixDecompressOffheapName)

  // Compiler-only intrinsic intercepted by AbstractCodeGen -> HelixLLVMCodeGen
  // (emits zero-instruction `asm sideeffect "", "=r,0"` with
  // `InaccessibleMemOnly` + `NoUnwind` so LLVM never sinks compressed decode
  // past a call/safepoint or hoists/CSEs compressed encode across a safepoint
  // while killing the 64-bit pointer register). Never added to `injects`.
  val GCHelixPinRefRegName = Extern("scalanative_GC_helix_pin_ref_reg")
  val GCHelixPinRefRegSig =
    nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr)
  val GCHelixPinRefReg =
    nir.Val.Global(GCHelixPinRefRegName, nir.Type.Ptr)
  val GCHelixPinRefRegNonNullName = Extern(
    "scalanative_GC_helix_pin_ref_reg_nonnull"
  )
  val GCHelixPinRefRegNonNull =
    nir.Val.Global(GCHelixPinRefRegNonNullName, nir.Type.Ptr)

  val GCHelixLlvmAssumeName = Extern("llvm.assume")
  val GCHelixLlvmAssumeSig =
    nir.Type.Function(Seq(nir.Type.Bool), nir.Type.Unit)
  val GCHelixLlvmAssume =
    nir.Val.Global(GCHelixLlvmAssumeName, nir.Type.Ptr)

  val GCHelixWeakRefGetName = "scalanative_GC_helix_weak_ref_get"
  val GCHelixWeakRefRefersToName = "scalanative_GC_helix_weak_ref_refers_to"

  val AtomicMemoryOrderExterns: Map[String, nir.MemoryOrder] = Map(
    "scalanative_atomic_memory_order_relaxed" -> nir.MemoryOrder.Monotonic,
    "scalanative_atomic_memory_order_consume" -> nir.MemoryOrder.Acquire,
    "scalanative_atomic_memory_order_acquire" -> nir.MemoryOrder.Acquire,
    "scalanative_atomic_memory_order_release" -> nir.MemoryOrder.Release,
    "scalanative_atomic_memory_order_acq_rel" -> nir.MemoryOrder.AcqRel,
    "scalanative_atomic_memory_order_seq_cst" -> nir.MemoryOrder.SeqCst
  )

  /** A late compressed-reference helper (`HelixStatepointGate.useLateCompressedRefs`): a decode (`i32 -> ref`) or an encode (`ref -> i32`) of one shape,
   *  defined in every module that calls it and inlined by `HelixStatepointPlugin`.
   */
  final class LateRefHelper(val isDecode: Boolean, val shape: Int, val nonNull: Boolean) {
    val name: nir.Global.Member = {
      val kind = if (isDecode) "decode" else "encode"
      val shapeName = shape match {
        case LateRefHelper.HeapOnly     => "heap"
        case LateRefHelper.HeapOrStatic => "heap_or_static"
        case LateRefHelper.StaticOnly   => "static"
        case _                          => "any"
      }
      Extern(s"scalanative_GC_helix_late_${kind}_$shapeName${if (nonNull) "_nonnull" else ""}")
    }
    val sig: nir.Type.Function =
      if (isDecode) nir.Type.Function(Seq(nir.Type.Int), nir.Rt.Object)
      else nir.Type.Function(Seq(nir.Rt.Object), nir.Type.Int)
    val value: nir.Val.Global = nir.Val.Global(name, nir.Type.Ptr)

    /** The function attribute `HelixStatepointPlugin` knows the helper by. */
    def pluginAttr: String = if (isDecode) "helix-late-decode" else "helix-late-encode"
  }
  object LateRefHelper {

    /** The reference is null or in the heap. */
    final val HeapOnly = 0

    /** The reference may also be in the static area. */
    final val HeapOrStatic = 1

    /** The reference may also be a dynamic off-heap object, compressed through the runtime table. */
    final val Any = 2

    /** The reference is null or in the static area. */
    final val StaticOnly = 3

    val all: Seq[LateRefHelper] =
      for {
        isDecode <- Seq(true, false)
        shape <- Seq(HeapOnly, HeapOrStatic, Any, StaticOnly)
        nonNull <- Seq(false, true)
      } yield new LateRefHelper(isDecode, shape, nonNull)

    private val byName: Map[nir.Global, LateRefHelper] = all.map(h => (h.name: nir.Global) -> h).toMap
    private val index: Map[(Boolean, Int, Boolean), LateRefHelper] =
      all.map(h => (h.isDecode, h.shape, h.nonNull) -> h).toMap

    def get(name: nir.Global): Option[LateRefHelper] = byName.get(name)
    def decode(shape: Int, nonNull: Boolean): LateRefHelper = index((true, shape, nonNull))
    def encode(shape: Int, nonNull: Boolean): LateRefHelper = index((false, shape, nonNull))

    /** What the linked program declares of the helpers; each module that calls one defines it. */
    def injects: Seq[nir.Defn] = {
      implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
      all.map(h => nir.Defn.Declare(attrs, h.name, h.sig))
    }

    val attrs: nir.Attrs = nir.Attrs.None.withIsExtern(true).withInlineHint(nir.Attr.NoInline)
  }

  val GCHelixPinName = Extern("scalanative_GC_helix_pin")
  val GCHelixPinSig = nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Unit)
  val GCHelixPin = nir.Val.Global(GCHelixPinName, nir.Type.Ptr)

  val GCHelixPinRawPtrName = Extern("scalanative_GC_helix_pin_raw_ptr")
  val GCHelixPinRawPtrSig = nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr)
  val GCHelixPinRawPtr = nir.Val.Global(GCHelixPinRawPtrName, nir.Type.Ptr)

  val GCHelixAllocRawPtrBoxName = Extern("scalanative_GC_helix_alloc_raw_ptr_box")
  val GCHelixAllocRawPtrBoxSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Size), nir.Type.Ptr)
  val GCHelixAllocRawPtrBox =
    nir.Val.Global(GCHelixAllocRawPtrBoxName, nir.Type.Ptr)

  val GCHelixRegisterRawPtrOwnerName = Extern(
    "scalanative_GC_helix_register_raw_ptr_owner"
  )
  val GCHelixRegisterRawPtrOwnerSig =
    nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Unit)
  val GCHelixRegisterRawPtrOwner =
    nir.Val.Global(GCHelixRegisterRawPtrOwnerName, nir.Type.Ptr)

  val GCHelixAllocImmortalName = Extern("scalanative_GC_helix_alloc_immortal")
  val GCHelixAllocImmortalSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Size), nir.Type.Ptr)
  val GCHelixAllocImmortal =
    nir.Val.Global(GCHelixAllocImmortalName, nir.Type.Ptr)

  val GCHelixAllocPinnedName = Extern("scalanative_GC_helix_alloc_pinned")
  val GCHelixAllocPinnedSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Size), nir.Type.Ptr)
  val GCHelixAllocPinned =
    nir.Val.Global(GCHelixAllocPinnedName, nir.Type.Ptr)

  final val HelixSmallAllocMaxSize = 80
  val HelixSmallAllocSizes: Seq[Int] =
    Seq(8, 16, 24, 32, 40, 48, 56, 64, 72, 80)
  val GCHelixAllocSmallOneArgSig: nir.Type.Function =
    nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr)
  def GCHelixAllocSmallOneArgSig(
      clsType: nir.Type.RefKind
  ): nir.Type.Function =
    GCHelixAllocSmallOneArgSig.copy(ret = clsType)
  val GCHelixAllocSmallNamesBySize: Map[Int, nir.Global.Member] =
    HelixSmallAllocSizes
      .map(sz => sz -> Extern(s"scalanative_GC_helix_alloc_small_$sz"))
      .toMap
  val GCHelixAllocSmallBySize: Map[Int, nir.Val.Global] =
    GCHelixAllocSmallNamesBySize.map {
      case (sz, nm) => sz -> nir.Val.Global(nm, nir.Type.Ptr)
    }
  val HelixSizeSpecializedSmallAllocBytesByName: Map[String, Int] =
    HelixSmallAllocSizes
      .map(sz => s"scalanative_GC_helix_alloc_small_$sz" -> sz)
      .toMap
  val HelixSizeSpecializedSmallAllocNames: Set[String] =
    HelixSizeSpecializedSmallAllocBytesByName.keySet
  val HelixArrayStrides: Seq[Int] = Seq(1, 2, 4, 8)
  val GCHelixAllocArrayStrideSig: nir.Type.Function =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Size), nir.Type.Ptr)
  def GCHelixAllocArrayStrideSig(
      retTy: nir.Type.RefKind
  ): nir.Type.Function =
    GCHelixAllocArrayStrideSig.copy(ret = retTy)
  val GCHelixAllocArrayNamesByStride: Map[Int, nir.Global.Member] =
    HelixArrayStrides
      .map(st => st -> Extern(s"scalanative_GC_helix_alloc_array_$st"))
      .toMap
  val GCHelixAllocArrayByStride: Map[Int, nir.Val.Global] =
    GCHelixAllocArrayNamesByStride.map {
      case (st, nm) => st -> nir.Val.Global(nm, nir.Type.Ptr)
    }
  val HelixStrideSpecializedArrayAllocNames: Set[String] =
    HelixArrayStrides.map(st => s"scalanative_GC_helix_alloc_array_$st").toSet
  val GCHelixAllocSmallArrayName: nir.Global.Member =
    Extern("scalanative_GC_helix_alloc_small_array")
  val GCHelixAllocSmallArraySig: nir.Type.Function =
    nir.Type.Function(
      Seq(nir.Type.Ptr, nir.Type.Size, nir.Type.Int, nir.Type.Int),
      nir.Type.Ptr
    )
  def GCHelixAllocSmallArraySig(
      retTy: nir.Type.RefKind
  ): nir.Type.Function =
    GCHelixAllocSmallArraySig.copy(ret = retTy)
  val GCHelixAllocSmallArray: nir.Val.Global =
    nir.Val.Global(GCHelixAllocSmallArrayName, nir.Type.Ptr)

  def isHelixSizeSpecializedSmallAlloc(nm: String): Boolean =
    HelixSizeSpecializedSmallAllocNames.contains(nm)
  def isHelixSmallArrayAlloc(nm: String): Boolean =
    nm == "scalanative_GC_helix_alloc_small_array"
  def isHelixStrideSpecializedArrayAlloc(nm: String): Boolean =
    HelixStrideSpecializedArrayAllocNames.contains(nm)

  /** Minimum guaranteed dereferenceable byte count (> 0) iff `mn` is a Helix heap allocator entrypoint that always returns a fresh (`noalias`), `nonnull`
   *  (throwing via `noreturn` on OOM), `HELIX_ALLOC_ALIGNMENT`-aligned heap object; returns `0` for non-allocator symbols.
   */
  def allocatorMinDereferenceableBytes(
      mn: String,
      objectHeaderBytes: Int,
      arrayHeaderBytes: Int
  ): Int = {
    HelixSizeSpecializedSmallAllocBytesByName.get(mn) match {
      case Some(sz) => math.max(sz, objectHeaderBytes)
      case None     =>
        if (isHelixSmallArrayAlloc(mn) ||
            isHelixStrideSpecializedArrayAlloc(mn) ||
            mn == "scalanative_GC_helix_alloc_blob_array" ||
            mn == "scalanative_GC_alloc_array" ||
            mn == "scalanative_GC_helix_copy_of_refs" ||
            mn == "scalanative_GC_helix_copy_of_prim")
          arrayHeaderBytes
        else if (mn == "scalanative_GC_helix_alloc_raw_ptr_box" ||
            mn == "scalanative_GC_helix_alloc_immortal" ||
            mn == "scalanative_GC_helix_alloc_pinned" ||
            mn == "scalanative_GC_alloc_small" ||
            mn == "scalanative_GC_alloc" ||
            mn == "scalanative_GC_alloc_large")
          objectHeaderBytes
        else 0
    }
  }

  /** Returns `Some((constLen, elemStride, alignedBytes))` iff `op` is an unzoned Helix `Op.Arrayalloc` whose element stride and non-negative length are
   *  statically known, whose runtime array `Class` is reachable, and whose total aligned byte size is `<= 80` bytes.
   */
  def smallArraySpec(
      op: nir.Op.Arrayalloc
  )(implicit meta: Metadata): Option[(Int, Int, Int)] = {
    if (!meta.platform.useHelixGCBarriers || op.zone.nonEmpty) return None
    val constLen = op.init match {
      case nir.Val.Int(len) if len >= 0 => len
      case arrVal: nir.Val.ArrayValue   => arrVal.values.length
      case _                            => return None
    }
    val elemStride = op.ty match {
      case nir.Type.Bool | nir.Type.Byte   => 1
      case nir.Type.Char | nir.Type.Short  => 2
      case nir.Type.Int | nir.Type.Float   => 4
      case nir.Type.Long | nir.Type.Double => 8
      case _: nir.Type.RefKind             =>
        if (meta.usesCompressedRefs || meta.platform.is32Bit) 4 else 8
      case _ => return None
    }
    val allocAlign =
      if (meta.usesCompressedRefs) math.max(8, meta.compressedRefAlignBytes)
      else 8
    val rawBytes =
      meta.layouts.ArrayHeader.size.toLong + constLen.toLong * elemStride.toLong
    val alignedLong =
      (rawBytes + allocAlign.toLong - 1L) & ~(allocAlign.toLong - 1L)
    if (alignedLong > HelixSmallAllocMaxSize.toLong) return None
    val arrClsName = nir.Type.arrayClassName(op.ty)
    if (!meta.analysis.infos.get(arrClsName).exists(_.isInstanceOf[linker.Class]))
      return None
    Some((constLen, elemStride, alignedLong.toInt))
  }

  val GCHelixAtomicCasIntptrName = Extern("scalanative_GC_helix_atomic_cas_intptr")
  val GCHelixAtomicCasIntptrSig = nir.Type.Function(
    Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Size, nir.Type.Int, nir.Type.Int, nir.Type.Bool),
    nir.Type.Bool
  )
  val GCHelixAtomicCasIntptr =
    nir.Val.Global(GCHelixAtomicCasIntptrName, nir.Type.Ptr)

  val GCHelixAtomicLoadRefName = Extern("scalanative_GC_helix_atomic_load_ref")
  val GCHelixAtomicLoadRefSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Int), nir.Type.Ptr)
  val GCHelixAtomicLoadRef =
    nir.Val.Global(GCHelixAtomicLoadRefName, nir.Type.Ptr)

  val GCHelixAtomicStoreRefName = Extern("scalanative_GC_helix_atomic_store_ref")
  val GCHelixAtomicStoreRefSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Int), nir.Type.Unit)
  val GCHelixAtomicStoreRef =
    nir.Val.Global(GCHelixAtomicStoreRefName, nir.Type.Ptr)

  val GCHelixAtomicExchangeRefName =
    Extern("scalanative_GC_helix_atomic_exchange_ref")
  val GCHelixAtomicExchangeRefSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Int), nir.Type.Ptr)
  val GCHelixAtomicExchangeRef =
    nir.Val.Global(GCHelixAtomicExchangeRefName, nir.Type.Ptr)

  val GCHelixAtomicCasRefName = Extern("scalanative_GC_helix_atomic_cas_ref")
  val GCHelixAtomicCasRefSig = nir.Type.Function(
    Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Ptr, nir.Type.Int, nir.Type.Int, nir.Type.Bool),
    nir.Type.Bool
  )
  val GCHelixAtomicCasRef =
    nir.Val.Global(GCHelixAtomicCasRefName, nir.Type.Ptr)

  val HelixAtomicLoadNames: Set[String] = Set(
    "scalanative_atomic_load_intptr",
    "scalanative_atomic_load_explicit_intptr"
  )
  val HelixAtomicStoreNames: Set[String] = Set(
    "scalanative_atomic_init_intptr",
    "scalanative_atomic_store_intptr",
    "scalanative_atomic_store_explicit_intptr"
  )
  val HelixAtomicExchangeNames: Set[String] = Set(
    "scalanative_atomic_exchange_intptr",
    "scalanative_atomic_exchange_explicit_intptr"
  )
  val HelixAtomicCasNames: Set[String] = Set(
    "scalanative_atomic_compare_exchange_strong_intptr",
    "scalanative_atomic_compare_exchange_strong_explicit_intptr",
    "scalanative_atomic_compare_exchange_weak_intptr",
    "scalanative_atomic_compare_exchange_weak_explicit_intptr"
  )

  val HelixAtomicRefLoadNames: Set[String] = Set(
    "scalanative_atomic_load_ref",
    "scalanative_atomic_load_explicit_ref"
  )
  val HelixAtomicRefStoreNames: Set[String] = Set(
    "scalanative_atomic_init_ref",
    "scalanative_atomic_store_ref",
    "scalanative_atomic_store_explicit_ref"
  )
  val HelixAtomicRefExchangeNames: Set[String] = Set(
    "scalanative_atomic_exchange_ref",
    "scalanative_atomic_exchange_explicit_ref"
  )
  val HelixAtomicRefCasNames: Set[String] = Set(
    "scalanative_atomic_compare_exchange_strong_ref",
    "scalanative_atomic_compare_exchange_strong_explicit_ref",
    "scalanative_atomic_compare_exchange_weak_ref",
    "scalanative_atomic_compare_exchange_weak_explicit_ref"
  )

  val GCHelixSafepointActionName =
    Extern("scalanative_GC_helix_safepoint_action")
  val GCHelixYieldSlowName = Extern("scalanative_GC_helix_yield_slow")
  val GCHelixYieldSlowSig = nir.Type.Function(Nil, nir.Type.Unit)

  def injects(implicit meta: Metadata): Seq[nir.Defn] = {
    val loadBarrierSig = helixLoadBarrierSig
    implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
    def noInlineExternDecl(
        name: nir.Global.Member,
        signature: nir.Type.Function
    ): nir.Defn.Declare = nir.Defn.Declare(
      nir.Attrs.None.withIsExtern(true).withInlineHint(nir.Attr.NoInline),
      name,
      signature
    )
    Seq(
      nir.Defn.Var(
        nir.Attrs.None.withIsExtern(true),
        GCHelixStateName,
        GCHelixStateStructTy,
        nir.Val.Zero(GCHelixStateStructTy)
      ),
      nir.Defn.Var(
        nir.Attrs.None.withIsExtern(true),
        GCHelixSafepointActionName,
        nir.Type.Int,
        nir.Val.Int(0)
      ),
      noInlineExternDecl(GCHelixYieldSlowName, GCHelixYieldSlowSig),
      // Omit `NoInline` on `load_barrier` / `load_barrier_wide`: on non-x86-64
      // targets their C fast paths touch zero TLS (`helixLoadBarrierEvacSlow`
      // stays `NOINLINE`), enabling Thin/Full LTO inlining of the cset filter,
      // while x86-64 naked-asm definitions still enforce `NOINLINE` in C.
      nir.Defn.Declare(
        nir.Attrs.None.withIsExtern(true),
        GCHelixLoadBarrierName,
        loadBarrierSig
      ),
      noInlineExternDecl(GCHelixLoadBarrierFastName, loadBarrierSig),
      nir.Defn.Declare(
        nir.Attrs.None.withIsExtern(true),
        GCHelixLoadBarrierWideName,
        loadBarrierSig
      ),
      noInlineExternDecl(GCHelixLoadBarrierWideFastName, loadBarrierSig),
      noInlineExternDecl(GCHelixSatbBarrierName, GCHelixSatbBarrierSig),
      noInlineExternDecl(GCHelixSatbFastName, GCHelixSatbBarrierSig),
      noInlineExternDecl(GCHelixSatbBarrierWideName, GCHelixSatbBarrierSig),
      noInlineExternDecl(GCHelixSatbWideFastName, GCHelixSatbBarrierSig),
      noInlineExternDecl(GCHelixCardFastName, GCHelixSatbBarrierSig),
      noInlineExternDecl(
        GCHelixLoadRefCompressedColdName,
        helixLoadRefCompressedColdSig
      ),
      noInlineExternDecl(
        GCHelixStoreRefCompressedColdName,
        GCHelixStoreRefCompressedColdSig
      ),
      noInlineExternDecl(GCHelixCompressOffheapName, GCHelixCompressOffheapSig),
      noInlineExternDecl(
        GCHelixDecompressOffheapName,
        GCHelixDecompressOffheapSig
      ),
      noInlineExternDecl(GCHelixPinName, GCHelixPinSig),
      noInlineExternDecl(GCHelixPinRawPtrName, GCHelixPinRawPtrSig),
      noInlineExternDecl(GCHelixAllocRawPtrBoxName, GCHelixAllocRawPtrBoxSig),
      noInlineExternDecl(
        GCHelixRegisterRawPtrOwnerName,
        GCHelixRegisterRawPtrOwnerSig
      ),
      noInlineExternDecl(GCHelixAllocImmortalName, GCHelixAllocImmortalSig),
      noInlineExternDecl(GCHelixAllocPinnedName, GCHelixAllocPinnedSig),
      noInlineExternDecl(
        GCHelixAtomicCasIntptrName,
        GCHelixAtomicCasIntptrSig
      ),
      noInlineExternDecl(GCHelixAtomicLoadRefName, GCHelixAtomicLoadRefSig),
      noInlineExternDecl(GCHelixAtomicStoreRefName, GCHelixAtomicStoreRefSig),
      noInlineExternDecl(
        GCHelixAtomicExchangeRefName,
        GCHelixAtomicExchangeRefSig
      ),
      noInlineExternDecl(GCHelixAtomicCasRefName, GCHelixAtomicCasRefSig),
      nir.Defn.Declare(
        nir.Attrs.None.withIsExtern(true),
        GCHelixLlvmAssumeName,
        GCHelixLlvmAssumeSig
      )
    ) ++ HelixSmallAllocSizes.map { sz =>
      // Intentionally omit `NoInline` on `<= 80B` size-specialized allocators
      // so Clang LTO inlines small fast paths while leaving >80B allocations
      // out-of-line to protect L1 I-cache.
      nir.Defn.Declare(
        nir.Attrs.None.withIsExtern(true),
        GCHelixAllocSmallNamesBySize(sz),
        GCHelixAllocSmallOneArgSig
      )
    } ++ HelixArrayStrides.map { st =>
      nir.Defn.Declare(
        nir.Attrs.None.withIsExtern(true),
        GCHelixAllocArrayNamesByStride(st),
        GCHelixAllocArrayStrideSig(nir.Rt.Object)
      )
    } :+ nir.Defn.Declare(
      nir.Attrs.None.withIsExtern(true),
      GCHelixAllocSmallArrayName,
      GCHelixAllocSmallArraySig(nir.Rt.Object)
    )
  }
}
