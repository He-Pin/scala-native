package scala.scalanative
package codegen
package llvm

/** Helix GC LLVM IR codegen helpers extracted from [[AbstractCodeGen]].
 *
 *  Encapsulates `preserve_mostcc` / `cold` slow-path barrier calling
 *  conventions, per-function tracking of `scalanative_GC_helix_state` flag
 *  checks (`!prof` unlikely branch weights) and startup-immutable fields
 *  (`!invariant.load`), and safepoint trap compiler fences (`~{memory}`).
 */
private[llvm] final class HelixLLVMCodeGen(
    meta: Metadata,
    moduleBuilder: ir.ModuleBuilder
) {
  private val useBarriers: Boolean = meta.platform.useHelixGCBarriers
  private val types = moduleBuilder.types
  private val constants = moduleBuilder.constants

  // Slow-path Helix barrier C entrypoints keep caller-saved registers intact
  // (`preserve_mostcc`) and are marked `cold` so inlined fast paths do not
  // spill registers across barrier checks (inspired by PR #5292).
  // Must match `HELIX_BARRIER_SLOW_PATH` (void) and `HELIX_LVB_SLOW_PATH`
  // (non-void read barriers) in `gc/helix/HelixConstants.h`.
  private lazy val voidBarrierPreservesMost: Boolean =
    meta.buildConfig.helixPreserveMostSupported

  private lazy val lvbBarrierPreservesMost: Boolean =
    meta.buildConfig.helixPreserveMostSupported &&
      meta.buildConfig.targetsAarch64

  // On x86-64 the runtime implements these two in assembly, whatever Clang
  // compiles it, see `HELIX_LVB_KEEPS_REGISTERS` in `HelixConstants.h`.
  private lazy val loadBarrierKeepsRegisters: Boolean =
    useBarriers &&
      meta.buildConfig.targetsX86_64 &&
      !meta.buildConfig.compilerConfig.is32BitPlatform &&
      !meta.buildConfig.targetsWindows

  private val flagPtrIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(32) else null
  private val invariantPtrIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(32) else null
  private val flagLoadIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(32) else null
  private val csetTableFieldPtrIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(16) else null
  private val csetTablePtrIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(16) else null
  private val unlikelyCondIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(32) else null
  private val coldBlockIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(32) else null
  private val evacBranchBlockIds: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(32) else null

  // An array's length (`ArrayHeader.LengthIdx`) is written once before the
  // array is published, is never overlapped by the forwarding word (word 0
  // only in `HelixObject_TryInstallForwarding`) or `lockWord`, and is copied
  // verbatim on relocation. Live array SSA pointers are stack/register-pinned
  // across safepoints under conservative roots (or rewritten in place under
  // precise statepoints), and Scala Native never stack-allocates managed
  // arrays. Loading the length is therefore `!invariant.load`, letting LLVM
  // hoist one load across element stores, calls, and GC polls instead of
  // reloading it on every bounds check. `GC_HELIX_INVARIANT_ARRAY_LENGTH=0`
  // disables this optimization.
  private val invariantArrayLength: Boolean =
    useBarriers && HelixLLVMCodeGen.invariantArrayLengthEnabled(sys.env.get)
  private val arrayHeaderLayout: nir.Type.StructValue =
    meta.layouts.ArrayHeader.layout
  private val arrayLengthIdx: Int = meta.layouts.ArrayHeader.LengthIdx

  private var invariantLoadNode = ir.MetadataRef.None
  private var unlikelyBranchWeightsNode = ir.MetadataRef.None
  private var nonPinnedAllocNode = ir.MetadataRef.None
  private var likelyBranchWeightsNode = ir.MetadataRef.None
  private var unlikelyNullBranchWeightsNode = ir.MetadataRef.None

  private lazy val gcCompilerFenceType =
    types.function(types.void, ir.TypeIds.empty, varargs = false)
  private lazy val gcCompilerFenceAsm: ir.Value =
    ir.Value.const(
      constants.inlineAsm(
        gcCompilerFenceType,
        "",
        "~{memory}",
        sideEffect = true
      )
    )

  // Zero-instruction opaque register pin for 64-bit references at compressed
  // encode/decode boundaries: prevents LLVM LICM/CSE/Sink from holding an
  // unscannable 32-bit compressed index across a GC safepoint while killing
  // the 64-bit pointer register. `InaccessibleMemOnly` avoids aliasing visible
  // heap/state memory (preserving cached `heapDecodeBase`, `evacActive`, and
  // `cardTableBias` in registers) while strictly ordering against every GC
  // safepoint poll and call.
  private lazy val pinRefRegType =
    types.function(types.ptr, ir.TypeIds(types.ptr), varargs = false)
  private lazy val pinRefRegAsm: ir.Value =
    ir.Value.const(
      constants.inlineAsm(
        pinRefRegType,
        "",
        "=r,0",
        sideEffect = true
      )
    )
  private lazy val pinRefRegAttrs: ir.AttributeListId =
    if (meta.config.emitTextualIR) ir.AttributeListId.Empty
    else {
      val attrs = moduleBuilder.attributes
      attrs.list(fn =
        attrs.set(
          ir.Attribute.Enum(ir.AttributeKind.InaccessibleMemOnly),
          ir.Attribute.Enum(ir.AttributeKind.NoUnwind)
        )
      )
    }

  private lazy val pinRefRegNonNullAttrs: ir.AttributeListId = {
    val attrs = moduleBuilder.attributes
    val fnAttrs =
      if (meta.config.emitTextualIR) ir.AttributeSetId.Empty
      else
        attrs.set(
          ir.Attribute.Enum(ir.AttributeKind.InaccessibleMemOnly),
          ir.Attribute.Enum(ir.AttributeKind.NoUnwind)
        )
    attrs.list(
      fn = fnAttrs,
      ret = attrs.set(ir.Attribute.Enum(ir.AttributeKind.NonNull))
    )
  }

  private def isVoidSlowPathSymbol(mn: String): Boolean =
    mn == "scalanative_GC_helix_satb_barrier" ||
      mn == "scalanative_GC_helix_satb_fast" ||
      mn == "scalanative_GC_helix_satb_barrier_wide" ||
      mn == "scalanative_GC_helix_satb_wide_fast" ||
      mn == "scalanative_GC_helix_card_fast" ||
      mn == "scalanative_GC_helix_store_ref_compressed_cold" ||
      mn == "scalanative_GC_helix_pin" ||
      mn == "scalanative_GC_helix_register_raw_ptr_owner" ||
      mn == "scalanative_GC_helix_yield_slow"

  /** The read barrier of a loaded reference, called as `(ref, slot)`. */
  def isLoadBarrierSymbol(mn: String): Boolean =
    mn == "scalanative_GC_helix_load_barrier" ||
      mn == "scalanative_GC_helix_load_barrier_fast" ||
      mn == "scalanative_GC_helix_load_barrier_wide" ||
      mn == "scalanative_GC_helix_load_barrier_wide_fast"

  private def isLvbSlowPathSymbol(mn: String): Boolean =
    isLoadBarrierSymbol(mn) ||
      // Reads the slot, so it is no `isLoadBarrierSymbol`
      mn == "scalanative_GC_helix_load_ref_compressed_cold" ||
      mn == "scalanative_GC_helix_weak_ref_get" ||
      mn == "scalanative_GC_helix_weak_ref_refers_to"

  def isPureReadNoneSymbol(mn: String): Boolean =
    HelixBarriers.AtomicMemoryOrderExterns.contains(mn)

  def isColdSlowPathSymbol(mn: String): Boolean =
    isVoidSlowPathSymbol(mn) || isLvbSlowPathSymbol(mn) ||
      mn == "scalanative_GC_helix_compress_offheap" ||
      mn == "scalanative_GC_helix_decompress_offheap" ||
      mn == "scalanative_GC_helix_pin_raw_ptr"

  // Non-allocating Helix runtime barrier, pinning, atomic, and identity-hash
  // helpers never unwind Scala/C++ exceptions. Marking them `nounwind` lets
  // LLVM downgrade `invoke` to plain `call` inside exception-heavy frames and
  // prune dead unwind landing pads; `willreturn` is additionally added strictly
  // to helpers that cannot call `abort()`/`exit()`. `nosync` and `readnone`
  // are intentionally omitted because these helpers interact with concurrent GC
  // metadata or C11 atomics.
  def isNoUnwindSymbol(mn: String): Boolean =
    useBarriers && (
      isColdSlowPathSymbol(mn) ||
      mn == "scalanative_GC_helix_atomic_cas_intptr" ||
      mn == "scalanative_GC_helix_atomic_load_ref" ||
      mn == "scalanative_GC_helix_atomic_store_ref" ||
      mn == "scalanative_GC_helix_atomic_exchange_ref" ||
      mn == "scalanative_GC_helix_atomic_cas_ref" ||
      mn == "scalanative_GC_helix_identity_hash_code" ||
      mn == "scalanative_GC_helix_interior_identity_hash_code" ||
      mn == "scalanative_GC_helix_clone_barrier" ||
      mn == "scalanative_GC_helix_arraycopy_refs"
    )

  def isWillReturnSymbol(mn: String): Boolean =
    isNoUnwindSymbol(mn) &&
      mn != "scalanative_GC_helix_register_raw_ptr_owner" &&
      mn != "scalanative_GC_helix_yield_slow"

  def callingConvForSymbol(mn: String): ir.CallingConv =
    if ((isVoidSlowPathSymbol(mn) && voidBarrierPreservesMost) ||
        (isLvbSlowPathSymbol(mn) && lvbBarrierPreservesMost) ||
        (loadBarrierKeepsRegisters &&
        (mn == "scalanative_GC_helix_load_barrier" ||
        mn == "scalanative_GC_helix_load_barrier_wide")))
      ir.CallingConv.PreserveMost
    else ir.CallingConv.C

  /** True on native ELF targets where `thread_local(localexec)` is valid in a
   *  main executable (`BuildTarget.Application`), avoiding GOT /
   *  `__tls_get_addr` overhead for inline TLAB reads across Clang versions.
   *  Excludes Mach-O (Apple), COFF (Windows), Android (`emulated-tls`), and
   *  non-ELF / embedded targets.
   */
  def usesLocalExecTls: Boolean = {
    val triple = meta.buildConfig.compilerConfig.configuredOrDetectedTriple
    import build.TargetTriple.{Env, OS}
    triple.os match {
      case OS.Linux => triple.env != Env.Android
      case OS.FreeBSD | OS.OpenBSD | OS.NetBSD | OS.DragonFly => true
      case _                                                  => false
    }
  }

  // Inline branch-poll safepoint symbols are always defined by the Helix
  // runtime linked into the same image (nativelib C is compiled with
  // `-fvisibility=hidden` and the C declarations carry `HELIX_INTERNAL`).
  // Declaring them `hidden` (implicitly `dso_local`) lets every poll site load
  // the action word PC-relative in one instruction (`movl sym(%rip)` on
  // x86_64, `adrp`+`ldr` on AArch64, GOTOFF on i386) instead of first loading
  // its address from the GOT, and calls the cold slow path without a PLT stub
  // in shared-library builds. COFF ignores the visibility (already direct).
  private lazy val allocAlignment: Long =
    CompressedReferences
      .shiftFor(meta.config)
      .map(s => math.max(8L, 1L << s))
      .getOrElse(8L)
  private val objectHeaderBytes: Int = meta.layouts.ObjectHeader.size.toInt
  private val arrayHeaderBytes: Int = meta.layouts.ArrayHeader.size.toInt
  private val allocReturnAttrCache: ir.LongIntMap =
    if (useBarriers) new ir.LongIntMap(16) else null

  /** Returns `noalias`, `nonnull`, `align(HELIX_ALLOC_ALIGNMENT)`, and
   *  `dereferenceable(bytes)` return attributes for Helix runtime allocator
   *  declarations and call sites (`ir.AttributeSetId.Empty` if `mn` is not a
   *  fresh heap allocator). Allows LLVM BasicAA to keep caller object fields
   *  and `@scalanative_GC_helix_state` in registers across initializing stores
   *  into newly allocated objects and arrays.
   */
  def allocatorReturnAttrs(
      mn: String,
      minTypedBytes: Long
  ): ir.AttributeSetId = {
    if (!useBarriers) return ir.AttributeSetId.Empty
    val symMin = HelixBarriers.allocatorMinDereferenceableBytes(
      mn,
      objectHeaderBytes,
      arrayHeaderBytes
    )
    if (symMin <= 0) ir.AttributeSetId.Empty
    else {
      val derefBytes =
        math.max(allocAlignment, math.max(symMin.toLong, minTypedBytes))
      val known = allocReturnAttrCache.get(derefBytes)
      if (known >= 0) ir.AttributeSetId(known)
      else {
        val set = moduleBuilder.attributes.set(
          ir.Attribute.Enum(ir.AttributeKind.NoAlias),
          ir.Attribute.Enum(ir.AttributeKind.NonNull),
          ir.Attribute.IntAttr(ir.AttributeKind.Align, allocAlignment),
          ir.Attribute.IntAttr(ir.AttributeKind.Dereferenceable, derefBytes)
        )
        allocReturnAttrCache(derefBytes) = set.raw
        set
      }
    }
  }

  // Helix runtime C sources are linked directly into the same binary/image
  // (nativelib C compiles with `-fvisibility=hidden` and matching runtime
  // symbols carry `HELIX_INTERNAL`), so hidden visibility lets LLVM emit direct
  // PC-relative accesses without GOT/PLT stubs.
  def isImageLocalRuntimeSymbol(mn: String): Boolean =
    useBarriers && (
      mn.startsWith("scalanative_GC_helix_") ||
      mn == "scalanative_GC_alloc_small" ||
      mn == "scalanative_GC_alloc" ||
      mn == "scalanative_GC_alloc_large" ||
      mn == "scalanative_GC_alloc_array" ||
      mn == "helixCurrentTlab_storage"
    )

  def gcPollAsmConstraints: String =
    if (useBarriers) "r,~{x16},~{memory}" else "r,~{x16}"

  def recordFunctionInst(inst: nir.Inst): Unit = {
    if (!useBarriers) return
    inst match {
      case nir.Inst.Let(
            n,
            nir.Op.Elem(
              _,
              nir.Val.Global(g, _),
              Seq(_, nir.Val.Int(fieldIdx))
            ),
            _
          ) if g == Lower.GCHelixStateName =>
        if (fieldIdx == 0 || fieldIdx == 1 || fieldIdx == 2)
          flagPtrIds(n.id) = 1
        // Fields 3..8 (regionShift, heapBase, heapSize, heapDecodeBase,
        // staticDecodeBase, csetTable) are startup-immutable. Fields 9..10
        // (cardTable, cardTableBias) are STW-swapped by the double card table
        // and MUST NOT be marked `!invariant.load` across safepoints.
        else if (fieldIdx >= 3 && fieldIdx <= 8) {
          invariantPtrIds(n.id) = 1
          if (fieldIdx == 8) csetTableFieldPtrIds(n.id) = 1
        }
      case nir.Inst.Let(
            n,
            nir.Op.Load(nir.Type.Ptr, nir.Val.Local(ptrId, _), _, _, _),
            _
          ) if csetTableFieldPtrIds.get(ptrId.id) != ir.LongIntMap.Absent =>
        csetTablePtrIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Elem(nir.Type.Byte, nir.Val.Local(tblId, _), Seq(_)),
            _
          ) if csetTablePtrIds.get(tblId.id) != ir.LongIntMap.Absent =>
        flagPtrIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Elem(
              elemTy,
              arr,
              Seq(nir.Val.Int(0), nir.Val.Int(fieldIdx))
            ),
            _
          )
          if invariantArrayLength &&
            elemTy == arrayHeaderLayout &&
            fieldIdx == arrayLengthIdx &&
            HelixLLVMCodeGen.isArrayTyped(arr.ty) =>
        // Match `Lower.genArraylengthOp` 1:1 (`ArrayHeader.layout` +
        // `ArrayHeader.LengthIdx` + statically array-typed base) so a 2-index
        // `Array.layout` GEP at `ValuesIdx == 1` under 64-bit compact headers
        // or a structurally similar user class can never be misclassified.
        invariantPtrIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Load(nir.Type.Byte, nir.Val.Local(ptrId, _), _, _, _),
            _
          ) if flagPtrIds.get(ptrId.id) != ir.LongIntMap.Absent =>
        flagLoadIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Bin(
              nir.Bin.Or,
              nir.Type.Byte,
              nir.Val.Local(lhs, _),
              nir.Val.Local(rhs, _)
            ),
            _
          )
          if flagLoadIds.get(lhs.id) != ir.LongIntMap.Absent &&
            flagLoadIds.get(rhs.id) != ir.LongIntMap.Absent =>
        flagLoadIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Load(nir.Type.Int, nir.Val.Global(g, _), _, _, _),
            _
          ) if g == Lower.GCHelixStateName =>
        flagLoadIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Bin(
              nir.Bin.And,
              nir.Type.Int,
              nir.Val.Local(lhs, _),
              _
            ),
            _
          ) if flagLoadIds.get(lhs.id) != ir.LongIntMap.Absent =>
        flagLoadIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Comp(
              nir.Comp.Ine,
              nir.Type.Byte,
              nir.Val.Local(src, _),
              nir.Val.Byte(0)
            ),
            _
          ) if flagLoadIds.get(src.id) != ir.LongIntMap.Absent =>
        unlikelyCondIds(n.id) = 1
      case nir.Inst.Let(
            n,
            nir.Op.Comp(
              nir.Comp.Ine,
              nir.Type.Int,
              nir.Val.Local(src, _),
              nir.Val.Int(0)
            ),
            _
          ) if flagLoadIds.get(src.id) != ir.LongIntMap.Absent =>
        unlikelyCondIds(n.id) = 1
      case _ => ()
    }
  }

  def recordFunctionCFG(cfg: nir.ControlFlow.Graph): Unit = {
    if (!useBarriers) return
    val useInlineMods = meta.usesInlineModuleLoads
    // Propagate `unlikelyCondIds` through `Bool` block parameters (e.g.
    // `cachedIsEvac` PHI merged across an inline `Op.Module` load) so
    // downstream `evacActive != 0` branches keep `!prof (1, 2000)`.
    var phiChanged = true
    while (phiChanged) {
      phiChanged = false
      cfg.all.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val param = blk.params(pIdx)
            if (param.ty == nir.Type.Bool &&
                unlikelyCondIds.get(param.id.id) == ir.LongIntMap.Absent) {
              var hasNormal = false
              var allUnlikely = true
              blk.inEdges.foreach { e =>
                if (!e.next.isInstanceOf[nir.Next.Unwind]) {
                  hasNormal = true
                  e.next match {
                    case nir.Next.Label(_, args) if pIdx < args.size =>
                      args(pIdx) match {
                        case nir.Val.Local(aid, _)
                            if unlikelyCondIds.get(
                              aid.id
                            ) != ir.LongIntMap.Absent =>
                          ()
                        case _ => allUnlikely = false
                      }
                    case _ => allUnlikely = false
                  }
                }
              }
              if (hasNormal && allUnlikely) {
                unlikelyCondIds(param.id.id) = 1
                phiChanged = true
              }
            }
            pIdx += 1
          }
        }
      }
    }
    val work =
      new scala.collection.mutable.ArrayBuffer[nir.ControlFlow.Block](16)
    cfg.all.foreach { blk =>
      val insts = blk.insts
      if (insts.nonEmpty) {
        val last = insts.last
        last match {
          case nir.Inst.If(nir.Val.Local(cId, _), _, _)
              if unlikelyCondIds.get(cId.id) != ir.LongIntMap.Absent =>
            evacBranchBlockIds(blk.id.id) = 1
          case _ => ()
        }
        val isSeedCold = (last match {
          case _: nir.Inst.Throw | _: nir.Inst.Unreachable => true
          case _                                           => false
        }) || insts.exists {
          case nir.Inst.Let(_, nir.Op.Call(ty, ptr, _), _) =>
            ty.ret == nir.Type.Nothing || (ptr match {
              case nir.Val.Global(m: nir.Global.Member, _) =>
                (useInlineMods && m.sig == HelixLLVMCodeGen.ModuleLoadSig) ||
                  HelixColdOutliner.isColdOutlinedName(m)
              case _ => false
            })
          case _ => false
        }
        if (isSeedCold) {
          coldBlockIds(blk.id.id) = 1
          work += blk
        }
      }
    }
    var wi = 0
    while (wi < work.length) {
      val blk = work(wi)
      wi += 1
      blk.inEdges.foreach { edge =>
        if (!edge.next.isInstanceOf[nir.Next.Unwind]) {
          val pred = edge.from
          if (coldBlockIds.get(pred.id.id) == ir.LongIntMap.Absent) {
            var hasNormal = false
            var allCold = true
            pred.outEdges.foreach { oe =>
              if (!oe.next.isInstanceOf[nir.Next.Unwind]) {
                hasNormal = true
                if (coldBlockIds.get(oe.to.id.id) == ir.LongIntMap.Absent) {
                  allCold = false
                }
              }
            }
            if (hasNormal && allCold) {
              coldBlockIds(pred.id.id) = 1
              work += pred
            }
          }
        }
      }
    }
  }

  def clearFunction(): Unit = {
    if (!useBarriers) return
    flagPtrIds.clear()
    invariantPtrIds.clear()
    flagLoadIds.clear()
    csetTableFieldPtrIds.clear()
    csetTablePtrIds.clear()
    unlikelyCondIds.clear()
    coldBlockIds.clear()
    evacBranchBlockIds.clear()
  }

  def attachUnlikelyBranchWeights(fb: ir.FunctionBuilder): Unit = {
    if (!useBarriers) return
    if (unlikelyBranchWeightsNode.isNone) {
      unlikelyBranchWeightsNode = moduleBuilder.metadata.tuple(
        moduleBuilder.metadata.str("branch_weights"),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, 1L))
        ),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, 2000L))
        )
      )
    }
    fb.attach(ir.MetadataKind.Prof, unlikelyBranchWeightsNode)
  }

  private def attachLikelyBranchWeights(fb: ir.FunctionBuilder): Unit = {
    if (likelyBranchWeightsNode.isNone) {
      likelyBranchWeightsNode = moduleBuilder.metadata.tuple(
        moduleBuilder.metadata.str("branch_weights"),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, 2000L))
        ),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, 1L))
        )
      )
    }
    fb.attach(ir.MetadataKind.Prof, likelyBranchWeightsNode)
  }

  private def attachUnlikelyNullBranchWeights(fb: ir.FunctionBuilder): Unit = {
    if (unlikelyNullBranchWeightsNode.isNone) {
      unlikelyNullBranchWeightsNode = moduleBuilder.metadata.tuple(
        moduleBuilder.metadata.str("branch_weights"),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, 1L))
        ),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, 15L))
        )
      )
    }
    fb.attach(ir.MetadataKind.Prof, unlikelyNullBranchWeightsNode)
  }

  private def nextBlockId(next: nir.Next): Long = next match {
    case nir.Next.Label(id, _) => id.id
    case _                     => -1L
  }

  def attachBranchWeights(
      fb: ir.FunctionBuilder,
      cond: nir.Val,
      thenp: nir.Next,
      elsep: nir.Next
  ): Unit = {
    if (!useBarriers) return
    cond match {
      case nir.Val.Local(id, _)
          if unlikelyCondIds.get(id.id) != ir.LongIntMap.Absent =>
        attachUnlikelyBranchWeights(fb)
      case _ =>
        val thenId = nextBlockId(thenp)
        val elseId = nextBlockId(elsep)
        val thenCold =
          thenId >= 0L && coldBlockIds.get(thenId) != ir.LongIntMap.Absent
        val elseCold =
          elseId >= 0L && coldBlockIds.get(elseId) != ir.LongIntMap.Absent
        if (thenCold && !elseCold) {
          attachUnlikelyBranchWeights(fb)
        } else if (elseCold && !thenCold) {
          attachLikelyBranchWeights(fb)
        } else if (elseId >= 0L &&
            evacBranchBlockIds.get(elseId) != ir.LongIntMap.Absent &&
            (thenId < 0L ||
            evacBranchBlockIds.get(thenId) == ir.LongIntMap.Absent)) {
          // Pre-decode `enc == 0` guard feeding a `nonNullL` LVB diamond:
          // bias fallthrough toward `nonNullL -> doneL` so LLVM places the cold
          // `load_barrier` call out-of-line instead of inline in the hot body.
          attachUnlikelyNullBranchWeights(fb)
        }
    }
  }

  /** Whether `ptr` is a flag of the collector: it only changes at safepoints.
   */
  def isFlagPointer(ptr: nir.Val): Boolean = useBarriers && (ptr match {
    case nir.Val.Local(id, _) =>
      flagPtrIds.get(id.id) != ir.LongIntMap.Absent
    case nir.Val.Global(g, _) => g == Lower.GCHelixStateName
    case _                    => false
  })

  def attachInvariantLoad(fb: ir.FunctionBuilder, ptr: nir.Val): Unit = {
    if (!useBarriers) return
    ptr match {
      case nir.Val.Local(id, _)
          if invariantPtrIds.get(id.id) != ir.LongIntMap.Absent =>
        if (invariantLoadNode.isNone)
          invariantLoadNode = moduleBuilder.metadata.inlineTuple()
        fb.attach(ir.MetadataKind.InvariantLoad, invariantLoadNode)
      case _ => ()
    }
  }

  private lazy val yieldSlowFnTy: ir.TypeId =
    types.function(types.void, ir.TypeIds.empty, varargs = false)
  private lazy val yieldSlowCallConv: ir.CallingConv =
    callingConvForSymbol("scalanative_GC_helix_yield_slow")
  private lazy val i32ZeroConst: ir.Value =
    ir.Value.const(constants.int(types.i32, 0L))

  def emitInlineBranchYieldPoint(
      fb: ir.FunctionBuilder,
      safepointActionGlobal: ir.Value,
      yieldSlowGlobal: ir.Value,
      actLocal: ir.LocalId,
      hitLocal: ir.LocalId,
      slowBlock: ir.BlockId,
      contBlock: ir.BlockId
  ): Unit = {
    // Atomic monotonic + volatile: TSan-clean relaxed read AND optimizer-proof
    // (forbids LICM/GVN/LoopUnswitch from hoisting the poll out of pure loops).
    // The cold CFG edge through `scalanative_GC_helix_yield_slow` also models
    // STW memory clobbers for non-invariant state (`evacActive`, `cardTable`,
    // `cardTableBias`) while keeping `!invariant.load` fields cached.
    val act = fb.load(
      types.i32,
      safepointActionGlobal,
      actLocal,
      align = ir.Alignment(4),
      volatile = true,
      ordering = ir.AtomicOrdering.Monotonic
    )
    val hit = fb.icmp(ir.IntPredicate.Ne, act, i32ZeroConst, hitLocal)
    fb.condBr(hit, slowBlock, contBlock)
    attachUnlikelyBranchWeights(fb)
    fb.startBlock(slowBlock)
    fb.call(
      yieldSlowFnTy,
      yieldSlowGlobal,
      ir.Values.empty,
      callingConv = yieldSlowCallConv
    )
    fb.br(contBlock)
    fb.startBlock(contBlock)
  }

  // Must match kHelixMinRegionSizeHalf = (1ULL << 14) / 2 in HelixOptimizer.cpp
  private[llvm] val MaxNonPinnedAllocSize: Long = (1L << 14) / 2
  private val sizeSpecializedSmallAllocs: Set[nir.Global] =
    HelixBarriers.GCHelixAllocSmallNamesBySize.values.toSet
  private val RttiTypeSig: nir.Sig = nir.Sig.Generated("type").mangled

  // Strictly conservative subset of !HelixObject_IsIntrinsicPinned(rtti):
  // excludes BlobArray and every array class (no conservative-scan arrays).
  private[llvm] def isProvablyNonPinnedAlloc(cls: linker.Class): Boolean = {
    val name = cls.name
    if (name == nir.Rt.BlobArray.name) false
    else {
      val isArray = name != nir.Rt.GenericArray.name &&
        meta.isAt(cls, 1, nir.Rt.GenericArray.name)
      !isArray
    }
  }

  def attachNonPinnedAlloc(
      fb: ir.FunctionBuilder,
      call: nir.Op.Call
  ): Unit = {
    if (!useBarriers) return
    def attach(rttiName: nir.Global.Member): Unit =
      meta.analysis.infos.get(rttiName.owner) match {
        case Some(cls: linker.Class)
            if rttiName.sig == RttiTypeSig && isProvablyNonPinnedAlloc(cls) =>
          if (nonPinnedAllocNode.isNone)
            nonPinnedAllocNode = moduleBuilder.metadata.inlineTuple()
          fb.attach(ir.MetadataKind.HelixNonPinnedAlloc, nonPinnedAllocNode)
        case _ => ()
      }
    (call.ptr, call.args) match {
      case (
            nir.Val.Global(Lower.allocSmallName, _),
            Seq(
              nir.Val.Global(rttiName: nir.Global.Member, _),
              nir.Val.Size(size)
            )
          ) if size > 0L && size <= MaxNonPinnedAllocSize =>
        attach(rttiName)
      case (
            nir.Val.Global(name, _),
            Seq(nir.Val.Global(rttiName: nir.Global.Member, _))
          ) if sizeSpecializedSmallAllocs.contains(name) =>
        attach(rttiName)
      case _ => ()
    }
  }

  def emitYieldPointCompilerFence(fb: ir.FunctionBuilder): Unit = {
    if (useBarriers) {
      fb.call(gcCompilerFenceType, gcCompilerFenceAsm, ir.Values.empty)
    }
  }

  def emitPinRefReg(
      fb: ir.FunctionBuilder,
      ptr: ir.Value,
      res: ir.LocalId,
      nonNull: Boolean = false
  ): Unit = {
    fb.call(
      pinRefRegType,
      pinRefRegAsm,
      ir.Values(ptr),
      res,
      attrs =
        if (nonNull) pinRefRegNonNullAttrs
        else pinRefRegAttrs
    )
  }
}

private[scalanative] object HelixLLVMCodeGen {
  private[llvm] val ModuleLoadSig: nir.Sig = nir.Sig.Generated("load")

  /** `GC_HELIX_INVARIANT_ARRAY_LENGTH` is on unless set to `0` or `false`. */
  def invariantArrayLengthEnabled(env: String => Option[String]): Boolean =
    env("GC_HELIX_INVARIANT_ARRAY_LENGTH").map(_.trim) match {
      case Some(v) => !(v == "0" || v.equalsIgnoreCase("false"))
      case None    => true
    }

  /** Whether a value of this type is statically known to be an array. */
  def isArrayTyped(ty: nir.Type): Boolean = ty match {
    case _: nir.Type.Array => true
    case ref: nir.Type.Ref => nir.Type.isArray(ref)
    case _                 => false
  }
}
