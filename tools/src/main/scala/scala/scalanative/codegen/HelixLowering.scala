// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.linker._
import scalanative.nir.ControlFlow.{Block, Graph}

/** Per-method Helix GC safepoint-free forward-CFG dataflow tracker and barrier / atomic intrinsic emitter extracted from [[Lower]].
 *
 *  Not thread-safe: owned per [[Lower.Impl]] instance and reset across methods.
 */
private[scalanative] final class HelixLowering(
    meta: Metadata,
    programAnalysisProvider: () => HelixLoweringAnalysis,
    generateLocalVariables: Boolean
) {
  import HelixBarriers._
  import HelixLowering.StoreBarrierHints
  import HelixLoweringAnalysis._

  private implicit val implicitMeta: Metadata = meta
  private implicit val reachabilityAnalysis: ReachabilityAnalysis.Result =
    meta.analysis
  private val platform: PlatformInfo = meta.platform

  private lazy val programAnalysis: HelixLoweringAnalysis =
    programAnalysisProvider()

  private val compressedLowering =
    new HelixCompressedLowering(meta, () => programAnalysis)

  // Safepoint-free forward-CFG dataflow state for Helix AOT barrier elision
  // and coalescing:
  // - `freshYoungObjects`: small heap objects allocated since the last
  //   safepoint-capable op (reside in mutator Young TLAB >= TAMS, freshly
  //   zeroed -> elide SATB + Card write barriers even across if/else branches)
  // - `freshSatbFreeObjects`: any heap object/array (including dynamic length
  //   arrays) allocated since the last safepoint-capable op (>= TAMS, freshly
  //   zeroed -> elide SATB pre-write barrier)
  // - `cachedIsEvac` / `cachedIsMarking` / `cachedCardTableBias`: dominating
  //   SSA values valid until the next safepoint-capable op (bypasses LLVM's
  //   conservative i8 alias reloads across intervening ByteArray/card stores)
  // - `knownFinalFields`: dominating LVB-resolved values for Scala `final`
  //   non-volatile reference fields `(canonObj, fieldName) -> val`
  private val freshYoungObjects = mutable.Set.empty[nir.Local]
  private val stackallocAliases = mutable.Set.empty[nir.Local]

  def recordStackallocAlias(id: nir.Local): Unit =
    stackallocAliases += id
  // Over-approximate (MAY-be-stackalloc) provenance set: includes Stackalloc
  // plus non-Bitcast Conv (e.g. Inttoptr), raw Ptr loads/varloads/calls, and
  // interior pointers. Used strictly to disable encode-pin elision (never to
  // elide write barriers, which requires the strict MUST-stackalloc set above).
  private val mayBeStackallocAliases = mutable.Set.empty[nir.Local]
  private val freshSatbFreeObjects = mutable.Set.empty[nir.Local]
  // Non-module direct `java.lang.Object`-subclass constructor receiver (`this`):
  // all reference fields of `this` are zero-initialized on entry, so field
  // stores to `this` prior to the first safepoint, call, or escape of `this`
  // overwrite `null` (or a value never visible at Mark-Start) and safely elide
  // the Yuasa-SATB pre-write barrier while preserving post-write card marks.
  private var ctorFreshThisId: Option[nir.Local] = None
  private var ctorFreshThisActive: Boolean = false
  // Non-escaping locally allocated objects (`Op.Classalloc`) and zero-initialized
  // arrays (`Op.Arrayalloc`, excluding `ArrayValue`) mapped to the set of fields /
  // constant indices already written along any path. Unwritten slots are guaranteed
  // `null` even across safepoints (Yuasa SATB of `null` is a no-op; post-write
  // card marks are still emitted after any safepoint).
  private val freshUnescapedObjs =
    mutable.Map.empty[nir.Local, Set[nir.Global.Member]]
  private val freshUnescapedArrs =
    mutable.Map.empty[nir.Local, Set[Int]]
  private val safepointFreeLoadedRefs = mutable.Set.empty[nir.Local]
  private val safepointFreeDirectRefPtrs = mutable.Set.empty[nir.Local]
  private val rawPtrLoadSlots = mutable.Map.empty[nir.Local, nir.Val]
  private var cachedIsEvac: Option[nir.Val] = None
  private var pendingInlineModuleEvac: Option[nir.Val] = None
  private var cachedIsMarking: Option[nir.Val] = None
  private var cachedCardTableBias: Option[nir.Val] = None
  private val knownFinalFields =
    mutable.Map.empty[(nir.Local, nir.Global.Member), nir.Val]
  private val knownMutableFields =
    mutable.Map.empty[(nir.Local, nir.Global.Member), nir.Val]
  private val methodFieldAddrTaken = mutable.Set.empty[nir.Global.Member]
  private val localAliases = mutable.Map.empty[nir.Local, nir.Local]
  private val atomicMemoryOrders = mutable.Map.empty[nir.Local, nir.MemoryOrder]
  private val fieldPtrLocals = mutable.Set.empty[nir.Local]
  private val blockOutState = mutable.Map.empty[Block, HelixBlockState]
  private val safepointFreeLoopHeaders =
    mutable.Map.empty[Block, (Set[Block], Boolean)]
  private val loopMemberBlocks = mutable.Set.empty[nir.Local]
  private val cycleBackedges = mutable.Set.empty[(nir.Local, nir.Local)]
  private var currentBlockId: nir.Local = nir.Local(-1)
  private var currentBlockReachable: Boolean = false
  private val moduleSlotLocals = mutable.Set.empty[nir.Local]
  private val nullCheckOnlyLocals = mutable.Set.empty[nir.Local]
  private val nullComparedLocals = mutable.Set.empty[nir.Local]
  private val sameBlockDerefLocals = mutable.Set.empty[nir.Local]
  private val hoistEvacForNullCheckLocals = mutable.Set.empty[nir.Local]
  private val coldBarrierBlocks = mutable.Set.empty[nir.Local]
  private val sameBlockSafepointFreeLocals = mutable.Set.empty[nir.Local]
  private val blockTerminatorIdx = mutable.Map.empty[Block, Int]
  private val pendingFieldPhiTermArgs =
    mutable.LongMap.empty[mutable.Map[nir.Local, mutable.ArrayBuffer[nir.Val]]]
  private val ptrtointRefLocals = mutable.Set.empty[nir.Local]
  private val precomputedStackLocals = mutable.Set.empty[nir.Local]
  private val externEscapingStackLocals = mutable.Set.empty[nir.Local]
  private var escapingObjectAddresses: collection.Set[nir.Local] = Set.empty
  private val rawPtrBaseObj = mutable.Map.empty[nir.Local, nir.Val]
  private val wideRefSlotPtrs = mutable.Set.empty[nir.Local]
  private val knownConstArrayLengths = mutable.LongMap.empty[Int]
  private var loopVersioningResult: HelixLoopVersioning.Result =
    HelixLoopVersioning.Result.unchanged(Nil)
  private var inMustNotEvacFastBlock: Boolean = false
  private var inMustNotMarkingFastBlock: Boolean = false
  private val compressedRawEncByLoadId = mutable.Map.empty[nir.Local, nir.Val]

  private def isPointerSizedIntType(ty: nir.Type): Boolean = ty match {
    case nir.Type.Size => true
    case nir.Type.Long => !platform.is32Bit
    case nir.Type.Int  => platform.is32Bit
    case _             => false
  }

  private def clearCachedBarriers(): Unit = {
    cachedIsEvac = None
    cachedIsMarking = None
    cachedCardTableBias = None
  }

  def clearSafepointState(): Unit = {
    freshYoungObjects.clear()
    freshSatbFreeObjects.clear()
    ctorFreshThisActive = false
    safepointFreeLoadedRefs.clear()
    safepointFreeDirectRefPtrs.clear()
    rawPtrLoadSlots.clear()
    clearCachedBarriers()
    pendingInlineModuleEvac = None
    knownFinalFields.clear()
    knownMutableFields.clear()
  }

  private def killUnescaped(v: nir.Val): Unit = {
    if (freshUnescapedObjs.nonEmpty || freshUnescapedArrs.nonEmpty) {
      canonLocal(v).foreach { id =>
        freshUnescapedObjs.remove(id)
        freshUnescapedArrs.remove(id)
      }
    }
  }

  private def killUnescapedNextArgs(next: nir.Next): Unit = next match {
    case nir.Next.Label(_, args)     => args.foreach(killUnescaped)
    case nir.Next.Case(_, inner)     => killUnescapedNextArgs(inner)
    case nir.Next.Unwind(exc, inner) =>
      killUnescaped(exc)
      killUnescapedNextArgs(inner)
    case nir.Next.None => ()
  }

  def resetMethodState(): Unit = {
    ctorFreshThisId = None
    clearSafepointState()
    freshUnescapedObjs.clear()
    freshUnescapedArrs.clear()
    methodFieldAddrTaken.clear()
    stackallocAliases.clear()
    mayBeStackallocAliases.clear()
    localAliases.clear()
    atomicMemoryOrders.clear()
    fieldPtrLocals.clear()
    blockOutState.clear()
    safepointFreeLoopHeaders.clear()
    loopMemberBlocks.clear()
    cycleBackedges.clear()
    currentBlockId = nir.Local(-1)
    currentBlockReachable = false
    moduleSlotLocals.clear()
    nullCheckOnlyLocals.clear()
    nullComparedLocals.clear()
    sameBlockDerefLocals.clear()
    hoistEvacForNullCheckLocals.clear()
    coldBarrierBlocks.clear()
    sameBlockSafepointFreeLocals.clear()
    blockTerminatorIdx.clear()
    pendingFieldPhiTermArgs.clear()
    ptrtointRefLocals.clear()
    precomputedStackLocals.clear()
    externEscapingStackLocals.clear()
    escapingObjectAddresses = Set.empty
    rawPtrBaseObj.clear()
    wideRefSlotPtrs.clear()
    knownConstArrayLengths.clear()
    loopVersioningResult = HelixLoopVersioning.Result.unchanged(Nil)
    inMustNotEvacFastBlock = false
    inMustNotMarkingFastBlock = false
    compressedRawEncByLoadId.clear()
  }

  def configureLoopVersioning(res: HelixLoopVersioning.Result): Unit = {
    loopVersioningResult = res
    inMustNotEvacFastBlock = false
    inMustNotMarkingFastBlock = false
    compressedRawEncByLoadId.clear()
  }

  def setLoopFastBlockGates(
      mustNotEvac: Boolean,
      mustNotMarking: Boolean
  ): Unit = {
    inMustNotEvacFastBlock = mustNotEvac
    inMustNotMarkingFastBlock = mustNotMarking
  }

  def hasDebugLocalName(defn: nir.Defn.Define, id: nir.Local): Boolean =
    generateLocalVariables && defn.debugInfo.localNames.contains(id)

  def isFastRceArrayLoad(id: nir.Local): Boolean =
    platform.useHelixGCBarriers && loopVersioningResult.fastRceArrayLoads.contains(id)

  def isFastRceArrayStore(id: nir.Local): Boolean =
    platform.useHelixGCBarriers && loopVersioningResult.fastRceArrayStores.contains(id)

  def isSafepointFreeLoopIs(op: nir.Op): Boolean =
    op.isInstanceOf[nir.Op.Is] && isSafepointFreeIsOrAs(op)

  def isSafepointFreeLoopAs(op: nir.Op): Boolean =
    op.isInstanceOf[nir.Op.As] && isSafepointFreeIsOrAs(op)

  def isSafepointFreeLoopUnbox(op: nir.Op.Unbox): Boolean =
    (op.ty, op.obj.ty) match {
      case (boxed: nir.Type.Ref, ref: nir.Type.RefKind) if ref.className == boxed.name && !isBoxedPtrType(boxed) =>
        meta.analysis.infos.get(boxed.name).exists(_.isInstanceOf[Class])
      case _ =>
        false
    }

  def isConstantModule(name: nir.Global.Top): Boolean =
    meta.analysis.infos.get(name).exists {
      case cls: Class => cls.isConstantModule
      case _          => false
    }

  def isReadOnlyIntrinsicForPinElision(callee: nir.Global.Member): Boolean =
    isReadOnlySafepointFreeIntrinsic(callee)

  def isReadOnlyLoopCall(callee: nir.Global.Member): Boolean =
    programAnalysis.isReadOnlySafepointFreeCallee(callee)

  def isReadOnlyNonAcquireLoopCall(callee: nir.Global.Member): Boolean =
    programAnalysis.isReadOnlyNonAcquireSafepointFreeCallee(callee)

  def isFieldVolatileOrFinal(fieldName: nir.Global.Member): (Boolean, Boolean) =
    fieldName match {
      case FieldRef(_, field) => (field.attrs.isVolatile, field.attrs.isFinal)
      case _                  => (true, false)
    }

  def isLoopSafepointFreeCall(
      callee: nir.Global.Member,
      args: Seq[nir.Val]
  ): Boolean = {
    if (allocCallFreshness(callee, args)._1 ||
        programAnalysis.freshSatbFreeReturnMethods.contains(callee)) {
      false
    } else if (!callee.sig.isExtern) {
      callee.sig != Lower.ObjectRttiName.sig &&
      callee.sig != Lower.ObjectHasRttiName.sig &&
      programAnalysis.safepointFreeMethods.contains(callee)
    } else {
      isReadOnlySafepointFreeIntrinsic(callee)
    }
  }

  def wouldEmitLvbForLoopLoad(ty: nir.Type): Boolean =
    platform.useHelixGCBarriers &&
      isHelixReferenceType(ty) &&
      !programAnalysis.isImmortalOrOffHeapType(ty)

  def wouldRequireMarkingZeroForLoopStore(ty: nir.Type): Boolean =
    platform.useHelixGCBarriers &&
      ((isHelixReferenceType(ty) && !programAnalysis.isOffHeapOnlyType(ty)) ||
      ty == nir.Type.Ptr)

  def canDirectCompareCompressedSlot(ty: nir.Type): Boolean =
    platform.useHelixGCBarriers &&
      meta.usesCompressedRefs &&
      !programAnalysis.hasOffHeapDynamicObjects &&
      CompressedReferences.isCompressedFieldType(ty) &&
      !programAnalysis.isImmortalOrOffHeapType(ty) &&
      !isBoxedPtrType(ty)

  def isDirectCompressedFieldSlot(
      defnName: nir.Global,
      objVal: nir.Val,
      fieldName: nir.Global.Member,
      ty: nir.Type
  ): Boolean =
    canDirectCompareCompressedSlot(ty) &&
      !isModuleSlotPtr(objVal, defnName) &&
      (fieldName match {
        case FieldRef(cls: Class, _) =>
          !meta.usesWideRefFields(cls.name)
        case _ =>
          false
      })

  def emitFastSetupPreEncodesIfAny(
      buf: nir.InstructionBuilder,
      blockId: nir.Local,
      lowerVal: nir.Val => nir.Val
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    if (loopVersioningResult.fastSetupPreloadCardBiasBlocks.contains(blockId) &&
        cachedCardTableBias.isEmpty) {
      val b = buf.load(
        nir.Type.Ptr,
        genHelixStateFieldPtr(buf, GCHelixStateCardTableBiasIdx, nir.Next.None),
        nir.Next.None
      )
      cachedCardTableBias = Some(b)
    }
    loopVersioningResult.fastSetupPreEncodes.get(blockId).foreach { specs =>
      specs.foreach { spec =>
        val loweredTarget = lowerVal(spec.targetVal)
        val encoded = compressedLowering.genEncodeCompressedRef(
          buf,
          spec.targetVal,
          loweredTarget,
          spec.slotTy,
          nir.Next.None,
          needsPin = true
        )
        buf.let(spec.encodedId, nir.Op.Copy(encoded), nir.Next.None)
      }
    }
  }

  def emitFastSunkDecodesIfAny(
      buf: nir.InstructionBuilder,
      blockId: nir.Local,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Seq[nir.Val.Local] = {
    loopVersioningResult.fastSunkDecodes.get(blockId) match {
      case None =>
        Nil
      case Some(specs) =>
        val nonNullLocals = mutable.ArrayBuffer.empty[nir.Val.Local]
        specs.foreach { spec =>
          val decoded = compressedLowering.genDecodeCompressedRef(
            buf,
            nir.Val.Local(spec.rawEncId, nir.Type.Int),
            spec.slotTy,
            nir.Next.None,
            knownNonNull = spec.knownNonNull,
            needsPin = spec.needsPin
          )
          buf.let(
            spec.loadId,
            copyOrNamedValue(spec.loadId, spec.slotTy, decoded),
            nir.Next.None
          )
          if (spec.recordSafeHeapLoad && platform.useHelixGCBarriers &&
              isHelixReferenceType(spec.slotTy) &&
              !nullCheckOnlyLocals.contains(spec.loadId)) {
            safepointFreeLoadedRefs += spec.loadId
          }
          if (spec.knownNonNull) {
            nonNullLocals += nir.Val.Local(spec.loadId, spec.slotTy)
          }
        }
        nonNullLocals.toSeq
    }
  }

  def currentCachedIsEvac: Option[nir.Val] = cachedIsEvac

  def genFreshIsEvac(buf: nir.InstructionBuilder, unwind: nir.Next)(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val = {
    val evacPtr = genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, unwind)
    val evac = buf.load(nir.Type.Byte, evacPtr, unwind)
    buf.comp(nir.Comp.Ine, nir.Type.Byte, evac, nir.Val.Byte(0), unwind)
  }

  def recordInlineModulePreservedEvac(mergedEvac: nir.Val): Unit = {
    clearSafepointState()
    cachedIsEvac = Some(mergedEvac)
    pendingInlineModuleEvac = Some(mergedEvac)
  }

  def getOrLoadLoopEvacGateCond(buf: nir.InstructionBuilder)(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val =
    cachedIsEvac.getOrElse {
      val evacPtr =
        genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, nir.Next.None)
      val evac = buf.load(nir.Type.Byte, evacPtr, nir.Next.None)
      val cond = buf.comp(
        nir.Comp.Ine,
        nir.Type.Byte,
        evac,
        nir.Val.Byte(0),
        nir.Next.None
      )
      cachedIsEvac = Some(cond)
      cond
    }

  def getOrLoadLoopEvacAndMarkingGateCond(buf: nir.InstructionBuilder)(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val = {
    val isKnownLittleEndian =
      meta.buildConfig.compilerConfig.configuredOrDetectedTriple.arch match {
        case build.TargetTriple.Arch.aarch64 | build.TargetTriple.Arch.x86_64 =>
          true
        case _ =>
          false
      }
    if (isKnownLittleEndian) {
      val packed = buf.load(nir.Type.Int, GCHelixState, nir.Next.None)
      val masked =
        buf.bin(nir.Bin.And, nir.Type.Int, packed, nir.Val.Int(0x0000ffff), nir.Next.None)
      buf.comp(nir.Comp.Ine, nir.Type.Int, masked, nir.Val.Int(0), nir.Next.None)
    } else {
      val evac = buf.load(
        nir.Type.Byte,
        genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, nir.Next.None),
        nir.Next.None
      )
      val marking = buf.load(
        nir.Type.Byte,
        genHelixStateFieldPtr(buf, GCHelixStateMarkingIdx, nir.Next.None),
        nir.Next.None
      )
      val both = buf.bin(nir.Bin.Or, nir.Type.Byte, evac, marking, nir.Next.None)
      buf.comp(nir.Comp.Ine, nir.Type.Byte, both, nir.Val.Byte(0), nir.Next.None)
    }
  }

  def tryGenFastPreEncodedComp(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      unwind: => nir.Next
  )(implicit
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean =
    loopVersioningResult.fastPreEncodedComparisons.get(n) match {
      case Some(spec) =>
        val lhsOpt =
          loopVersioningResult.fastCompressedRawEncLoads
            .get(spec.fastLoadId)
            .map(nir.Val.Local(_, nir.Type.Int))
            .orElse(compressedRawEncByLoadId.get(spec.fastLoadId))
        val rhsOpt =
          if (spec.rhsIsZeroConst) Some(nir.Val.Int(0))
          else if (spec.rhsIsFastLoad)
            loopVersioningResult.fastCompressedRawEncLoads
              .get(spec.encodedId)
              .map(nir.Val.Local(_, nir.Type.Int))
              .orElse(compressedRawEncByLoadId.get(spec.encodedId))
          else Some(nir.Val.Local(spec.encodedId, nir.Type.Int))
        (lhsOpt, rhsOpt) match {
          case (Some(lhsEnc), Some(rhsEnc)) =>
            buf.let(
              n,
              nir.Op.Comp(
                spec.comp,
                nir.Type.Int,
                lhsEnc,
                rhsEnc
              ),
              unwind
            )
            true
          case _ => false
        }
      case None => false
    }

  def markCurrentBlockReachable(reachable: Boolean): Unit =
    currentBlockReachable = reachable

  /** True iff `(from -> target)` participates in an actual directed CFG cycle (`from` is reachable from `target` following all CFG edges including unwind
   *  edges). Distinguishes real loop backedges from non-RPO straight-line jumps to earlier-ordered blocks.
   */
  def isCycleBackedge(from: nir.Local, target: nir.Local): Boolean =
    cycleBackedges.contains((from, target))

  def registerStackallocAlias(id: nir.Local): Unit =
    if (platform.useHelixGCBarriers) {
      stackallocAliases += id
      mayBeStackallocAliases += id
    }

  def knownConstArrayLengthOf(v: nir.Val): Option[Int] =
    if (!platform.useHelixGCBarriers) None
    else canonLocal(v).flatMap(loc => knownConstArrayLengths.get(loc.id))

  def onInlineSmallArrayAlloc(n: nir.Local): Unit =
    if (platform.useHelixGCBarriers) {
      clearSafepointState()
      freshSatbFreeObjects += n
      freshYoungObjects += n
    }

  def initMethodAnalysis(
      defn: nir.Defn.Define,
      insts: Seq[nir.Inst],
      cfg: Graph,
      hasYieldPoints: Boolean
  ): Unit = {
    if (!platform.useHelixGCBarriers) return
    locally {
      val defCounts = mutable.LongMap.empty[Int]
      insts.foreach {
        case nir.Inst.Label(_, params) =>
          params.foreach { p =>
            defCounts.update(p.id.id, defCounts.getOrElse(p.id.id, 0) + 1)
          }
        case nir.Inst.Let(id, _, _) =>
          defCounts.update(id.id, defCounts.getOrElse(id.id, 0) + 1)
        case _ => ()
      }
      insts.foreach {
        case nir.Inst.Let(id, op, _) if defCounts.getOrElse(id.id, 0) == 1 =>
          op match {
            case nir.Op.Arrayalloc(_, nir.Val.Int(len), _) if len >= 0 =>
              knownConstArrayLengths.update(id.id, len)
            case nir.Op.Arrayalloc(_, arrVal: nir.Val.ArrayValue, _) =>
              knownConstArrayLengths.update(id.id, arrVal.values.length)
            case nir.Op.Copy(nir.Val.Local(src, _)) =>
              knownConstArrayLengths.get(src.id).foreach { len =>
                knownConstArrayLengths.update(id.id, len)
              }
            case _ => ()
          }
        case _ => ()
      }
    }
    defn.name match {
      case nir.Global.Member(owner, sig) if sig.unmangled == nir.Sig.Generated("load") =>
        val expectedSlot = owner.member(nir.Sig.Generated("slot"))
        insts.foreach {
          case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Global(g, _)), _) if g == expectedSlot =>
            moduleSlotLocals += id
          case _ => ()
        }
      case _ => ()
    }
    escapingObjectAddresses = HelixObjectAddresses.escaping(
      defn.name,
      cfg,
      is32Bit = platform.is32Bit,
      isMovable = !programAnalysis.isImmortalOrOffHeapType(_)
    )
    // Greatest fixed-point closure for null-check-only reference loads:
    // A local stays in `nullOnly` iff EVERY transitive use is:
    //   1. equality/inequality comparison against literal null/zero (for ref/ptr)
    //      or literal 0 (for full-pointer-width `Ptrtoint`),
    //   2. `Copy` or `Bitcast(Ptr|RefKind)` whose destination stays in `nullOnly`,
    //   3. full-pointer-width `Ptrtoint` whose destination stays in `nullOnly`
    //      (PITFALL: truncating `Ptrtoint` such as 64->32 `Int` is forbidden
    //      because low bits can be zero for non-null pointers and change on move),
    //   4. `Next.Label(target, args)` into a non-entry block parameter in `nullOnly`.
    // Backward reachability (`reachesNullCmp`) ensures dead/unused loads are not
    // misclassified and feeds `nullComparedLocals` for cross-edge pointer chases.
    val candidates = mutable.Set.empty[nir.Local]
    val refNullNodes = mutable.Set.empty[nir.Local]
    val intNullNodes = mutable.Set.empty[nir.Local]
    val nonEntryLabelParams = mutable.Map.empty[nir.Local, Seq[nir.Local]]
    val entryLabelIdOpt = insts.headOption.collect { case nir.Inst.Label(id, _) => id }

    insts.foreach {
      case nir.Inst.Label(lbl, params) =>
        if (!entryLabelIdOpt.contains(lbl) && params.nonEmpty) {
          nonEntryLabelParams(lbl) = params.map(_.id)
          params.foreach { p =>
            if (p.ty == nir.Type.Ptr || isHelixReferenceType(p.ty)) {
              refNullNodes += p.id
            } else if (isPointerSizedIntType(p.ty)) {
              intNullNodes += p.id
            }
          }
        }
      case nir.Inst.Let(id, op, _) =>
        op match {
          case nir.Op.Fieldload(ty, _, _) if isHelixReferenceType(ty) =>
            candidates += id
            refNullNodes += id
          case nir.Op.Arrayload(ty, _, _) if isHelixReferenceType(ty) =>
            candidates += id
            refNullNodes += id
          case nir.Op.Load(ty, _, _, _, _) if isHelixReferenceType(ty) =>
            candidates += id
            refNullNodes += id
          case nir.Op.AtomicLoad(ty, _, _) if isHelixReferenceType(ty) =>
            candidates += id
            refNullNodes += id
          case nir.Op.Copy(v) =>
            if (v.ty == nir.Type.Ptr || isHelixReferenceType(v.ty)) {
              refNullNodes += id
            } else if (isPointerSizedIntType(v.ty)) {
              intNullNodes += id
            }
          case nir.Op.Conv(nir.Conv.Bitcast, dstTy, _) if dstTy == nir.Type.Ptr || isHelixReferenceType(dstTy) =>
            refNullNodes += id
          case nir.Op.Conv(nir.Conv.Ptrtoint, intTy, _) if isPointerSizedIntType(intTy) =>
            intNullNodes += id
          case _ => ()
        }
      case _ => ()
    }

    if (candidates.nonEmpty) {
      def isNullOrZeroPtrVal(v: nir.Val): Boolean = v match {
        case nir.Val.Null     => true
        case nir.Val.Zero(ty) => ty == nir.Type.Ptr || isHelixReferenceType(ty)
        case _                => false
      }
      def isZeroIntVal(v: nir.Val): Boolean = v match {
        case nir.Val.Size(0)  => true
        case nir.Val.Long(0L) => !platform.is32Bit
        case nir.Val.Int(0)   => platform.is32Bit
        case nir.Val.Zero(ty) => isPointerSizedIntType(ty)
        case _                => false
      }

      val disqualified = mutable.Set.empty[nir.Local]
      val reachesNullCmp = mutable.Set.empty[nir.Local]
      val forwardEdges = mutable.ArrayBuffer.empty[(nir.Local, nir.Local)]

      val valDisqualifier = new nir.Traverse {
        override def onVal(value: nir.Val): Unit = value match {
          case nir.Val.Local(id, _) => disqualified += id
          case _                    => super.onVal(value)
        }
      }

      def scanControlNext(next: nir.Next, allowPhiLabel: Boolean): Unit = next match {
        case nir.Next.None               => ()
        case nir.Next.Unwind(exc, inner) =>
          // Conservatively forbid null-check-only flow across unwind edges.
          valDisqualifier.onVal(exc)
          valDisqualifier.onNext(inner)
        case nir.Next.Case(v, inner) =>
          valDisqualifier.onVal(v)
          scanControlNext(inner, allowPhiLabel)
        case nir.Next.Label(target, args) =>
          if (!allowPhiLabel) {
            args.foreach(valDisqualifier.onVal)
          } else {
            val paramsOpt = nonEntryLabelParams.get(target)
            var idx = 0
            while (idx < args.size) {
              args(idx) match {
                case nir.Val.Local(aid, _) =>
                  paramsOpt match {
                    case Some(ps) if idx < ps.size =>
                      val pid = ps(idx)
                      if ((refNullNodes.contains(aid) && refNullNodes.contains(pid)) ||
                          (intNullNodes.contains(aid) && intNullNodes.contains(pid))) {
                        forwardEdges += ((aid, pid))
                      } else {
                        disqualified += aid
                      }
                    case _ =>
                      disqualified += aid
                  }
                case other =>
                  valDisqualifier.onVal(other)
              }
              idx += 1
            }
          }
      }

      insts.foreach {
        case _: nir.Inst.Label            => ()
        case nir.Inst.Let(id, op, unwind) =>
          op match {
            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, nir.Val.Local(lhsId, _), rhs) if refNullNodes.contains(lhsId) && isNullOrZeroPtrVal(rhs) =>
              reachesNullCmp += lhsId
            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, lhs, nir.Val.Local(rhsId, _)) if refNullNodes.contains(rhsId) && isNullOrZeroPtrVal(lhs) =>
              reachesNullCmp += rhsId
            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, nir.Val.Local(lhsId, _), rhs) if intNullNodes.contains(lhsId) && isZeroIntVal(rhs) =>
              reachesNullCmp += lhsId
            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, lhs, nir.Val.Local(rhsId, _)) if intNullNodes.contains(rhsId) && isZeroIntVal(lhs) =>
              reachesNullCmp += rhsId
            case nir.Op.Copy(nir.Val.Local(srcId, _))
                if (refNullNodes.contains(id) && refNullNodes.contains(srcId)) ||
                  (intNullNodes.contains(id) && intNullNodes.contains(srcId)) =>
              forwardEdges += ((srcId, id))
            case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(srcId, _)) if refNullNodes.contains(id) && refNullNodes.contains(srcId) =>
              forwardEdges += ((srcId, id))
            case nir.Op.Conv(nir.Conv.Ptrtoint, _, nir.Val.Local(srcId, _)) if intNullNodes.contains(id) && refNullNodes.contains(srcId) =>
              forwardEdges += ((srcId, id))
            case otherOp =>
              valDisqualifier.onOp(otherOp)
          }
          scanControlNext(unwind, allowPhiLabel = false)
        case nir.Inst.Jump(next) =>
          scanControlNext(next, allowPhiLabel = true)
        case nir.Inst.If(cond, thenp, elsep) =>
          valDisqualifier.onVal(cond)
          scanControlNext(thenp, allowPhiLabel = true)
          scanControlNext(elsep, allowPhiLabel = true)
        case nir.Inst.Switch(v, default, cases) =>
          valDisqualifier.onVal(v)
          scanControlNext(default, allowPhiLabel = true)
          cases.foreach(scanControlNext(_, allowPhiLabel = true))
        case nir.Inst.Ret(v) =>
          valDisqualifier.onVal(v)
        case nir.Inst.Throw(v, unwind) =>
          valDisqualifier.onVal(v)
          scanControlNext(unwind, allowPhiLabel = false)
        case _: nir.Inst.Unreachable => ()
        case other                   =>
          valDisqualifier.onInst(other)
      }

      val nullOnly = mutable.Set.empty[nir.Local]
      refNullNodes.foreach { id =>
        if (!disqualified.contains(id) && !hasDebugLocalName(defn, id)) {
          nullOnly += id
        }
      }
      intNullNodes.foreach { id =>
        if (!disqualified.contains(id) && !hasDebugLocalName(defn, id)) {
          nullOnly += id
        }
      }

      var gfpChanged = true
      while (gfpChanged) {
        gfpChanged = false
        var i = 0
        while (i < forwardEdges.size) {
          val (src, dst) = forwardEdges(i)
          if (nullOnly.contains(src) && !nullOnly.contains(dst)) {
            nullOnly -= src
            gfpChanged = true
          }
          i += 1
        }
      }

      var cmpChanged = reachesNullCmp.nonEmpty
      while (cmpChanged) {
        cmpChanged = false
        var i = 0
        while (i < forwardEdges.size) {
          val (src, dst) = forwardEdges(i)
          if (reachesNullCmp.contains(dst) && reachesNullCmp.add(src)) {
            cmpChanged = true
          }
          i += 1
        }
      }

      val preciseStacks = HelixStatepointGate.isPreciseStatepointMode(meta)
      candidates.foreach { id =>
        if (reachesNullCmp.contains(id)) {
          if (nullOnly.contains(id) && !preciseStacks) {
            nullCheckOnlyLocals += id
          } else {
            nullComparedLocals += id
          }
        }
      }
    }

    // Whole-method SSA provenance pass for raw pointers derived from managed
    // references (`Bitcast(Ref -> Ptr)`, `Field`, `Elem`, `Copy`) so raw stores
    // such as in-place `ObjectArray.update` inherit fresh-allocation elision and
    // guaranteed-in-heap `cardTableBias` addressing, and wide-ref class field
    // slots keep 64-bit layout under compressed references.
    var provChanged = true
    var provRounds = 0
    while (provChanged && provRounds < 8) {
      provChanged = false
      provRounds += 1
      insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          op match {
            case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, obj) if isHelixReferenceType(obj.ty) =>
              if (!rawPtrBaseObj.contains(id)) {
                rawPtrBaseObj(id) = obj
                provChanged = true
              }
            case nir.Op.Field(obj, fieldName) =>
              methodFieldAddrTaken += fieldName
              if (isHelixReferenceType(obj.ty)) {
                if (!rawPtrBaseObj.contains(id)) {
                  rawPtrBaseObj(id) = obj
                  provChanged = true
                }
                if (meta.usesCompressedRefs) {
                  obj.ty match {
                    case ClassRef(cls) if meta.usesWideRefFields(cls.name) =>
                      if (wideRefSlotPtrs.add(id)) provChanged = true
                    case _ => ()
                  }
                }
              }
            case nir.Op.Elem(_, ptr, _) =>
              if (isHelixReferenceType(ptr.ty)) {
                if (!rawPtrBaseObj.contains(id)) {
                  rawPtrBaseObj(id) = ptr
                  provChanged = true
                }
              } else {
                ptr match {
                  case nir.Val.Local(p, _) if rawPtrBaseObj.contains(p) =>
                    if (!rawPtrBaseObj.contains(id)) {
                      rawPtrBaseObj(id) = rawPtrBaseObj(p)
                      provChanged = true
                    }
                  case _ => ()
                }
              }
            case nir.Op.Copy(nir.Val.Local(p, _)) =>
              if (rawPtrBaseObj.contains(p) && !rawPtrBaseObj.contains(id)) {
                rawPtrBaseObj(id) = rawPtrBaseObj(p)
                provChanged = true
              }
              if (wideRefSlotPtrs.contains(p) && wideRefSlotPtrs.add(id)) {
                provChanged = true
              }
            case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(p, _)) =>
              if (wideRefSlotPtrs.contains(p) && wideRefSlotPtrs.add(id)) {
                provChanged = true
              }
            case _ => ()
          }
        case _ => ()
      }
    }

    // ThinLTO-safe intra-block `GCHelixPinRefReg` elision analysis for
    // compressed reference decodes: a decoded local `root` needs NO register
    // pin iff EVERY use of `root` (and its Copy/Bitcast/As aliases) lies in
    // the EXACT SAME basic block, never escapes via a terminator/unwind/
    // Varstore/raw Store/non-intrinsic call, and every instruction strictly
    // between its definition and last use is a pure/safepoint-free primitive
    // or read-only intrinsic (so even after ThinLTO inlining into a caller
    // with safepoints, `root` is born and dies inside one safepoint-free span).
    if (meta.usesCompressedRefs) {
      val defBlock = mutable.LongMap.empty[Block]
      val defIdx = mutable.LongMap.empty[Int]
      val aliasRoot = mutable.LongMap.empty[nir.Local]
      val ptrParent = mutable.LongMap.empty[nir.Val.Local]
      val unsafePtrLocals = mutable.Set.empty[Long]
      val candList = mutable.ArrayBuffer.empty[nir.Local]
      val fieldLoadCounts = mutable.Map.empty[nir.Global.Member, Int]
      val fieldLoadOfLocal = mutable.LongMap.empty[nir.Global.Member]
      var aliasCycleDetected = false
      def resolveRoot(id: nir.Local): Option[nir.Local] = {
        var cur = id
        var steps = 0
        val limit = aliasRoot.size
        while (aliasRoot.contains(cur.id) && steps <= limit) {
          cur = aliasRoot(cur.id)
          steps += 1
        }
        if (aliasRoot.contains(cur.id)) {
          aliasCycleDetected = true
          None
        } else {
          Some(cur)
        }
      }
      // Fail-closed MAY-be-stackalloc check for Fieldstore/Arraystore
      // receivers: rejects Stackalloc, non-Bitcast Conv (Inttoptr laundering),
      // raw Ptr loads/varloads/calls, any Type.Ptr provenance along the chain,
      // and cyclic/unresolvable provenance.
      def isPotentiallyStackallocRef(v: nir.Val): Boolean = v match {
        case local @ nir.Val.Local(_, _) =>
          var cur = local
          var steps = 0
          val limit = ptrParent.size
          while (steps <= limit) {
            if (cur.ty == nir.Type.Ptr || unsafePtrLocals.contains(cur.id.id)) {
              return true
            }
            ptrParent.get(cur.id.id) match {
              case Some(parent) =>
                cur = parent
                steps += 1
              case None =>
                return false
            }
          }
          true
        case other =>
          other.ty == nir.Type.Ptr
      }
      // Pass 1: register defs, unsafe pointer producers, and aliases
      // UNCONDITIONALLY so non-dominance-ordered `cfg.all` block iterations
      // (e.g. after block splitting/rotation) resolve every alias & interior
      // pointer chain completely in Pass 2.
      cfg.all.foreach { blk =>
        var idx = 0
        blk.insts.foreach {
          case nir.Inst.Let(id, op, unwind) =>
            op match {
              case _: nir.Op.Stackalloc =>
                unsafePtrLocals += id.id
              case nir.Op.Conv(conv, _, _) if conv != nir.Conv.Bitcast =>
                unsafePtrLocals += id.id
              case nir.Op.Load(nir.Type.Ptr, _, _, _, _) | nir.Op.AtomicLoad(nir.Type.Ptr, _, _) | nir.Op.AtomicUpdate(_, nir.Type.Ptr, _, _, _) =>
                unsafePtrLocals += id.id
              case vl: nir.Op.Varload if vl.resty == nir.Type.Ptr =>
                unsafePtrLocals += id.id
              case nir.Op.Call(nir.Type.Function(_, nir.Type.Ptr), _, _) =>
                unsafePtrLocals += id.id
              case nir.Op.Fieldload(ty, obj, fieldName)
                  if unwind == nir.Next.None &&
                    CompressedReferences.isCompressedFieldType(ty) =>
                defBlock(id.id) = blk
                defIdx(id.id) = idx
                candList += id
                fieldLoadOfLocal(id.id) = fieldName
                if (obj.isInstanceOf[nir.Val.Local] &&
                    !nullCheckOnlyLocals.contains(id) &&
                    isHelixReferenceType(ty) &&
                    !programAnalysis.isImmortalOrOffHeapType(ty)) {
                  meta.analysis.infos.get(fieldName) match {
                    case Some(f: Field)
                        if !f.attrs.isVolatile &&
                          (f.attrs.isFinal || !methodFieldAddrTaken.contains(fieldName)) =>
                      fieldLoadCounts(fieldName) = fieldLoadCounts.getOrElse(fieldName, 0) + 1
                    case _ => ()
                  }
                }
              case nir.Op.Arrayload(ty, _, _)
                  if unwind == nir.Next.None &&
                    CompressedReferences.isCompressedFieldType(ty) =>
                defBlock(id.id) = blk
                defIdx(id.id) = idx
                candList += id
              case nir.Op.Load(ty, _, _, _, _)
                  if unwind == nir.Next.None &&
                    CompressedReferences.isCompressedFieldType(ty) =>
                defBlock(id.id) = blk
                defIdx(id.id) = idx
                candList += id
              case nir.Op.Copy(src @ nir.Val.Local(srcId, _)) =>
                aliasRoot(id.id) = srcId
                ptrParent(id.id) = src
              case nir.Op.Conv(
                    nir.Conv.Bitcast,
                    _,
                    src @ nir.Val.Local(srcId, _)
                  ) =>
                aliasRoot(id.id) = srcId
                ptrParent(id.id) = src
              case nir.Op.As(_, src @ nir.Val.Local(srcId, _)) =>
                aliasRoot(id.id) = srcId
                ptrParent(id.id) = src
              case nir.Op.Field(src @ nir.Val.Local(_, _), _) =>
                ptrParent(id.id) = src
              case nir.Op.Elem(_, src @ nir.Val.Local(_, _), _) =>
                ptrParent(id.id) = src
              case _ => ()
            }
            idx += 1
          case _ =>
            idx += 1
        }
      }
      if (candList.nonEmpty) {
        val pinDisq = mutable.Set.empty[nir.Local]
        val maxUse = mutable.LongMap.empty[Int]
        // Strict non-escaping whitelist for decode pin elision:
        // ONLY ops whose result cannot carry the reference or an interior
        // pointer into it across a subsequent safepoint (or whose result is
        // tracked transitively in `aliasRoot`). Explicitly rejects `Op.Field`,
        // `Op.Elem`, `Op.Insert`, non-`Bitcast` `Op.Conv` (`Ptrtoint`),
        // `Op.Store`, `Op.Varstore`, stack/laundered-pointer receiver stores,
        // and arbitrary calls/terminators.
        def isAllowedPinElideOp(op: nir.Op): Boolean = op match {
          case nir.Op.Copy(_) | nir.Op.Conv(nir.Conv.Bitcast, _, _) =>
            true
          case op @ (_: nir.Op.Is | _: nir.Op.As) =>
            isSafepointFreeIsOrAs(op)
          case _: nir.Op.Fieldload | _: nir.Op.Arrayload | _: nir.Op.Load | _: nir.Op.AtomicLoad | _: nir.Op.AtomicFence | _: nir.Op.Arraylength |
              _: nir.Op.Comp | _: nir.Op.Method =>
            true
          case nir.Op.Fieldstore(_, obj, _, _) =>
            !isPotentiallyStackallocRef(obj)
          case nir.Op.Arraystore(_, arr, _, _) =>
            !isPotentiallyStackallocRef(arr)
          case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
            isReadOnlySafepointFreeIntrinsic(callee)
          case _ =>
            false
        }
        var curBlk: Block = null
        var curIdx: Int = 0
        var curIsLet: Boolean = false
        var curOpAllowed: Boolean = false
        val useVisitor = new nir.Traverse {
          override def onVal(v: nir.Val): Unit = v match {
            case nir.Val.Local(id, _) =>
              resolveRoot(id).foreach { r =>
                defBlock.get(r.id).foreach { db =>
                  if (!curIsLet || (db ne curBlk) || !curOpAllowed) {
                    pinDisq += r
                  } else {
                    val prev = maxUse.getOrElse(r.id, -1)
                    if (curIdx > prev) maxUse(r.id) = curIdx
                  }
                }
              }
            case _ => super.onVal(v)
          }
        }
        val unwVisitor = new nir.Traverse {
          override def onVal(v: nir.Val): Unit = v match {
            case nir.Val.Local(id, _) =>
              resolveRoot(id).foreach { r =>
                if (defBlock.contains(r.id)) pinDisq += r
              }
            case _ => super.onVal(v)
          }
        }
        cfg.all.foreach { blk =>
          curBlk = blk
          var idx = 0
          blk.insts.foreach { inst =>
            curIdx = idx
            inst match {
              case _: nir.Inst.Label        => ()
              case nir.Inst.Let(_, op, unw) =>
                def recordSameBlockDeref(v: nir.Val): Unit = v match {
                  case nir.Val.Local(id, _) =>
                    resolveRoot(id).foreach { r =>
                      if (defBlock.get(r.id).exists(_ eq blk) &&
                          !nullCheckOnlyLocals.contains(r)) {
                        sameBlockDerefLocals += r
                        nullComparedLocals += r
                      }
                    }
                  case _ => ()
                }
                def recordSameBlockNullBranch(v: nir.Val): Unit = v match {
                  case nir.Val.Local(id, _) =>
                    resolveRoot(id).foreach { r =>
                      if (defBlock.get(r.id).exists(_ eq blk) &&
                          !nullCheckOnlyLocals.contains(r)) {
                        nullComparedLocals += r
                      }
                    }
                  case _ => ()
                }
                op match {
                  case nir.Op.Fieldload(_, obj, _)                                                                            => recordSameBlockDeref(obj)
                  case nir.Op.Fieldstore(_, obj, _, _)                                                                        => recordSameBlockDeref(obj)
                  case nir.Op.Arrayload(_, arr, _)                                                                            => recordSameBlockDeref(arr)
                  case nir.Op.Arraystore(_, arr, _, _)                                                                        => recordSameBlockDeref(arr)
                  case nir.Op.Arraylength(arr)                                                                                => recordSameBlockDeref(arr)
                  case nir.Op.Method(obj, _)                                                                                  => recordSameBlockDeref(obj)
                  case nir.Op.Unbox(_, obj)                                                                                   => recordSameBlockNullBranch(obj)
                  case nir.Op.Is(_, obj)                                                                                      => recordSameBlockNullBranch(obj)
                  case nir.Op.As(asTy: nir.Type.RefKind, obj) if obj.ty.isInstanceOf[nir.Type.RefKind] && !isBoxedPtrVal(obj) =>
                    recordSameBlockNullBranch(obj)
                  case _ => ()
                }
                curIsLet = true
                curOpAllowed = unw == nir.Next.None && isAllowedPinElideOp(op)
                useVisitor.onOp(op)
                if (unw != nir.Next.None) {
                  unwVisitor.onNext(unw)
                }
              case other =>
                curIsLet = false
                curOpAllowed = false
                useVisitor.onInst(other)
            }
            idx += 1
          }
        }
        if (aliasCycleDetected) {
          pinDisq ++= candList
        }
        candList.foreach { r =>
          if (!pinDisq.contains(r)) {
            val dIdx = defIdx(r.id)
            val mIdx = maxUse.getOrElse(r.id, -1)
            if (mIdx > dIdx) {
              val blk = defBlock(r.id)
              val instsVec = blk.insts
              var j = dIdx + 1
              var safe = true
              while (j <= mIdx && safe) {
                instsVec(j) match {
                  case nir.Inst.Let(_, midOp, nir.Next.None) =>
                    midOp match {
                      case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
                        if (!isReadOnlySafepointFreeIntrinsic(callee))
                          safe = false
                      case _ =>
                        if (!isSafepointFreePrimitiveOp(midOp)) safe = false
                    }
                  case _ =>
                    safe = false
                }
                j += 1
              }
              // Exclude multi-load cache-eligible field loads so `recordFinalFieldLoad`
              // can cache the pinned (0-instruction `GCHelixPinRefReg`) decoded ref in
              // `knownFinalFields` / `knownMutableFields` and eliminate redundant loads,
              // decodes, and LVBs at subsequent reads of the same `(obj, field)`.
              val isMultiLoadCacheableField =
                fieldLoadOfLocal
                  .get(r.id)
                  .exists(fn => fieldLoadCounts.getOrElse(fn, 0) >= 2)
              if (safe && !isMultiLoadCacheableField) {
                sameBlockSafepointFreeLocals += r
              }
            }
          }
        }
      }
    }
    if (loopVersioningResult.iterationConfinedFastRefLoads.nonEmpty) {
      sameBlockSafepointFreeLocals ++= loopVersioningResult.iterationConfinedFastRefLoads
    }

    // Pre-compute intra-method `Ptrtoint` locals derived from managed object
    // references (propagated across Bitcast/Copy/As/Field/Elem/BoxedPtr/Var/
    // local-stackalloc/block-params and pointer-preserving integer casts/
    // tag-arithmetic) so raw integer `Op.Store`s into non-stack memory still
    // emit SATB + Card write barriers across both Release and Debug/NoOpt modes.
    def isBoxedPtrToIntSig(sig: nir.Sig): Boolean = sig.unmangled match {
      case nir.Sig.Method("toLong" | "toInt", _, _) => true
      case _                                        => false
    }
    def isBoxedPtrToIntTarget(owner: nir.Global.Top, sig: nir.Sig): Boolean =
      owner == nir.Rt.BoxedPtr.name && isBoxedPtrToIntSig(sig)
    def isPtrCarrierIntType(ty: nir.Type): Boolean =
      ty == nir.Type.Long || isPointerSizedIntType(ty)
    val mayHavePtrtoint = cfg.all.exists { blk =>
      blk.insts.exists {
        case nir.Inst.Let(_, nir.Op.Conv(nir.Conv.Ptrtoint, _, _), _) => true
        case nir.Inst.Let(_, nir.Op.Method(_, sig), _)                =>
          isBoxedPtrToIntSig(sig)
        case nir.Inst.Let(
              _,
              nir.Op.Call(
                _,
                nir.Val.Global(nir.Global.Member(top: nir.Global.Top, sig), _),
                _
              ),
              _
            ) =>
          isBoxedPtrToIntTarget(top, sig)
        case _ => false
      }
    }
    val methodTargets = mutable.LongMap.empty[(nir.Global.Top, nir.Sig)]
    if (mayHavePtrtoint) {
      cfg.all.foreach { blk =>
        blk.insts.foreach {
          case nir.Inst.Let(id, nir.Op.Method(obj, sig), _) =>
            obj.ty match {
              case refty: nir.Type.RefKind =>
                methodTargets(id.id) = (refty.className, sig)
              case _ => ()
            }
          case _ => ()
        }
      }
      var methodChanged = true
      while (methodChanged) {
        methodChanged = false
        cfg.all.foreach { blk =>
          blk.insts.foreach {
            case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Local(srcId, _)), _) if !methodTargets.contains(id.id) =>
              methodTargets.get(srcId.id).foreach { target =>
                methodTargets(id.id) = target
                methodChanged = true
              }
            case nir.Inst.Let(
                  id,
                  nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(srcId, _)),
                  _
                ) if !methodTargets.contains(id.id) =>
              methodTargets.get(srcId.id).foreach { target =>
                methodTargets(id.id) = target
                methodChanged = true
              }
            case _ => ()
          }
        }
      }
    }
    def resolveCallTarget(ptr: nir.Val): Option[(nir.Global.Top, nir.Sig)] =
      ptr match {
        case nir.Val.Global(nir.Global.Member(top: nir.Global.Top, sig), _) =>
          Some((top, sig))
        case nir.Val.Local(id, _) =>
          methodTargets.get(id.id)
        case _ =>
          None
      }
    val hasPtrtoint = mayHavePtrtoint && (
      methodTargets.valuesIterator.exists {
        case (owner, sig) => isBoxedPtrToIntTarget(owner, sig)
      } || cfg.all.exists { blk =>
        blk.insts.exists {
          case nir.Inst.Let(_, nir.Op.Conv(nir.Conv.Ptrtoint, _, _), _) => true
          case nir.Inst.Let(_, nir.Op.Call(_, ptr, _), _)               =>
            resolveCallTarget(ptr).exists {
              case (owner, sig) => isBoxedPtrToIntTarget(owner, sig)
            }
          case _ => false
        }
      }
    )
    if (hasPtrtoint) {
      val refDerivedPtrs = mutable.Set.empty[nir.Local]
      val boxedManagedRefs = mutable.Set.empty[nir.Local]
      val localStackRoots = mutable.LongMap.empty[nir.Local]
      val stackBoxedPtrs = mutable.Set.empty[nir.Local]
      def stackRootOf(v: nir.Val): Option[nir.Local] = v match {
        case nir.Val.Local(id, _) => localStackRoots.get(id.id)
        case _                    => None
      }
      def isManagedRefDerived(v: nir.Val): Boolean = v match {
        case nir.Val.Local(id, _) if refDerivedPtrs.contains(id) =>
          true
        case _ =>
          v.ty.isInstanceOf[nir.Type.RefKind] &&
            !isBoxedPtrType(v.ty) &&
            !isHelixConstantNonHeap(v) &&
            !programAnalysis.isImmortalOrOffHeapType(v.ty)
      }
      def isBoxedManagedRefVal(v: nir.Val): Boolean = v match {
        case nir.Val.Local(id, _) if boxedManagedRefs.contains(id) =>
          true
        case nir.Val.Local(id, _) if stackBoxedPtrs.contains(id) =>
          false
        case _ =>
          // Any non-null `BoxedPtr` (`scala.scalanative.unsafe.Ptr`) not
          // provably constructed solely from a local `stackalloc` (e.g.
          // loaded from a heap field or passed as a parameter) may point into
          // the GC heap, so `.toLong`/`.toInt` on it must be tracked.
          isBoxedPtrType(v.ty) && !isHelixConstantNonHeap(v)
      }
      def isPtrtointRefVal(v: nir.Val): Boolean = v match {
        case nir.Val.Local(id, _) => ptrtointRefLocals.contains(id)
        case _                    => false
      }
      def isSmallTagExtractMask(v: nir.Val): Boolean = {
        def isContiguousLowMask(c: Long): Boolean =
          c >= 0L && c <= 0xffffL && ((c & (c + 1L)) == 0L)
        v match {
          case nir.Val.Int(c)  => isContiguousLowMask(c.toLong)
          case nir.Val.Long(c) => isContiguousLowMask(c)
          case nir.Val.Size(c) => isContiguousLowMask(c)
          case _               => false
        }
      }
      def propagateNextArgs(next: nir.Next): Boolean = next match {
        case nir.Next.Label(target, args) =>
          var added = false
          cfg.blockOption(target).foreach { targetBlk =>
            val pit = targetBlk.params.iterator
            val ait = args.iterator
            while (pit.hasNext && ait.hasNext) {
              val param = pit.next()
              val arg = ait.next()
              if (isManagedRefDerived(arg) && refDerivedPtrs.add(param.id)) {
                added = true
              }
              if (isBoxedManagedRefVal(arg) && boxedManagedRefs.add(param.id)) {
                added = true
              }
              if (isPtrCarrierIntType(param.ty) &&
                  isPtrtointRefVal(arg) &&
                  ptrtointRefLocals.add(param.id)) {
                added = true
              }
            }
          }
          added
        case _ =>
          false
      }
      var changed = true
      while (changed) {
        changed = false
        cfg.all.foreach { blk =>
          blk.insts.foreach {
            case nir.Inst.Let(id, op, _) =>
              op match {
                case _: nir.Op.Stackalloc =>
                  if (!localStackRoots.contains(id.id)) {
                    localStackRoots(id.id) = id
                    precomputedStackLocals += id
                    changed = true
                  }
                case nir.Op.Copy(src) =>
                  stackRootOf(src).foreach { root =>
                    if (!localStackRoots.contains(id.id)) {
                      localStackRoots(id.id) = root
                      precomputedStackLocals += id
                      changed = true
                    }
                  }
                  if (isManagedRefDerived(src) && refDerivedPtrs.add(id))
                    changed = true
                  if (isBoxedManagedRefVal(src) && boxedManagedRefs.add(id))
                    changed = true
                  if (isPtrCarrierIntType(src.ty) &&
                      isPtrtointRefVal(src) &&
                      ptrtointRefLocals.add(id))
                    changed = true
                case nir.Op.Conv(nir.Conv.Bitcast, dstTy, src) =>
                  stackRootOf(src).foreach { root =>
                    if (!localStackRoots.contains(id.id)) {
                      localStackRoots(id.id) = root
                      precomputedStackLocals += id
                      changed = true
                    }
                  }
                  if ((dstTy == nir.Type.Ptr || dstTy
                        .isInstanceOf[nir.Type.RefKind]) &&
                      isManagedRefDerived(src) && refDerivedPtrs.add(id))
                    changed = true
                  if (isBoxedPtrType(dstTy) &&
                      isBoxedManagedRefVal(src) && boxedManagedRefs.add(id))
                    changed = true
                  if (isPtrCarrierIntType(dstTy) &&
                      isPtrtointRefVal(src) &&
                      ptrtointRefLocals.add(id))
                    changed = true
                case nir.Op.As(dstTy, src) =>
                  stackRootOf(src).foreach { root =>
                    if (!localStackRoots.contains(id.id)) {
                      localStackRoots(id.id) = root
                      precomputedStackLocals += id
                      changed = true
                    }
                  }
                  if ((dstTy == nir.Type.Ptr || dstTy
                        .isInstanceOf[nir.Type.RefKind]) &&
                      isManagedRefDerived(src) && refDerivedPtrs.add(id))
                    changed = true
                  if (isBoxedPtrType(dstTy) &&
                      isBoxedManagedRefVal(src) && boxedManagedRefs.add(id))
                    changed = true
                case nir.Op.Box(boxTy, src) if isBoxedPtrType(boxTy) =>
                  if (isManagedRefDerived(src)) {
                    if (boxedManagedRefs.add(id)) changed = true
                  } else if (stackRootOf(src).isDefined &&
                      !boxedManagedRefs.contains(id)) {
                    if (stackBoxedPtrs.add(id)) changed = true
                  }
                case nir.Op.Unbox(boxTy, box) if isBoxedPtrType(boxTy) && isBoxedManagedRefVal(box) =>
                  if (refDerivedPtrs.add(id)) changed = true
                case nir.Op.Fieldload(nir.Type.Ptr, box, _) if isBoxedManagedRefVal(box) =>
                  if (refDerivedPtrs.add(id)) changed = true
                case nir.Op.Call(
                      nir.Type.Function(_, retTy),
                      ptr,
                      args
                    ) =>
                  resolveCallTarget(ptr).foreach {
                    case (owner, sig) =>
                      if (owner == nir.Rt.BoxedPtr.name) {
                        if (sig.isCtor) {
                          args match {
                            case Seq(nir.Val.Local(boxId, _), rawArg) =>
                              if (isManagedRefDerived(rawArg)) {
                                if (boxedManagedRefs.add(boxId)) changed = true
                              } else if (stackRootOf(rawArg).isDefined &&
                                  !boxedManagedRefs.contains(boxId)) {
                                if (stackBoxedPtrs.add(boxId)) changed = true
                              }
                            case _ => ()
                          }
                        } else if (isBoxedPtrToIntTarget(owner, sig) &&
                            isPtrCarrierIntType(retTy) &&
                            args.headOption.exists(isBoxedManagedRefVal)) {
                          if (ptrtointRefLocals.add(id)) changed = true
                        } else if (isBoxedPtrType(retTy) &&
                            args.headOption.exists(isBoxedManagedRefVal)) {
                          if (boxedManagedRefs.add(id)) changed = true
                        } else if (retTy == nir.Type.Ptr &&
                            args.headOption.exists(isBoxedManagedRefVal)) {
                          if (refDerivedPtrs.add(id)) changed = true
                        }
                      } else {
                        sig.unmangled match {
                          case nir.Sig.Method("fromRawPtr" | "boxToPtr", _, _) if isBoxedPtrType(retTy) =>
                            if (args.exists(isManagedRefDerived)) {
                              if (boxedManagedRefs.add(id)) changed = true
                            } else if (args.exists(stackRootOf(_).isDefined) &&
                                !boxedManagedRefs.contains(id)) {
                              if (stackBoxedPtrs.add(id)) changed = true
                            }
                          case nir.Sig.Method("toRawPtr" | "unboxToPtr", _, _)
                              if retTy == nir.Type.Ptr &&
                                args.exists(isBoxedManagedRefVal) =>
                            if (refDerivedPtrs.add(id)) changed = true
                          case _ => ()
                        }
                      }
                  }
                case nir.Op.Field(src, _) =>
                  stackRootOf(src).foreach { root =>
                    if (!localStackRoots.contains(id.id)) {
                      localStackRoots(id.id) = root
                      precomputedStackLocals += id
                      changed = true
                    }
                  }
                  if (isManagedRefDerived(src) && refDerivedPtrs.add(id))
                    changed = true
                case nir.Op.Elem(_, src, _) =>
                  stackRootOf(src).foreach { root =>
                    if (!localStackRoots.contains(id.id)) {
                      localStackRoots(id.id) = root
                      precomputedStackLocals += id
                      changed = true
                    }
                  }
                  if (isManagedRefDerived(src) && refDerivedPtrs.add(id))
                    changed = true
                case nir.Op.Varstore(nir.Val.Local(slot, _), value) =>
                  if (isManagedRefDerived(value) && refDerivedPtrs.add(slot))
                    changed = true
                  if (isBoxedManagedRefVal(value) && boxedManagedRefs.add(slot))
                    changed = true
                  if (isPtrCarrierIntType(value.ty) &&
                      isPtrtointRefVal(value) &&
                      ptrtointRefLocals.add(slot))
                    changed = true
                case nir.Op.Varload(nir.Val.Local(slot, nir.Type.Var(ty))) =>
                  if (refDerivedPtrs.contains(slot) && refDerivedPtrs.add(id))
                    changed = true
                  if (boxedManagedRefs.contains(slot) &&
                      boxedManagedRefs.add(id))
                    changed = true
                  if (isPtrCarrierIntType(ty) &&
                      ptrtointRefLocals.contains(slot) &&
                      ptrtointRefLocals.add(id))
                    changed = true
                case nir.Op.Store(ty, ptr, value, _, _, _) =>
                  stackRootOf(ptr).foreach { slot =>
                    if (isManagedRefDerived(value) &&
                        refDerivedPtrs.add(slot))
                      changed = true
                    if (isBoxedManagedRefVal(value) &&
                        boxedManagedRefs.add(slot))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        isPtrtointRefVal(value) &&
                        ptrtointRefLocals.add(slot))
                      changed = true
                  }
                case nir.Op.AtomicStore(ty, ptr, value, _) =>
                  stackRootOf(ptr).foreach { slot =>
                    if (isManagedRefDerived(value) &&
                        refDerivedPtrs.add(slot))
                      changed = true
                    if (isBoxedManagedRefVal(value) &&
                        boxedManagedRefs.add(slot))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        isPtrtointRefVal(value) &&
                        ptrtointRefLocals.add(slot))
                      changed = true
                  }
                case nir.Op.AtomicUpdate(_, ty, ptr, value, _) =>
                  stackRootOf(ptr).foreach { slot =>
                    if (isManagedRefDerived(value) &&
                        refDerivedPtrs.add(slot))
                      changed = true
                    if (isBoxedManagedRefVal(value) &&
                        boxedManagedRefs.add(slot))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        isPtrtointRefVal(value) &&
                        ptrtointRefLocals.add(slot))
                      changed = true
                    if (refDerivedPtrs.contains(slot) &&
                        refDerivedPtrs.add(id))
                      changed = true
                    if (boxedManagedRefs.contains(slot) &&
                        boxedManagedRefs.add(id))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        ptrtointRefLocals.contains(slot) &&
                        ptrtointRefLocals.add(id))
                      changed = true
                  }
                case nir.Op.CmpXchg(ty, ptr, _, desired, _, _, _) =>
                  stackRootOf(ptr).foreach { slot =>
                    if (isManagedRefDerived(desired) &&
                        refDerivedPtrs.add(slot))
                      changed = true
                    if (isBoxedManagedRefVal(desired) &&
                        boxedManagedRefs.add(slot))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        isPtrtointRefVal(desired) &&
                        ptrtointRefLocals.add(slot))
                      changed = true
                  }
                case nir.Op.Load(ty, ptr, _, _, _) =>
                  stackRootOf(ptr).foreach { slot =>
                    if (refDerivedPtrs.contains(slot) &&
                        refDerivedPtrs.add(id))
                      changed = true
                    if (boxedManagedRefs.contains(slot) &&
                        boxedManagedRefs.add(id))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        ptrtointRefLocals.contains(slot) &&
                        ptrtointRefLocals.add(id))
                      changed = true
                  }
                case nir.Op.AtomicLoad(ty, ptr, _) =>
                  stackRootOf(ptr).foreach { slot =>
                    if (refDerivedPtrs.contains(slot) &&
                        refDerivedPtrs.add(id))
                      changed = true
                    if (boxedManagedRefs.contains(slot) &&
                        boxedManagedRefs.add(id))
                      changed = true
                    if (isPtrCarrierIntType(ty) &&
                        ptrtointRefLocals.contains(slot) &&
                        ptrtointRefLocals.add(id))
                      changed = true
                  }
                case nir.Op.Conv(nir.Conv.Ptrtoint, dstTy, src)
                    if isPtrCarrierIntType(dstTy) &&
                      isManagedRefDerived(src) =>
                  if (ptrtointRefLocals.add(id)) changed = true
                case nir.Op.Conv(nir.Conv.Inttoptr, _, src) if isPtrtointRefVal(src) =>
                  if (refDerivedPtrs.add(id)) changed = true
                case nir.Op.Conv(
                      nir.Conv.Zext | nir.Conv.Sext | nir.Conv.Trunc | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                      dstTy,
                      src
                    ) if isPtrCarrierIntType(dstTy) && isPtrtointRefVal(src) =>
                  if (ptrtointRefLocals.add(id)) changed = true
                case nir.Op.Bin(
                      nir.Bin.Iadd | nir.Bin.Or | nir.Bin.Xor,
                      dstTy,
                      lhs,
                      rhs
                    )
                    if isPtrCarrierIntType(dstTy) &&
                      (isPtrtointRefVal(lhs) != isPtrtointRefVal(rhs)) =>
                  if (ptrtointRefLocals.add(id)) changed = true
                case nir.Op.Bin(nir.Bin.Isub, dstTy, lhs, rhs)
                    if isPtrCarrierIntType(dstTy) &&
                      isPtrtointRefVal(lhs) && !isPtrtointRefVal(rhs) =>
                  if (ptrtointRefLocals.add(id)) changed = true
                case nir.Op.Bin(nir.Bin.And, dstTy, lhs, rhs)
                    if isPtrCarrierIntType(dstTy) &&
                      ((isPtrtointRefVal(lhs) && !isSmallTagExtractMask(rhs)) ||
                      (isPtrtointRefVal(rhs) && !isSmallTagExtractMask(lhs))) =>
                  if (ptrtointRefLocals.add(id)) changed = true
                case _ => ()
              }
            case nir.Inst.Jump(next) =>
              if (propagateNextArgs(next)) changed = true
            case nir.Inst.If(_, thenp, elsep) =>
              if (propagateNextArgs(thenp)) changed = true
              if (propagateNextArgs(elsep)) changed = true
            case nir.Inst.Switch(_, default, cases) =>
              if (propagateNextArgs(default)) changed = true
              cases.foreach {
                case nir.Next.Case(_, next) =>
                  if (propagateNextArgs(next)) changed = true
                case _ => ()
              }
            case _ => ()
          }
        }
      }
    }

    // Track stackallocs that both receive raw pointer/address stores and escape
    // to external C/OS calls (e.g., `epoll_event` passed to `epoll_ctl` after
    // inlining `epoll_eventOps.data_=`). Runtime-internal stackallocs passed
    // solely to `scalanative_atomic_*` / `scalanative_GC_helix_*` (such as
    // `ObjectMonitor`'s CAS expected slots) stay excluded for zero overhead.
    var hasStackalloc = false
    var hasRawPtrOrCarrierStore = false
    insts.foreach {
      case nir.Inst.Let(_, _: nir.Op.Stackalloc, _) =>
        hasStackalloc = true
      case nir.Inst.Let(_, nir.Op.Store(ty, _, _, _, _, _), _)
          if ty == nir.Type.Ptr || isPointerSizedIntType(ty) ||
            (!meta.usesCompressedRefs && isHelixReferenceType(ty)) =>
        hasRawPtrOrCarrierStore = true
      case nir.Inst.Let(_, nir.Op.AtomicStore(ty, _, _, _), _)
          if ty == nir.Type.Ptr || isPointerSizedIntType(ty) ||
            (!meta.usesCompressedRefs && isHelixReferenceType(ty)) =>
        hasRawPtrOrCarrierStore = true
      case nir.Inst.Let(_, nir.Op.AtomicUpdate(_, ty, _, _, _), _)
          if ty == nir.Type.Ptr || isPointerSizedIntType(ty) ||
            (!meta.usesCompressedRefs && isHelixReferenceType(ty)) =>
        hasRawPtrOrCarrierStore = true
      case nir.Inst.Let(_, nir.Op.CmpXchg(ty, _, _, _, _, _, _), _)
          if ty == nir.Type.Ptr || isPointerSizedIntType(ty) ||
            (!meta.usesCompressedRefs && isHelixReferenceType(ty)) =>
        hasRawPtrOrCarrierStore = true
      case _ => ()
    }
    if (hasStackalloc && hasRawPtrOrCarrierStore) {
      val stackRootsOfLocal = mutable.LongMap.empty[mutable.Set[nir.Local]]
      val escapingRoots = mutable.Set.empty[nir.Local]
      def rootsOf(v: nir.Val): collection.Set[nir.Local] = v match {
        case nir.Val.Local(id, _) =>
          stackRootsOfLocal.getOrElse(id.id, Set.empty[nir.Local])
        case _ => Set.empty[nir.Local]
      }
      def addRoot(dstId: Long, root: nir.Local): Boolean = {
        val set =
          stackRootsOfLocal.getOrElseUpdate(dstId, mutable.Set.empty[nir.Local])
        set.add(root)
      }
      def addRoots(dstId: Long, roots: collection.Set[nir.Local]): Boolean = {
        if (roots.isEmpty) false
        else {
          val set = stackRootsOfLocal.getOrElseUpdate(
            dstId,
            mutable.Set.empty[nir.Local]
          )
          var added = false
          roots.foreach { r =>
            if (set.add(r)) added = true
          }
          added
        }
      }
      def isBoxedPtrHelperTarget(owner: nir.Global.Top, sig: nir.Sig): Boolean =
        owner == nir.Rt.BoxedPtr.name || (sig.unmangled match {
          case nir.Sig.Method(
                "fromRawPtr" | "boxToPtr" | "toRawPtr" | "unboxToPtr",
                _,
                _
              ) =>
            true
          case _ =>
            false
        })
      // Allowlist only non-copying, non-escaping runtime/intrinsic callees.
      // Exclude `memcpy` / `memmove` / `llvm.memcpy.*` / `llvm.memmove.*`:
      // copying a stackalloc struct into off-heap memory escapes any raw heap
      // pointers stored in that struct.
      def isNonEscapingStackCallee(fnPtr: nir.Val): Boolean = fnPtr match {
        case nir.Val.Global(
              g @ nir.Global.Member(owner: nir.Global.Top, sig),
              _
            ) =>
          externName(g) match {
            case Some(ext) =>
              ext.startsWith("scalanative_atomic_") ||
                ext.startsWith("scalanative_GC_helix_") ||
                ext.startsWith("scalanative_continuation_") ||
                ext.startsWith("llvm.memset.") ||
                ext.startsWith("llvm.lifetime.") ||
                ext.startsWith("llvm.dbg.") ||
                ext == "llvm.assume" ||
                ext.startsWith("llvm.prefetch") ||
                ext == "memset" || ext == "memcmp" || ext == "strlen"
            case None =>
              isBoxedPtrHelperTarget(owner, sig)
          }
        case _ => false
      }
      def propagateStackNext(next: nir.Next): Boolean = next match {
        case nir.Next.Label(target, args) =>
          var added = false
          cfg.blockOption(target).foreach { targetBlk =>
            val pit = targetBlk.params.iterator
            val ait = args.iterator
            while (pit.hasNext && ait.hasNext) {
              val param = pit.next()
              val arg = ait.next()
              if (addRoots(param.id.id, rootsOf(arg))) added = true
            }
          }
          added
        case _ => false
      }
      var stackChanged = true
      while (stackChanged) {
        stackChanged = false
        cfg.all.foreach { blk =>
          blk.insts.foreach {
            case nir.Inst.Let(id, op, _) =>
              op match {
                case _: nir.Op.Stackalloc =>
                  if (addRoot(id.id, id)) stackChanged = true
                case nir.Op.Copy(src) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Conv(
                      nir.Conv.Bitcast | nir.Conv.Ptrtoint | nir.Conv.Inttoptr | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                      _,
                      src
                    ) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Bin(nir.Bin.Iadd | nir.Bin.Isub, _, lhs, rhs) =>
                  if (addRoots(id.id, rootsOf(lhs))) stackChanged = true
                  if (addRoots(id.id, rootsOf(rhs))) stackChanged = true
                case nir.Op.As(_, src) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Field(src, _) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Elem(_, src, _) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Box(boxTy, src) if isBoxedPtrType(boxTy) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Unbox(boxTy, src) if isBoxedPtrType(boxTy) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Fieldload(nir.Type.Ptr, src, _) =>
                  if (addRoots(id.id, rootsOf(src))) stackChanged = true
                case nir.Op.Varstore(nir.Val.Local(slot, _), v) =>
                  if (addRoots(slot.id, rootsOf(v))) stackChanged = true
                case nir.Op.Varload(nir.Val.Local(slot, _)) =>
                  if (addRoots(id.id, stackRootsOfLocal.getOrElse(slot.id, Set.empty))) {
                    stackChanged = true
                  }
                case nir.Op.Call(_, fnPtr, args) =>
                  fnPtr match {
                    case nir.Val.Global(
                          nir.Global.Member(owner: nir.Global.Top, sig),
                          _
                        ) if owner == nir.Rt.BoxedPtr.name && sig.isCtor =>
                      args match {
                        case Seq(nir.Val.Local(boxId, _), rawArg) =>
                          if (addRoots(boxId.id, rootsOf(rawArg))) {
                            stackChanged = true
                          }
                        case _ => ()
                      }
                    case nir.Val.Global(
                          nir.Global.Member(owner: nir.Global.Top, sig),
                          _
                        ) if isBoxedPtrHelperTarget(owner, sig) =>
                      args.foreach { a =>
                        if (addRoots(id.id, rootsOf(a))) stackChanged = true
                      }
                    case _ => ()
                  }
                  if (!isNonEscapingStackCallee(fnPtr)) {
                    args.foreach(a => escapingRoots ++= rootsOf(a))
                  }
                case nir.Op.Store(_, _, value, _, _, _) =>
                  escapingRoots ++= rootsOf(value)
                case nir.Op.AtomicStore(_, _, value, _) =>
                  escapingRoots ++= rootsOf(value)
                case nir.Op.AtomicUpdate(_, _, _, value, _) =>
                  escapingRoots ++= rootsOf(value)
                case nir.Op.CmpXchg(_, _, _, desired, _, _, _) =>
                  escapingRoots ++= rootsOf(desired)
                case nir.Op.Fieldstore(_, _, _, value) =>
                  escapingRoots ++= rootsOf(value)
                case nir.Op.Arraystore(_, _, _, value) =>
                  escapingRoots ++= rootsOf(value)
                case _ => ()
              }
            case nir.Inst.Ret(v) =>
              escapingRoots ++= rootsOf(v)
            case nir.Inst.Jump(next) =>
              if (propagateStackNext(next)) stackChanged = true
            case nir.Inst.If(_, thenp, elsep) =>
              if (propagateStackNext(thenp)) stackChanged = true
              if (propagateStackNext(elsep)) stackChanged = true
            case nir.Inst.Switch(_, default, cases) =>
              if (propagateStackNext(default)) stackChanged = true
              cases.foreach {
                case nir.Next.Case(_, next) =>
                  if (propagateStackNext(next)) stackChanged = true
                case _ => ()
              }
            case _ => ()
          }
        }
      }
      if (escapingRoots.nonEmpty) {
        stackRootsOfLocal.foreach {
          case (locId, roots) =>
            if (roots.exists(escapingRoots.contains)) {
              externEscapingStackLocals += nir.Local(locId)
            }
        }
      }
    }

    // Pre-compute safepoint-free single-entry natural loops so loop headers
    // with zero safepoints/yieldpoints inside the loop body preserve forward
    // entry barrier state (cached flags, cardTableBias, fresh objects, and
    // final fields when the loop does not write the heap).
    val labelPos = mutable.LongMap.empty[Int]
    var pos = 0
    insts.foreach {
      case nir.Inst.Label(id, _) =>
        labelPos(id.id) = pos
        pos += 1
      case _ => ()
    }
    // Exact CFG cycle check for backward-ordered `Inst.Jump` edges so non-RPO
    // straight-line jumps never emit phantom safepoint yieldpoints or drop
    // cached barrier state. Includes `Unwind` edges in reachability so
    // exception-driven cycles stay conservatively guarded.
    cfg.all.foreach { blk =>
      val bPos = labelPos.getOrElse(blk.id.id, -1)
      blk.insts.lastOption match {
        case Some(nir.Inst.Jump(nir.Next.Label(target, _))) if bPos >= 0 && labelPos.getOrElse(target.id, -1) <= bPos =>
          if (target == blk.id) {
            cycleBackedges += ((blk.id, target))
          } else {
            cfg.blockOption(target).foreach { startBlk =>
              val visited = mutable.Set[Block](startBlk)
              val work = mutable.ArrayBuffer[Block](startBlk)
              var wi = 0
              var reachesFrom = false
              while (wi < work.size && !reachesFrom) {
                val cur = work(wi)
                wi += 1
                val oit = cur.outEdges.iterator
                while (oit.hasNext && !reachesFrom) {
                  val nxt = oit.next().to
                  if (nxt eq blk) {
                    reachesFrom = true
                  } else if (visited.add(nxt)) {
                    work += nxt
                  }
                }
              }
              if (reachesFrom) {
                cycleBackedges += ((blk.id, target))
              }
            }
          }
        case _ => ()
      }
    }
    cfg.all.foreach { header =>
      if (!header.isEntry && header.inEdges.size >= 2) {
        val hPos = labelPos.getOrElse(header.id.id, -1)
        var hasUnwind = false
        var hasForward = false
        val backPreds = mutable.ArrayBuffer.empty[Block]
        val eit = header.inEdges.iterator
        while (eit.hasNext) {
          val edge = eit.next()
          if (edge.next.isInstanceOf[nir.Next.Unwind]) {
            hasUnwind = true
          } else {
            val pPos = labelPos.getOrElse(edge.from.id.id, -1)
            if (pPos >= hPos) backPreds += edge.from
            else if (pPos >= 0) hasForward = true
          }
        }
        if (hasForward && backPreds.nonEmpty) {
          // Collect natural-loop blocks for selective cold-tail `csetTable`
          // pre-filtering even when the loop contains `try`/`catch` unwind
          // edges (such as fiber run-loops and HTTP server loops).
          val genLoopBody = mutable.Set[Block](header)
          val genWork = mutable.ArrayBuffer.empty[Block]
          backPreds.foreach { bp =>
            if (genLoopBody.add(bp)) genWork += bp
          }
          var gwi = 0
          var genHitEntry = false
          while (gwi < genWork.size && !genHitEntry) {
            val b = genWork(gwi)
            gwi += 1
            if (b.isEntry) {
              genHitEntry = true
            } else {
              val pit = b.inEdges.iterator
              while (pit.hasNext) {
                val pe = pit.next()
                if (!pe.next.isInstanceOf[nir.Next.Unwind] && genLoopBody.add(pe.from)) {
                  genWork += pe.from
                }
              }
            }
          }
          if (!genHitEntry) {
            genLoopBody.foreach(b => loopMemberBlocks += b.id)
          }
        }
        if (!hasUnwind && hasForward && backPreds.nonEmpty) {
          val loopBody = mutable.Set[Block](header)
          val work = mutable.ArrayBuffer.empty[Block]
          backPreds.foreach { bp =>
            if (loopBody.add(bp)) work += bp
          }
          var wi = 0
          var validLoop = true
          while (wi < work.size && validLoop) {
            val b = work(wi)
            wi += 1
            if (b.isEntry) {
              validLoop = false
            } else {
              val pit = b.inEdges.iterator
              while (pit.hasNext && validLoop) {
                val pe = pit.next()
                if (pe.next.isInstanceOf[nir.Next.Unwind]) {
                  validLoop = false
                } else if (loopBody.add(pe.from)) {
                  work += pe.from
                }
              }
            }
          }
          // Verify single-entry dominance and zero safepoints/yieldpoints in loopBody
          var writesHeap = false
          val bit = loopBody.iterator
          while (bit.hasNext && validLoop) {
            val b = bit.next()
            if (b ne header) {
              val pit = b.inEdges.iterator
              while (pit.hasNext && validLoop) {
                val pe = pit.next()
                if (!loopBody.contains(pe.from)) validLoop = false
              }
            }
            val bPos = labelPos.getOrElse(b.id.id, -1)
            val iit = b.insts.iterator
            while (iit.hasNext && validLoop) {
              iit.next() match {
                case nir.Inst.Let(_, op, unwind) =>
                  if (unwind != nir.Next.None) validLoop = false
                  else
                    op match {
                      case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
                        val isRoIntr = callee match {
                          case m: nir.Global.Member =>
                            isReadOnlySafepointFreeIntrinsic(m)
                          case _ => false
                        }
                        if (!isRoIntr &&
                            !programAnalysis.isSafepointFreeCallee(callee)) {
                          validLoop = false
                        } else if (!writesHeap && !isRoIntr &&
                            !programAnalysis.isReadOnlySafepointFreeCallee(callee)) {
                          writesHeap = true
                        }
                      case _ =>
                        val isSafeLoopUnbox = op match {
                          case u: nir.Op.Unbox => isSafepointFreeLoopUnbox(u)
                          case _               => false
                        }
                        if (!isSafepointFreePrimitiveOp(op) && !isSafeLoopUnbox) {
                          validLoop = false
                        } else if (!writesHeap && isHeapWriteOp(op)) {
                          writesHeap = true
                        }
                    }
                case nir.Inst.Jump(nir.Next.Label(target, _)) =>
                  if (hasYieldPoints &&
                      labelPos.getOrElse(target.id, -1) <= bPos &&
                      isCycleBackedge(b.id, target) &&
                      !loopVersioningResult.suppressYieldBackedges.contains((b.id, target))) {
                    validLoop = false
                  }
                case _: nir.Inst.Throw =>
                  validLoop = false
                case _ => ()
              }
            }
          }
          if (validLoop) {
            safepointFreeLoopHeaders(header) = (loopBody.toSet, writesHeap)
          }
        }
      }
    }

    // Identify cold blocks where compact 1-call barriers (`barrierFast` /
    // `satbFast` / non-heap `cardFast`) eliminate multi-block inline barrier
    // expansion without affecting hot paths:
    //   1. `neverReturns` blocks whose every non-unwind path ends in Throw/Unreachable
    //   2. non-loop blocks inside one-shot initializers (`<clinit>`, module `<init>`,
    //      Scala 3 `$lzyINIT*`) or `$helix_cold$` outlined cold slow-path siblings.
    locally {
      val neverRet = mutable.Set.empty[Block]
      val todo = mutable.ArrayBuffer.empty[Block]
      cfg.all.foreach { b =>
        b.insts.lastOption match {
          case Some(_: nir.Inst.Throw | _: nir.Inst.Unreachable) =>
            if (neverRet.add(b)) todo += b
          case _ => ()
        }
      }
      var ti = 0
      while (ti < todo.size) {
        val b = todo(ti)
        ti += 1
        b.inEdges.foreach { edge =>
          if (!edge.next.isInstanceOf[nir.Next.Unwind]) {
            val pred = edge.from
            if (!neverRet.contains(pred) &&
                pred.outEdges.forall(e => e.next.isInstanceOf[nir.Next.Unwind] || neverRet.contains(e.to))) {
              neverRet += pred
              todo += pred
            }
          }
        }
      }
      neverRet.foreach { b =>
        if (!loopVersioningResult.mustNotEvacFastBlocks.contains(b.id) &&
            !loopVersioningResult.mustNotMarkingFastBlocks.contains(b.id)) {
          coldBarrierBlocks += b.id
        }
      }

      val isOneShotColdMethod = defn.name match {
        case nir.Global.Member(ClassRef(cls), sig) =>
          sig.isClinit || (cls.isModule && sig.isCtor) ||
            AllocationFastPath.isLazyInitSig(sig) ||
            HelixColdOutliner.isColdOutlinedName(defn.name)
        case nir.Global.Member(_, sig) =>
          AllocationFastPath.isLazyInitSig(sig) ||
            HelixColdOutliner.isColdOutlinedName(defn.name)
      }
      if (isOneShotColdMethod) {
        val hotLoopIds = defn.name match {
          case nir.Global.Member(_, sig) if AllocationFastPath.isLazyInitSig(sig) =>
            AllocationFastPath.computeHotLoopBlocks(defn, cfg).map(_.id)
          case _ =>
            loopMemberBlocks
        }
        cfg.all.foreach { b =>
          if (!hotLoopIds.contains(b.id) &&
              !loopVersioningResult.mustNotEvacFastBlocks.contains(b.id) &&
              !loopVersioningResult.mustNotMarkingFastBlocks.contains(b.id)) {
            coldBarrierBlocks += b.id
          }
        }
      }

      ctorFreshThisId = defn.name match {
        case nir.Global.Member(ClassRef(cls), sig)
            if sig.isCtor && !cls.isModule &&
              cls.parent.exists(_.name == nir.Rt.Object.name) =>
          insts.headOption.collect {
            case nir.Inst.Label(_, params) if params.nonEmpty => params.head.id
          }
        case _ => None
      }
    }

    // Identify nullable compressed/wide LVB loads (`nullComparedLocals`) that
    // are followed by at least one more safepoint-free LVB load in the same
    // block or along a single-predecessor forward continuation. Hoisting one
    // L1-hot `evacActive` load before `cbz enc` lets `cachedIsEvac` dominate
    // `doneL` and reuse the register across the entire safepoint-free chain
    // (e.g. enum dispatch chains and field-chasing switch handlers), while
    // keeping isolated `if (x != null)` checks zero-overhead on the null path.
    if (nullComparedLocals.nonEmpty) {
      def isLvbEligibleOp(id: nir.Local, op: nir.Op): Boolean =
        !nullCheckOnlyLocals.contains(id) && (op match {
          case nir.Op.Fieldload(ty, _, _) =>
            isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty)
          case nir.Op.Arrayload(ty, _, _) =>
            isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty)
          case nir.Op.Load(ty, ptr, _, _, _) =>
            isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty) &&
              !isModuleSlotPtr(ptr, defn.name)
          case nir.Op.AtomicLoad(ty, ptr, _) =>
            isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty) &&
              !isModuleSlotPtr(ptr, defn.name)
          case _ => false
        })

      def preservesEvacCache(inst: nir.Inst): Boolean = inst match {
        case _: nir.Inst.Label                  => true
        case nir.Inst.Let(_, op, nir.Next.None) =>
          op match {
            case nir.Op.Module(name) =>
              isConstantModule(name) || meta.usesInlineModuleLoads
            case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
              isReadOnlySafepointFreeIntrinsic(callee) ||
                programAnalysis.isSafepointFreeCallee(callee)
            case u: nir.Op.Unbox =>
              isSafepointFreeLoopUnbox(u)
            case op @ (_: nir.Op.Is | _: nir.Op.As) =>
              isSafepointFreeIsOrAs(op)
            case _: nir.Op.AtomicUpdate =>
              !meta.usesCompressedRefs
            case _ =>
              isSafepointFreePrimitiveOp(op)
          }
        case _: nir.Inst.Jump | _: nir.Inst.If | _: nir.Inst.Switch => true
        case _                                                      => false
      }

      val blkCount = cfg.all.size
      val blkHasPreSafepointLvb = mutable.Set.empty[nir.Local]
      val blkFullySafepointFree = mutable.Set.empty[nir.Local]
      val singlePredForwardSuccs = mutable.Map.empty[nir.Local, Seq[nir.Local]]

      cfg.all.foreach { b =>
        val eligibleBlk =
          !loopVersioningResult.mustNotEvacFastBlocks.contains(b.id) &&
            !coldBarrierBlocks.contains(b.id)
        if (eligibleBlk) {
          var sf = true
          var sawLvb = false
          val it = b.insts.iterator
          while (it.hasNext && sf) {
            val inst = it.next()
            inst match {
              case nir.Inst.Let(id, op, _) if isLvbEligibleOp(id, op) =>
                sawLvb = true
              case _ => ()
            }
            if (!preservesEvacCache(inst)) {
              sf = false
            }
          }
          if (sawLvb) blkHasPreSafepointLvb += b.id
          if (sf) {
            blkFullySafepointFree += b.id
            val succs = b.outEdges.collect {
              case e
                  if !e.next.isInstanceOf[nir.Next.Unwind] &&
                    !e.to.isEntry &&
                    e.to.inEdges.size == 1 &&
                    !isCycleBackedge(b.id, e.to.id) =>
                e.to.id
            }.distinct
            if (succs.nonEmpty) {
              singlePredForwardSuccs(b.id) = succs.toSeq
            }
          }
        }
      }

      val blkReachesLvb = mutable.Set.empty[nir.Local] ++= blkHasPreSafepointLvb
      var rChanged = true
      var rPass = 0
      while (rChanged && rPass < math.min(blkCount, 16)) {
        rChanged = false
        rPass += 1
        singlePredForwardSuccs.foreach {
          case (bid, succs) =>
            if (!blkReachesLvb.contains(bid) && succs.exists(blkReachesLvb.contains)) {
              blkReachesLvb += bid
              rChanged = true
            }
        }
      }

      cfg.all.foreach { b =>
        val eligibleBlk =
          !loopVersioningResult.mustNotEvacFastBlocks.contains(b.id) &&
            !coldBarrierBlocks.contains(b.id)
        if (eligibleBlk && b.insts.nonEmpty) {
          val succs = b.outEdges.collect {
            case e
                if !e.next.isInstanceOf[nir.Next.Unwind] &&
                  !e.to.isEntry &&
                  e.to.inEdges.size == 1 &&
                  !isCycleBackedge(b.id, e.to.id) =>
              e.to.id
          }
          var hasFollowingLvb =
            preservesEvacCache(b.insts.last) && succs.exists(blkReachesLvb.contains)
          var idx = b.insts.size - 2
          while (idx >= 0) {
            val inst = b.insts(idx)
            inst match {
              case nir.Inst.Let(id, op, unw) =>
                val isLvb = isLvbEligibleOp(id, op)
                if (isLvb && hasFollowingLvb && nullComparedLocals.contains(id)) {
                  hoistEvacForNullCheckLocals += id
                }
                if (unw != nir.Next.None || !preservesEvacCache(inst)) {
                  hasFollowingLvb = false
                } else if (isLvb) {
                  hasFollowingLvb = true
                }
              case _ =>
                if (!preservesEvacCache(inst)) hasFollowingLvb = false
            }
            idx -= 1
          }
        }
      }
    }
  }

  private def canonLocal(v: nir.Val): Option[nir.Local] = v match {
    case nir.Val.Local(id, _) => Some(localAliases.getOrElse(id, id))
    case _                    => None
  }

  private def isModuleSlotPtr(ptr: nir.Val, currentDefnName: nir.Global): Boolean =
    if (!platform.useHelixGCBarriers) false
    else
      ptr match {
        case nir.Val.Local(id, _) => moduleSlotLocals.contains(id)
        case nir.Val.Global(g, _) =>
          currentDefnName match {
            case nir.Global.Member(owner, sig) if sig.unmangled == nir.Sig.Generated("load") =>
              g == owner.member(nir.Sig.Generated("slot")) ||
                g == owner.member(nir.Sig.Generated("ready"))
            case _ => false
          }
        case _ => false
      }

  private def snapshotBlockState(): HelixBlockState =
    HelixBlockState(
      freshYoung = freshYoungObjects.toSet,
      freshSatbFree = freshSatbFreeObjects.toSet,
      ctorFreshThisActive = ctorFreshThisActive,
      freshUnescapedObjs = freshUnescapedObjs.toMap,
      freshUnescapedArrs = freshUnescapedArrs.toMap,
      safepointFreeLoadedRefs = safepointFreeLoadedRefs.toSet,
      safepointFreeDirectRefPtrs = safepointFreeDirectRefPtrs.toSet,
      cachedIsEvac = cachedIsEvac,
      cachedIsMarking = cachedIsMarking,
      cachedCardTableBias = cachedCardTableBias,
      knownFinalFields = knownFinalFields.toMap,
      knownMutableFields = knownMutableFields.toMap
    )

  def onBlockExit(block: Block): Unit = {
    if (platform.useHelixGCBarriers && currentBlockReachable) {
      if (freshUnescapedObjs.nonEmpty || freshUnescapedArrs.nonEmpty) {
        block.insts.lastOption.foreach {
          case nir.Inst.Jump(next) =>
            killUnescapedNextArgs(next)
          case nir.Inst.If(_, t, e) =>
            killUnescapedNextArgs(t)
            killUnescapedNextArgs(e)
          case nir.Inst.Switch(_, d, cases) =>
            killUnescapedNextArgs(d)
            cases.foreach(killUnescapedNextArgs)
          case nir.Inst.Ret(v) =>
            killUnescaped(v)
          case nir.Inst.Throw(v, unwind) =>
            killUnescaped(v)
            killUnescapedNextArgs(unwind)
          case _ => ()
        }
      }
      blockOutState(block) = snapshotBlockState()
    }
  }

  def recordBlockTerminatorIdx(block: Block, bufIdx: Int): Unit =
    if (platform.useHelixGCBarriers && currentBlockReachable) {
      blockTerminatorIdx(block) = bufIdx
    }

  def onBlockEnter(block: Block): Unit = {
    currentBlockId = block.id
    currentBlockReachable = true
    if (platform.useHelixGCBarriers) {
      restoreStateFromPredecessors(block)
      if (block.isEntry && ctorFreshThisId.isDefined) {
        ctorFreshThisActive = true
      }
    }
  }

  /** Enters `block`, restores intersected predecessor barrier state, and for strict forward CFG diamonds (e.g., `if (grow) arr = copyOf(arr); arr(i) = x`),
   *  synthesizes SSA block parameters for any non-volatile reference field loaded before the first safepoint/store in `block` whose value is already cached
   *  (with differing SSA locals) on every predecessor. Returns the extra block parameters to append to `block`'s label.
   */
  def onBlockEnterWithFieldPhis(
      block: Block,
      labelPositions: nir.LocalMap[Int]
  )(implicit fresh: nir.Fresh): Seq[nir.Val.Local] = {
    onBlockEnter(block)
    if (!platform.useHelixGCBarriers ||
        block.isEntry ||
        block.inEdges.size < 2 ||
        safepointFreeLoopHeaders.contains(block)) {
      return Nil
    }
    if (!labelPositions.contains(block.id)) return Nil
    val blockPos = labelPositions(block.id)

    val predBlocks = new mutable.ArrayBuffer[Block](block.inEdges.size)
    val seenPreds = mutable.Set.empty[nir.Local]
    val eit = block.inEdges.iterator
    while (eit.hasNext) {
      val edge = eit.next()
      if (edge.next.isInstanceOf[nir.Next.Unwind]) return Nil
      if (!labelPositions.contains(edge.from.id)) return Nil
      val fromPos = labelPositions(edge.from.id)
      if (fromPos >= blockPos) return Nil
      if (!blockOutState.contains(edge.from) ||
          !blockTerminatorIdx.contains(edge.from)) {
        return Nil
      }
      if (seenPreds.add(edge.from.id)) {
        predBlocks += edge.from
      }
    }
    if (predBlocks.size < 2) return Nil

    val extraParams = mutable.ArrayBuffer.empty[nir.Val.Local]
    val blockAliases = mutable.LongMap.empty[nir.Local]
    def resolveInBlock(v: nir.Val): Option[nir.Local] = v match {
      case nir.Val.Local(id, _) =>
        val a = blockAliases.getOrElse(id.id, id)
        Some(localAliases.getOrElse(a, a))
      case _ => None
    }

    var mutableStopped = false
    var scanStopped = false
    val strictFinal = meta.config.semanticsConfig.finalFields.isStrict
    val relaxedFinal = meta.config.semanticsConfig.finalFields.isRelaxed
    val iit = block.insts.iterator
    while (iit.hasNext && !scanStopped && extraParams.size < 4) {
      iit.next() match {
        case _: nir.Inst.Label            => ()
        case nir.Inst.Let(id, op, unwind) =>
          if (unwind != nir.Next.None) {
            scanStopped = true
          } else {
            op match {
              case nir.Op.Copy(src) =>
                resolveInBlock(src).foreach(c => blockAliases(id.id) = c)
              case nir.Op.Conv(nir.Conv.Bitcast, _, src) =>
                resolveInBlock(src).foreach(c => blockAliases(id.id) = c)
              case nir.Op.Fieldload(ty, obj, fieldName) =>
                meta.analysis.infos.get(fieldName) match {
                  case Some(f: Field) =>
                    if (f.attrs.isVolatile) {
                      mutableStopped = true
                    } else {
                      val needsFinalFence =
                        f.attrs.isFinal &&
                          (strictFinal || (f.attrs.isSafePublish && relaxedFinal))
                      val canTryPhi =
                        !nullCheckOnlyLocals.contains(id) &&
                          isHelixReferenceType(ty) &&
                          !programAnalysis.isImmortalOrOffHeapType(ty) &&
                          !isBoxedPtrType(ty) &&
                          (f.attrs.isFinal ||
                          (!mutableStopped && !methodFieldAddrTaken.contains(fieldName)))
                      var alreadyCachedOrSynthesized = false
                      if (canTryPhi) {
                        resolveInBlock(obj).foreach { objCanon =>
                          val key = (objCanon, fieldName)
                          val targetMap =
                            if (f.attrs.isFinal) knownFinalFields
                            else knownMutableFields
                          targetMap.get(key) match {
                            case Some(existing) if isCacheCompatibleRefType(existing.ty, ty) =>
                              alreadyCachedOrSynthesized = true
                            case Some(_) =>
                              // Mismatched existing cache type: `lookupCachedFinalField`
                              // will miss, so do not claim a hit or suppress a strict
                              // final-field Acquire fence invalidation.
                              ()
                            case None =>
                              var allHave = true
                              var idx = 0
                              while (idx < predBlocks.size && allHave) {
                                val st = blockOutState(predBlocks(idx))
                                val m =
                                  if (f.attrs.isFinal) st.knownFinalFields
                                  else st.knownMutableFields
                                m.get(key) match {
                                  case Some(v: nir.Val.Local) if isCacheCompatibleRefType(v.ty, ty) =>
                                    ()
                                  case _ => allHave = false
                                }
                                idx += 1
                              }
                              if (allHave) {
                                val phiVal = nir.Val.Local(fresh(), ty)
                                extraParams += phiVal
                                targetMap(key) = phiVal
                                alreadyCachedOrSynthesized = true
                                var pIdx = 0
                                while (pIdx < predBlocks.size) {
                                  val pred = predBlocks(pIdx)
                                  val st = blockOutState(pred)
                                  val v = (if (f.attrs.isFinal) st.knownFinalFields
                                           else st.knownMutableFields) (key)
                                  val tIdx = blockTerminatorIdx(pred).toLong
                                  pendingFieldPhiTermArgs
                                    .getOrElseUpdate(tIdx, mutable.Map.empty)
                                    .getOrElseUpdate(
                                      block.id,
                                      mutable.ArrayBuffer.empty
                                    ) += v
                                  pIdx += 1
                                }
                              }
                          }
                        }
                      }
                      if (needsFinalFence && !alreadyCachedOrSynthesized) {
                        mutableStopped = true
                      }
                    }
                  case _ =>
                    scanStopped = true
                }
              case nir.Op.Load(_, _, ordOpt, _, _) =>
                if (ordOpt.exists(o =>
                      o != nir.MemoryOrder.Unordered &&
                        o != nir.MemoryOrder.Monotonic
                    )) {
                  mutableStopped = true
                }
              case nir.Op.Call(_, nir.Val.Global(callee, _), _) if isReadOnlySafepointFreeIntrinsic(callee) =>
                if (externName(callee).contains("scalanative_atomic_thread_fence")) {
                  mutableStopped = true
                }
              case _: nir.Op.Conv | _: nir.Op.Bin | _: nir.Op.Comp | _: nir.Op.Arrayload | _: nir.Op.Arraylength | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf |
                  _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Method | _: nir.Op.Field | _: nir.Op.Elem =>
                ()
              case op @ (_: nir.Op.Is | _: nir.Op.As) if isSafepointFreeIsOrAs(op) =>
                ()
              case nir.Op.Module(name) if meta.analysis.infos.get(name).exists {
                    case cls: Class => cls.isConstantModule
                    case _          => false
                  } =>
                ()
              case _ =>
                scanStopped = true
            }
          }
        case _ =>
          scanStopped = true
      }
    }
    extraParams.toSeq
  }

  /** Appends synthesized field-cache phi arguments to recorded predecessor terminators before `onInst` and `eliminateDeadCode`. */
  def patchPendingFieldPhiTerminators(insts: Seq[nir.Inst]): Seq[nir.Inst] = {
    if (pendingFieldPhiTermArgs.isEmpty) return insts
    def patchNext(
        next: nir.Next,
        targetMap: mutable.Map[nir.Local, mutable.ArrayBuffer[nir.Val]]
    ): nir.Next = next match {
      case nir.Next.Label(target, args) =>
        targetMap.get(target) match {
          case Some(extra) => nir.Next.Label(target, args ++ extra)
          case None        => next
        }
      case nir.Next.Case(v, inner) =>
        nir.Next.Case(v, patchNext(inner, targetMap))
      case other => other
    }
    val out = new Array[nir.Inst](insts.size)
    var i = 0
    val it = insts.iterator
    while (it.hasNext) {
      val inst = it.next()
      out(i) = pendingFieldPhiTermArgs.get(i.toLong) match {
        case Some(targetMap) =>
          inst match {
            case j @ nir.Inst.Jump(next) =>
              nir.Inst.Jump(patchNext(next, targetMap))(j.pos)
            case b @ nir.Inst.If(cond, thenp, elsep) =>
              nir.Inst.If(
                cond,
                patchNext(thenp, targetMap),
                patchNext(elsep, targetMap)
              )(b.pos)
            case s @ nir.Inst.Switch(value, default, cases) =>
              nir.Inst.Switch(
                value,
                patchNext(default, targetMap),
                cases.map(patchNext(_, targetMap))
              )(s.pos)
            case other => other
          }
        case None => inst
      }
      i += 1
    }
    out.toSeq
  }

  def onUnreachableBlock(): Unit = {
    currentBlockId = nir.Local(-1)
    currentBlockReachable = false
    if (platform.useHelixGCBarriers) {
      clearSafepointState()
      freshUnescapedObjs.clear()
      freshUnescapedArrs.clear()
    }
  }

  private def restoreStateFromPredecessors(block: Block): Unit = {
    clearSafepointState()
    freshUnescapedObjs.clear()
    freshUnescapedArrs.clear()
    if (block.isEntry || block.inEdges.isEmpty) return
    val loopInfo = safepointFreeLoopHeaders.get(block)
    val edges = block.inEdges
    var firstState: HelixBlockState = null
    val predStates = new mutable.ArrayBuffer[HelixBlockState](edges.size)
    val it = edges.iterator
    while (it.hasNext) {
      val edge = it.next()
      if (edge.next.isInstanceOf[nir.Next.Unwind]) return
      val isSafepointFreeBackedge =
        loopInfo.exists { case (body, _) => body.contains(edge.from) }
      if (!isSafepointFreeBackedge) {
        blockOutState.get(edge.from) match {
          case Some(st) =>
            if (firstState == null) firstState = st
            predStates += st
          case None =>
            // Backedge or not-yet-lowered predecessor -> reset conservatively
            return
        }
      }
    }
    if (firstState == null) return

    // Intersect freshYoung across all forward predecessors
    if (firstState.freshYoung.nonEmpty) {
      firstState.freshYoung.foreach { id =>
        var allHave = true
        var i = 1
        while (i < predStates.size && allHave) {
          if (!predStates(i).freshYoung.contains(id)) allHave = false
          i += 1
        }
        if (allHave) freshYoungObjects += id
      }
    }

    // Intersect freshSatbFree across all forward predecessors
    if (firstState.freshSatbFree.nonEmpty) {
      firstState.freshSatbFree.foreach { id =>
        var allHave = true
        var i = 1
        while (i < predStates.size && allHave) {
          if (!predStates(i).freshSatbFree.contains(id)) allHave = false
          i += 1
        }
        if (allHave) freshSatbFreeObjects += id
      }
    }

    // Intersect ctorFreshThisActive across all forward non-loop predecessors
    if (loopInfo.isEmpty && firstState.ctorFreshThisActive) {
      var allCtorFresh = true
      var i = 1
      while (i < predStates.size && allCtorFresh) {
        if (!predStates(i).ctorFreshThisActive) allCtorFresh = false
        i += 1
      }
      ctorFreshThisActive = allCtorFresh
    }

    // Intersect unescaped fresh objects/arrays across acyclic forward
    // predecessors (union of written slots so a slot is guaranteed `null` iff
    // no incoming path wrote it). Never carry across loop backedges.
    val isLoopHdr =
      loopInfo.isDefined ||
        block.inEdges.exists(e => isCycleBackedge(e.from.id, block.id))
    if (!isLoopHdr) {
      if (firstState.freshUnescapedObjs.nonEmpty) {
        firstState.freshUnescapedObjs.foreach {
          case (id, w0) =>
            var allHave = true
            var acc = w0
            var i = 1
            while (i < predStates.size && allHave) {
              predStates(i).freshUnescapedObjs.get(id) match {
                case Some(wi) => acc = acc ++ wi
                case None     => allHave = false
              }
              i += 1
            }
            if (allHave) freshUnescapedObjs(id) = acc
        }
      }
      if (firstState.freshUnescapedArrs.nonEmpty) {
        firstState.freshUnescapedArrs.foreach {
          case (id, w0) =>
            var allHave = true
            var acc = w0
            var i = 1
            while (i < predStates.size && allHave) {
              predStates(i).freshUnescapedArrs.get(id) match {
                case Some(wi) => acc = acc ++ wi
                case None     => allHave = false
              }
              i += 1
            }
            if (allHave) freshUnescapedArrs(id) = acc
        }
      }
    }

    // Intersect safepointFreeLoadedRefs across all forward predecessors
    if (firstState.safepointFreeLoadedRefs.nonEmpty) {
      firstState.safepointFreeLoadedRefs.foreach { id =>
        var allHave = true
        var i = 1
        while (i < predStates.size && allHave) {
          if (!predStates(i).safepointFreeLoadedRefs.contains(id))
            allHave = false
          i += 1
        }
        if (allHave) safepointFreeLoadedRefs += id
      }
    }

    // Intersect safepointFreeDirectRefPtrs across all forward predecessors
    if (firstState.safepointFreeDirectRefPtrs.nonEmpty) {
      firstState.safepointFreeDirectRefPtrs.foreach { id =>
        var allHave = true
        var i = 1
        while (i < predStates.size && allHave) {
          if (!predStates(i).safepointFreeDirectRefPtrs.contains(id))
            allHave = false
          i += 1
        }
        if (allHave) safepointFreeDirectRefPtrs += id
      }
    }

    // Preserve cachedIsEvac iff every predecessor shares the exact same SSA value
    firstState.cachedIsEvac.foreach { v =>
      var allSame = true
      var i = 1
      while (i < predStates.size && allSame) {
        if (!predStates(i).cachedIsEvac.contains(v)) allSame = false
        i += 1
      }
      if (allSame) cachedIsEvac = Some(v)
    }

    // Preserve cachedIsMarking iff every predecessor shares the exact same SSA value
    firstState.cachedIsMarking.foreach { v =>
      var allSame = true
      var i = 1
      while (i < predStates.size && allSame) {
        if (!predStates(i).cachedIsMarking.contains(v)) allSame = false
        i += 1
      }
      if (allSame) cachedIsMarking = Some(v)
    }

    // Preserve cachedCardTableBias iff every predecessor shares the exact same SSA value
    firstState.cachedCardTableBias.foreach { v =>
      var allSame = true
      var i = 1
      while (i < predStates.size && allSame) {
        if (!predStates(i).cachedCardTableBias.contains(v)) allSame = false
        i += 1
      }
      if (allSame) cachedCardTableBias = Some(v)
    }

    // Intersect knownFinalFields & knownMutableFields iff every predecessor maps (obj, field) to the exact same SSA value
    val loopWritesHeap = loopInfo.exists(_._2)
    if (!loopWritesHeap && firstState.knownFinalFields.nonEmpty) {
      firstState.knownFinalFields.foreach {
        case (k, v) =>
          var allSame = true
          var i = 1
          while (i < predStates.size && allSame) {
            if (!predStates(i).knownFinalFields.get(k).contains(v))
              allSame = false
            i += 1
          }
          if (allSame) knownFinalFields(k) = v
      }
    }
    if (loopInfo.isEmpty && firstState.knownMutableFields.nonEmpty) {
      firstState.knownMutableFields.foreach {
        case (k, v) =>
          var allSame = true
          var i = 1
          while (i < predStates.size && allSame) {
            if (!predStates(i).knownMutableFields.get(k).contains(v))
              allSame = false
            i += 1
          }
          if (allSame) knownMutableFields(k) = v
      }
    }
  }

  /** Updates Helix safepoint-free dataflow state (fresh young objects, cached evac/marking flags, known final fields, and SSA aliases) after `op`.
   */
  def trackStateAfterOp(
      n: nir.Local,
      op: nir.Op,
      currentDefnName: nir.Global
  ): Unit =
    op match {
      case nir.Op.Classalloc(ClassRef(cls), None) =>
        clearSafepointState()
        freshSatbFreeObjects += n
        freshUnescapedObjs(n) = Set.empty
        if (!HelixLoweringAnalysis.isModuleLoadClassAlloc(cls, currentDefnName) &&
            !programAnalysis.isOffHeapPinnedClass(cls.name)) {
          // Non-TLAB large Classalloc pre-dirties cards in
          // `recordAllocationPublish` before returning, so initializing stores
          // prior to the next safepoint safely elide post-write card marks.
          freshYoungObjects += n
        }
      case _: nir.Op.Stackalloc =>
        stackallocAliases += n
        mayBeStackallocAliases += n
      case arrOp: nir.Op.Arrayalloc =>
        clearSafepointState()
        if (isFreshArrayAlloc(arrOp)) {
          freshSatbFreeObjects += n
          if (arrOp.zone.isEmpty && !arrOp.init.isInstanceOf[nir.Val.ArrayValue]) {
            freshUnescapedArrs(n) = Set.empty
          }
          // Humongous/direct Arrayalloc pre-dirties cards in
          // `recordAllocationPublish` before returning, so dynamic-length fresh
          // array initializations safely elide post-write card marks.
          // Compressed-ref ArrayValue literals route through
          // `ObjectArray.snapshot`'s yieldpoint-bearing loop and are excluded
          // by `isFreshArrayAlloc`.
          freshYoungObjects += n
        }
      case nir.Op.Call(ty, nir.Val.Global(callee, _), args) =>
        args.foreach(killUnescaped)
        val (allocSatb, allocYoung) = allocCallFreshness(callee, args)
        if (allocSatb) {
          clearSafepointState()
          freshSatbFreeObjects += n
          if (allocYoung) freshYoungObjects += n
        } else if (programAnalysis.freshSatbFreeReturnMethods.contains(callee)) {
          clearSafepointState()
          freshSatbFreeObjects += n
          if (programAnalysis.freshYoungReturnMethods.contains(callee)) {
            freshYoungObjects += n
          }
        } else if (isReadOnlySafepointFreeIntrinsic(callee)) {
          if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
              args.exists(v => canonLocal(v) == ctorFreshThisId)) {
            ctorFreshThisActive = false
          }
          // Pure read-only O(1) intrinsic (no C-ABI register clobber):
          // preserves all safepoint-free state including cached flags and
          // known final fields. Clear mutable field cache on explicit atomic
          // thread fences to preserve JMM visibility ordering. Record constant
          // C11 atomic memory orders so atomic_{load,store}_explicit_ref can
          // inline native LLVM atomics.
          externName(callee).foreach { nm =>
            if (nm == "scalanative_atomic_thread_fence") {
              knownMutableFields.clear()
            } else {
              AtomicMemoryOrderExterns.get(nm).foreach { ord =>
                atomicMemoryOrders(n) = ord
              }
            }
          }
        } else if (programAnalysis.isSafepointFreeCallee(callee)) {
          if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
              args.exists(v => canonLocal(v) == ctorFreshThisId)) {
            ctorFreshThisActive = false
          }
          // Safepoint-free helper call (e.g. clone_barrier or acyclic Scala
          // leaf): preserve fresh-allocation SATB/card elision (zero extra
          // live values) while clearing cached flags/bases/final fields and
          // loaded-ref encode-pin elision so callers never spill callee-saved
          // registers or rely on cross-call load provenance.
          cachedIsEvac = None
          cachedIsMarking = None
          cachedCardTableBias = None
          safepointFreeLoadedRefs.clear()
          safepointFreeDirectRefPtrs.clear()
          rawPtrLoadSlots.clear()
          knownFinalFields.clear()
          knownMutableFields.clear()
        } else {
          clearSafepointState()
        }
        if (ty.ret == nir.Type.Ptr) {
          mayBeStackallocAliases += n
          val isAlreadyResolvedPtrRet =
            allocSatb ||
              (callee match {
                case nir.Global.Member(_, sig) => sig == Lower.ObjectRttiName.sig
                case _                         => false
              }) ||
              externName(callee).exists { nm =>
                nm == "scalanative_GC_helix_alloc_immortal" ||
                nm == "scalanative_GC_helix_alloc_pinned" ||
                nm == "scalanative_GC_helix_alloc_blob_array" ||
                nm == GCHelixWeakRefGetName ||
                HelixAtomicLoadNames.contains(nm) ||
                HelixAtomicExchangeNames.contains(nm) ||
                HelixAtomicRefLoadNames.contains(nm) ||
                HelixAtomicRefExchangeNames.contains(nm)
              }
          if (isAlreadyResolvedPtrRet) {
            safepointFreeDirectRefPtrs += n
          }
        }
      case nir.Op.Call(ty, ptr, args) =>
        killUnescaped(ptr)
        args.foreach(killUnescaped)
        clearSafepointState()
        if (ty.ret == nir.Type.Ptr) {
          mayBeStackallocAliases += n
        }
      case nir.Op.Copy(v) =>
        propagateAlias(n, v)
      case nir.Op.Conv(nir.Conv.Bitcast, dstTy, v) =>
        if (dstTy == nir.Type.Ptr) {
          killUnescaped(v)
        }
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            dstTy == nir.Type.Ptr && canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        if (dstTy == nir.Type.Ptr && isHelixReferenceType(v.ty)) {
          rawPtrBaseObj(n) = v
          safepointFreeDirectRefPtrs += n
        }
        propagateAlias(n, v, preserveRawPtrState = dstTy == nir.Type.Ptr)
      case asOp @ nir.Op.As(_, v) =>
        if (!isSafepointFreeIsOrAs(asOp)) {
          clearSafepointState()
        }
        propagateAlias(n, v, preserveRawPtrState = false)
      case isOp: nir.Op.Is =>
        if (!isSafepointFreeIsOrAs(isOp)) {
          clearSafepointState()
        }
      case nir.Op.Module(name) if meta.analysis.infos.get(name).exists {
            case cls: Class => cls.isConstantModule
            case _          => false
          } =>
        ()
      case _: nir.Op.Module =>
        pendingInlineModuleEvac match {
          case Some(preserved) =>
            pendingInlineModuleEvac = None
            cachedIsEvac = Some(preserved)
          case None =>
            clearSafepointState()
        }
      case nir.Op.Lambda(_, _, captures) =>
        captures.foreach(killUnescaped)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            captures.exists(v => canonLocal(v) == ctorFreshThisId)) {
          ctorFreshThisActive = false
        }
      case nir.Op.Dynmethod(obj, _) =>
        killUnescaped(obj)
        clearSafepointState()
      case nir.Op.Store(_, ptr, v, _, _, _) =>
        killUnescaped(ptr)
        killUnescaped(v)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        knownFinalFields.clear()
        knownMutableFields.clear()
        rawPtrLoadSlots.clear()
      case nir.Op.AtomicStore(_, ptr, v, _) =>
        killUnescaped(ptr)
        killUnescaped(v)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        // Inline NIR atomic stores are safepoint-free and emit no C-ABI calls,
        // so dominating `cachedIsEvac` / `cachedIsMarking` / `cachedCardTableBias`
        // stay valid; fallback `GCHelixAtomicStoreRef` clears them explicitly in
        // `tryGenAtomicStoreWithBarriers`.
        knownFinalFields.clear()
        knownMutableFields.clear()
        rawPtrLoadSlots.clear()
      case nir.Op.CmpXchg(_, ptr, _, v, _, _, _) =>
        killUnescaped(ptr)
        killUnescaped(v)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        // Runtime CAS helpers clobber caller-saved registers, so clear cached
        // phase flags and card bias while preserving fresh-allocation elision.
        clearCachedBarriers()
        knownFinalFields.clear()
        knownMutableFields.clear()
        rawPtrLoadSlots.clear()
      case nir.Op.AtomicUpdate(_, ty, ptr, v, _) =>
        killUnescaped(ptr)
        killUnescaped(v)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        // Wide inline `AtomicUpdate` is safepoint-free with no C-ABI calls;
        // compressed fallback `GCHelixAtomicExchangeRef` clears cached barriers
        // explicitly in `tryGenAtomicUpdateWithBarriers`.
        knownFinalFields.clear()
        knownMutableFields.clear()
        rawPtrLoadSlots.clear()
        if (ty == nir.Type.Ptr) {
          mayBeStackallocAliases += n
          if (!isStackallocSlotPtr(ptr) && !isModuleSlotPtr(ptr, currentDefnName)) {
            safepointFreeDirectRefPtrs += n
          }
        }
      case nir.Op.Fieldstore(_, obj, name, v) =>
        killUnescaped(v)
        canonLocal(obj).foreach { id =>
          freshUnescapedObjs.get(id).foreach { written =>
            freshUnescapedObjs(id) = written + name
          }
        }
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        rawPtrLoadSlots.clear()
      case nir.Op.Arraystore(_, arr, idx, v) =>
        killUnescaped(v)
        canonLocal(arr).foreach { id =>
          freshUnescapedArrs.get(id).foreach { written =>
            idx match {
              case nir.Val.Int(k) => freshUnescapedArrs(id) = written + k
              case _              => freshUnescapedArrs.remove(id)
            }
          }
        }
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        rawPtrLoadSlots.clear()
      case nir.Op.Varstore(_, v) =>
        killUnescaped(v)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(v) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        rawPtrLoadSlots.clear()
      case nir.Op.Field(obj, _) =>
        killUnescaped(obj)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(obj) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        fieldPtrLocals += n
        if (isHelixReferenceType(obj.ty)) {
          rawPtrBaseObj(n) = obj
        }
        if (canonLocal(obj).exists(stackallocAliases.contains))
          stackallocAliases += n
        if (isMayBeStackallocVal(obj)) mayBeStackallocAliases += n
      case nir.Op.Elem(_, ptr, _) =>
        killUnescaped(ptr)
        if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
            canonLocal(ptr) == ctorFreshThisId) {
          ctorFreshThisActive = false
        }
        if (isHelixReferenceType(ptr.ty)) {
          rawPtrBaseObj(n) = ptr
        } else {
          canonLocal(ptr).flatMap(rawPtrBaseObj.get).foreach(rawPtrBaseObj(n) = _)
        }
        if (canonLocal(ptr).exists(stackallocAliases.contains))
          stackallocAliases += n
        if (isMayBeStackallocVal(ptr)) mayBeStackallocAliases += n
      case nir.Op.Insert(_, v, _) =>
        killUnescaped(v)
        clearSafepointState()
      case nir.Op.Box(_, v) =>
        killUnescaped(v)
        clearSafepointState()
      case nir.Op.Unbox(_, v) =>
        killUnescaped(v)
        clearSafepointState()
      case nir.Op.Conv(conv, _, v) if conv != nir.Conv.Bitcast =>
        if (conv == nir.Conv.Ptrtoint) {
          killUnescaped(v)
          if (ctorFreshThisActive && ctorFreshThisId.isDefined &&
              canonLocal(v) == ctorFreshThisId) {
            ctorFreshThisActive = false
          }
        }
        mayBeStackallocAliases += n
      case nir.Op.Load(ty, _, ordOpt, _, _) =>
        if (ty == nir.Type.Ptr) {
          mayBeStackallocAliases += n
        }
        if (ordOpt.exists(o => o != nir.MemoryOrder.Unordered && o != nir.MemoryOrder.Monotonic)) {
          knownMutableFields.clear()
        }
      case nir.Op.AtomicLoad(ty, ptr, _) =>
        knownMutableFields.clear()
        if (ty == nir.Type.Ptr) {
          mayBeStackallocAliases += n
          if (!isStackallocSlotPtr(ptr) && !isModuleSlotPtr(ptr, currentDefnName)) {
            safepointFreeDirectRefPtrs += n
          }
        }
      case _: nir.Op.AtomicFence =>
        knownMutableFields.clear()
      case nir.Op.Fieldload(_, _, name) =>
        meta.analysis.infos.get(name) match {
          case Some(f: Field) if f.attrs.isVolatile =>
            knownMutableFields.clear()
          case _ => ()
        }
      case vl: nir.Op.Varload if vl.resty == nir.Type.Ptr =>
        mayBeStackallocAliases += n
      case _: nir.Op.Conv | _: nir.Op.Bin | _: nir.Op.Comp | _: nir.Op.Arrayload | _: nir.Op.Arraylength | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf |
          _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Method =>
        ()
      case _ =>
        clearSafepointState()
    }

  private def propagateAlias(
      n: nir.Local,
      v: nir.Val,
      preserveRawPtrState: Boolean = true
  ): Unit =
    canonLocal(v).foreach { canon =>
      localAliases(n) = canon
      atomicMemoryOrders.get(canon).foreach(atomicMemoryOrders(n) = _)
      if (fieldPtrLocals.contains(canon)) {
        fieldPtrLocals += n
      }
      if (freshYoungObjects.contains(canon)) {
        freshYoungObjects += n
      }
      if (freshSatbFreeObjects.contains(canon)) {
        freshSatbFreeObjects += n
      }
      if (safepointFreeLoadedRefs.contains(canon)) {
        safepointFreeLoadedRefs += n
      }
      if (preserveRawPtrState && v.ty == nir.Type.Ptr) {
        if (safepointFreeDirectRefPtrs.contains(canon)) {
          safepointFreeDirectRefPtrs += n
        }
        rawPtrLoadSlots.get(canon).foreach(rawPtrLoadSlots(n) = _)
      }
      if (stackallocAliases.contains(canon)) {
        stackallocAliases += n
      }
      if (precomputedStackLocals.contains(canon)) {
        precomputedStackLocals += n
      }
      if (mayBeStackallocAliases.contains(canon)) {
        mayBeStackallocAliases += n
      }
      rawPtrBaseObj.get(canon).foreach(rawPtrBaseObj(n) = _)
      if (ptrtointRefLocals.contains(canon)) {
        ptrtointRefLocals += n
      }
    }

  def finalFieldCacheKey(
      n: nir.Local,
      ty: nir.Type,
      obj: nir.Val,
      field: Field,
      allowFinalCache: Boolean
  ): Option[nir.Local] = {
    val cacheRef =
      platform.useHelixGCBarriers && allowFinalCache &&
        isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty) &&
        !nullCheckOnlyLocals.contains(n) &&
        !loopVersioningResult.fastCompressedRawEncLoads.contains(n) &&
        !field.attrs.isVolatile &&
        (field.attrs.isFinal || !methodFieldAddrTaken.contains(field.name))
    if (cacheRef) canonLocal(obj) else None
  }

  private def isCacheCompatibleRefType(
      actualTy: nir.Type,
      expectedTy: nir.Type
  ): Boolean =
    if (actualTy == expectedTy) true
    else
      (actualTy, expectedTy) match {
        case (
              nir.Type.Ref(aName, aExact, aNullable),
              nir.Type.Ref(eName, eExact, eNullable)
            )
            if aName == eName &&
              !isBoxedPtrType(actualTy) && !isBoxedPtrType(expectedTy) =>
          (eNullable || !aNullable) && (!eExact || aExact)
        case (
              nir.Type.Array(aElem, aNullable),
              nir.Type.Array(eElem, eNullable)
            ) if aElem == eElem =>
          eNullable || !aNullable
        case (
              nir.Type.Array(p: nir.Type.PrimitiveKind, aNullable),
              nir.Type.Ref(eName, _, eNullable)
            ) if nir.Type.typeToArray.get(p).contains(eName) =>
          eNullable || !aNullable
        case (
              nir.Type.Ref(aName, _, aNullable),
              nir.Type.Array(p: nir.Type.PrimitiveKind, eNullable)
            ) if nir.Type.typeToArray.get(p).contains(aName) =>
          eNullable || !aNullable
        case _ => false
      }

  def lookupCachedFinalField(
      objCanon: Option[nir.Local],
      name: nir.Global.Member,
      ty: nir.Type
  ): Option[nir.Val] =
    objCanon
      .flatMap(id =>
        knownFinalFields
          .get((id, name))
          .orElse(knownMutableFields.get((id, name)))
      )
      .filter(v => isCacheCompatibleRefType(v.ty, ty))

  def isMayBeStackallocVal(v: nir.Val): Boolean =
    v.ty == nir.Type.Ptr || canonLocal(v).exists(mayBeStackallocAliases.contains)

  def onCachedFinalFieldHit(n: nir.Local, cachedVal: nir.Val): Unit =
    propagateAlias(n, cachedVal)

  def recordFinalFieldLoad(
      objCanon: Option[nir.Local],
      name: nir.Global.Member,
      field: Field,
      n: nir.Local,
      ty: nir.Type
  ): Unit =
    // Never cache an unpinned intra-block load into `knownFinalFields` /
    // `knownMutableFields`: reusing it later could extend the unpinned decoded
    // register across a subsequent safepoint.
    if (!sameBlockSafepointFreeLocals.contains(n) &&
        !loopVersioningResult.fastCompressedRawEncLoads.contains(n)) {
      objCanon.foreach { id =>
        if (field.attrs.isFinal) {
          knownFinalFields((id, name)) = nir.Val.Local(n, ty)
        } else {
          knownMutableFields((id, name)) = nir.Val.Local(n, ty)
        }
      }
    }

  def fieldStoreHints(
      obj: nir.Val,
      name: nir.Global.Member,
      forceStackAlloc: Boolean = false,
      value: nir.Val = nir.Val.Null
  ): StoreBarrierHints = {
    if (!platform.useHelixGCBarriers) return StoreBarrierHints.Default
    val objCanon = canonLocal(obj)
    val isStackallocObj = forceStackAlloc || objCanon.exists(stackallocAliases.contains)
    val elideCardMark =
      isStackallocObj || objCanon.exists(freshYoungObjects.contains)
    val isCtorFreshThisField =
      ctorFreshThisActive &&
        ctorFreshThisId.isDefined &&
        objCanon == ctorFreshThisId
    val selfStoreMayBranchCompress =
      meta.usesCompressedRefs &&
        programAnalysis.hasOffHeapDynamicObjects &&
        objCanon.isDefined &&
        canonLocal(value) == objCanon &&
        !isGuaranteedHeapOnlyField(name) &&
        !programAnalysis.isGuaranteedHeapOnlyType(value.ty)
    val isUnescapedNullField =
      !selfStoreMayBranchCompress &&
        objCanon.exists(id => freshUnescapedObjs.get(id).exists(written => !written.contains(name)))
    val elideSatb =
      isStackallocObj || elideCardMark ||
        objCanon.exists(freshSatbFreeObjects.contains) ||
        isCtorFreshThisField || isUnescapedNullField
    val guaranteedInHeap =
      if (isStackallocObj) false
      else
        name match {
          case FieldRef(cls: Class, _) =>
            programAnalysis.isGuaranteedInHeapClass(cls)
          case _ => false
        }
    StoreBarrierHints(objCanon, elideSatb, elideCardMark, guaranteedInHeap)
  }

  def clearMutableFieldCache(): Unit =
    knownMutableFields.clear()

  def onFieldStoreComplete(
      hints: StoreBarrierHints,
      name: nir.Global.Member,
      field: Field,
      ty: nir.Type,
      value: nir.Val
  ): Unit = {
    if (!platform.useHelixGCBarriers) return
    def isCacheSafeLocal(id: nir.Local): Boolean =
      !nullCheckOnlyLocals.contains(id) &&
        !sameBlockSafepointFreeLocals.contains(id) &&
        !compressedRawEncByLoadId.contains(id) &&
        !loopVersioningResult.fastCompressedRawEncLoads.contains(id)
    if (field.attrs.isFinal) {
      // Invalidate any cached reads of `name` across all aliases (handles
      // constructor initialization before forwarding fresh stores).
      if (knownFinalFields.nonEmpty) {
        knownFinalFields --=
          knownFinalFields.keysIterator.filter(_._2 == name).toList
      }
      if (hints.elideSatb && !field.attrs.isVolatile &&
          isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty)) {
        (hints.objCanon, value) match {
          case (Some(id), v @ nir.Val.Local(vid, vTy)) if isCacheCompatibleRefType(vTy, ty) =>
            val rootId = canonLocal(v).getOrElse(vid)
            if (isCacheSafeLocal(vid) && isCacheSafeLocal(rootId)) {
              knownFinalFields((id, name)) = v
            }
          case _ => ()
        }
      }
    } else if (field.attrs.isVolatile) {
      knownMutableFields.clear()
    } else {
      if (knownMutableFields.nonEmpty) {
        knownMutableFields --=
          knownMutableFields.keysIterator.filter(_._2 == name).toList
      }
      if (!methodFieldAddrTaken.contains(name) &&
          isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty)) {
        (hints.objCanon, value) match {
          case (Some(id), v @ nir.Val.Local(vid, vTy)) if isCacheCompatibleRefType(vTy, ty) =>
            val rootId = canonLocal(v).getOrElse(vid)
            if (isCacheSafeLocal(vid) && isCacheSafeLocal(rootId)) {
              knownMutableFields((id, name)) = v
            }
          case _ => ()
        }
      }
    }
  }

  def arrayStoreHints(
      arr: nir.Val,
      idx: nir.Val,
      value: nir.Val = nir.Val.Null
  ): StoreBarrierHints = {
    if (!platform.useHelixGCBarriers) return StoreBarrierHints.Default
    val arrCanon = canonLocal(arr)
    val elideCardMark = arrCanon.exists(freshYoungObjects.contains)
    val selfStoreMayBranchCompress =
      meta.usesCompressedRefs &&
        programAnalysis.hasOffHeapDynamicObjects &&
        arrCanon.isDefined &&
        canonLocal(value) == arrCanon &&
        !programAnalysis.isGuaranteedHeapOnlyType(value.ty)
    val isUnescapedNullElem =
      if (selfStoreMayBranchCompress) false
      else
        idx match {
          case nir.Val.Int(k) =>
            arrCanon.exists(id => freshUnescapedArrs.get(id).exists(written => !written.contains(k)))
          case _ => false
        }
    val elideSatb =
      elideCardMark || arrCanon.exists(freshSatbFreeObjects.contains) ||
        isUnescapedNullElem
    StoreBarrierHints(
      arrCanon,
      elideSatb,
      elideCardMark,
      !programAnalysis.hasZoneAllocatedRefArray
    )
  }

  def isDefinitelyNonNullField(field: nir.Global.Member): Boolean =
    platform.useHelixGCBarriers && programAnalysis.isDefinitelyNonNullField(field)

  def isGuaranteedHeapOnlyField(field: nir.Global.Member): Boolean =
    platform.useHelixGCBarriers && programAnalysis.isGuaranteedHeapOnlyField(field)

  def isNonEscapingBoxedPtrRetMethod(method: nir.Global): Boolean =
    platform.useHelixGCBarriers &&
      programAnalysis.isNonEscapingBoxedPtrRetMethod(method)

  def isNonNullableRefType(ty: nir.Type): Boolean = ty match {
    case nir.Type.Ref(_, _, nullable) => !nullable
    case nir.Type.Array(_, nullable)  => !nullable
    case _                            => false
  }

  def genLoadWithBarrier(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      ty: nir.Type,
      origPtr: nir.Val,
      slotPtr: nir.Val,
      memoryOrder: Option[nir.MemoryOrder],
      access: nir.MemoryAccess,
      isHeapOrGlobal: Boolean,
      isWideRefSlot: Boolean,
      recordSafeHeapLoad: Boolean,
      currentDefnName: nir.Global,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op,
      unwind: => nir.Next,
      knownNonNull: Boolean = false,
      knownHeapOnly: Boolean = false,
      lazySlotPtr: Option[() => nir.Val] = None,
      alignment: Option[Int] = None
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    val isKnownNonNull = knownNonNull || isNonNullableRefType(ty)
    val isModuleSlot = isModuleSlotPtr(origPtr, currentDefnName)
    val isCompressedSlot =
      meta.usesCompressedRefs && isHeapOrGlobal && !isModuleSlot &&
        !isWideRefSlot && CompressedReferences.isCompressedFieldType(ty)
    val isRefLoadSlot =
      platform.useHelixGCBarriers && isHeapOrGlobal && !isModuleSlot &&
        isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty) &&
        !nullCheckOnlyLocals.contains(n)
    val needsLvb = isRefLoadSlot && !inMustNotEvacFastBlock
    val rawPreEncLocalOpt =
      if (isCompressedSlot && inMustNotEvacFastBlock)
        loopVersioningResult.fastCompressedRawEncLoads.get(n)
      else None
    val isRawPreEncFastEq = rawPreEncLocalOpt.isDefined
    val isPureComparisonOnlyLoad =
      nullCheckOnlyLocals.contains(n) ||
        (inMustNotEvacFastBlock &&
        loopVersioningResult.fastEqOnlyRefLoads.contains(n))
    // Record non-eliminable heap field/array loads for encode-pin elision
    // strictly here (never for `Stackalloc`/`Var`/raw-ptr loads or SROA-able
    // `knownFinalFields` copies) so LLVM cannot hoist a subsequent `encode`
    // above an earlier safepoint.
    if (recordSafeHeapLoad && platform.useHelixGCBarriers && isHeapOrGlobal &&
        !isModuleSlot && isHelixReferenceType(ty) &&
        !nullCheckOnlyLocals.contains(n) && !isRawPreEncFastEq) {
      safepointFreeLoadedRefs += n
    }

    val effectiveLoadOrder =
      if (isPureComparisonOnlyLoad &&
          memoryOrder.forall(_ == nir.MemoryOrder.Unordered))
        None
      else if ((isCompressedSlot || isRefLoadSlot) && memoryOrder.isEmpty)
        Some(nir.MemoryOrder.Unordered)
      else memoryOrder

    if (isCompressedSlot) {
      if (isRawPreEncFastEq) {
        val rawEncId = rawPreEncLocalOpt.get
        buf.let(
          rawEncId,
          nir.Op.Load(nir.Type.Int, slotPtr, effectiveLoadOrder, access, alignment),
          unwind
        )
        val encVal = nir.Val.Local(rawEncId, nir.Type.Int)
        compressedRawEncByLoadId(n) = encVal
        return
      }
      if ((buf.size > HelixInlineBarrierMaxInsts || coldBarrierBlocks.contains(currentBlockId)) &&
          needsLvb &&
          !nullCheckOnlyLocals.contains(n) &&
          memoryOrder.forall(_ == nir.MemoryOrder.Unordered) &&
          alignment.forall(_ >= 4)) {
        val coldSig = helixLoadRefCompressedColdSig(meta)
        val callSig =
          if (!isKnownNonNull) coldSig
          else
            ty match {
              case nir.Type.Ref(name, exact, _) if ty != nir.Type.Unit && ty != nir.Type.Null && ty != nir.Type.Nothing =>
                coldSig.copy(
                  ret = nir.Type.Ref(name, exact, nullable = false)
                )
              case nir.Type.Array(elem, _) =>
                coldSig.copy(
                  ret = nir.Type.Array(elem, nullable = false)
                )
              case _ => coldSig
            }
        val loadedPtr = buf.call(
          callSig,
          GCHelixLoadRefCompressedCold,
          Seq(slotPtr),
          nir.Next.None
        )
        val typed =
          if (ty == callSig.ret) loadedPtr
          else buf.conv(nir.Conv.Bitcast, ty, loadedPtr, unwind)
        buf.let(n, copyOrNamedValue(n, ty, typed), unwind)
        return
      }
      val enc = buf.let(
        nir.Op.Load(nir.Type.Int, slotPtr, effectiveLoadOrder, access, alignment),
        unwind
      )
      if (nullCheckOnlyLocals.contains(n)) {
        // enc == 0 <=> ptr == null: skip decode and LVB when only compared to null.
        val enc64 = buf.conv(nir.Conv.Zext, nir.Type.Size, enc, unwind)
        val fakePtr = buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, enc64, unwind)
        val typed =
          if (ty == nir.Type.Ptr) fakePtr
          else buf.conv(nir.Conv.Bitcast, ty, fakePtr, unwind)
        buf.let(n, copyOrNamedValue(n, ty, typed), unwind)
      } else if (!isKnownNonNull && nullComparedLocals.contains(n) &&
          !coldBarrierBlocks.contains(currentBlockId)) {
        // When `n` is unconditionally dereferenced in the same basic block
        // or followed by another safepoint-free LVB load in the same block or
        // a single-predecessor forward continuation, hoist one L1-hot
        // `evacActive` load before `branch(isZero, ...)` so `cachedIsEvac`
        // dominates `doneL` and every subsequent load in the safepoint-free span.
        if (needsLvb && cachedIsEvac.isEmpty &&
            (sameBlockDerefLocals.contains(n) ||
            hoistEvacForNullCheckLocals.contains(n)) &&
            buf.size <= HelixInlineBarrierMaxInsts) {
          val evacPtr =
            genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, nir.Next.None)
          val evac = buf.load(nir.Type.Byte, evacPtr, nir.Next.None)
          val cond = buf.comp(
            nir.Comp.Ine,
            nir.Type.Byte,
            evac,
            nir.Val.Byte(0),
            nir.Next.None
          )
          cachedIsEvac = Some(cond)
        }
        // Pre-decode `enc == 0` null-first fast path: on nullable fields
        // explicitly compared to null (e.g. `if (profiler != null)`), skip
        // `heapDecodeBase` load, shift+add decode, LVB, and register pin
        // completely when null (1 `cbz w8`), and emit 1-instruction branchless
        // non-null decode (`knownNonNull = true`, zero `cmp+csel`) on non-null.
        // LLVM jump-threads `doneL(null)` directly into the user's null branch.
        val isZero =
          buf.comp(nir.Comp.Ieq, nir.Type.Int, enc, nir.Val.Int(0), unwind)
        val nonNullL = fresh()
        val doneL = fresh()
        val merged = nir.Val.Local(fresh(), ty)
        val nullResult =
          if (ty == nir.Type.Ptr) nir.Val.Null
          else nir.Val.Zero(ty).canonicalize
        buf.branch(
          isZero,
          nir.Next.Label(doneL, Seq(nullResult)),
          nir.Next(nonNullL)
        )

        buf.label(nonNullL)
        val decoded = compressedLowering.genDecodeCompressedRef(
          buf,
          enc,
          ty,
          unwind,
          knownNonNull = true,
          needsPin = !sameBlockSafepointFreeLocals.contains(n),
          knownHeapOnly = knownHeapOnly
        )
        val resolved =
          if (needsLvb) {
            genLoadBarrier(
              buf,
              decoded,
              slotPtr,
              ty,
              unwind,
              allowCachedFlag = cachedIsEvac.isDefined,
              nullGuardFirst = false,
              isWide = false,
              lazySlotPtr = lazySlotPtr,
              knownNonNull = true,
              knownHeapOnly = knownHeapOnly || programAnalysis.isGuaranteedHeapOnlyType(ty)
            )
          } else {
            decoded
          }
        buf.jump(nir.Next.Label(doneL, Seq(resolved)))

        buf.label(doneL, Seq(merged))
        buf.let(n, copyOrNamedValue(n, ty, merged), unwind)
      } else {
        // Branchless compressed decode (`add + cmp + csel`, or pure `add` when
        // NIR proves `!nullable`) with direct L1-hot `heapDecodeBase` reload.
        val decoded = compressedLowering.genDecodeCompressedRef(
          buf,
          enc,
          ty,
          unwind,
          knownNonNull = isKnownNonNull,
          needsPin = !sameBlockSafepointFreeLocals.contains(n),
          knownHeapOnly = knownHeapOnly
        )
        if (needsLvb) {
          val resolved = genLoadBarrier(
            buf,
            decoded,
            slotPtr,
            ty,
            unwind,
            nullGuardFirst = false,
            isWide = false,
            lazySlotPtr = lazySlotPtr,
            knownNonNull = isKnownNonNull,
            knownHeapOnly = knownHeapOnly || programAnalysis.isGuaranteedHeapOnlyType(ty)
          )
          buf.let(n, copyOrNamedValue(n, ty, resolved), unwind)
        } else {
          buf.let(n, copyOrNamedValue(n, ty, decoded), unwind)
        }
      }
    } else if (needsLvb) {
      val loaded = buf.let(
        nir.Op.Load(ty, slotPtr, effectiveLoadOrder, access, alignment),
        unwind
      )
      val nullGuardFirst =
        nullComparedLocals.contains(n) && cachedIsEvac.isEmpty &&
          !coldBarrierBlocks.contains(currentBlockId) &&
          !sameBlockDerefLocals.contains(n) &&
          !hoistEvacForNullCheckLocals.contains(n)
      val resolved = genLoadBarrier(
        buf,
        loaded,
        slotPtr,
        ty,
        unwind,
        nullGuardFirst = nullGuardFirst,
        isWide = true,
        lazySlotPtr = lazySlotPtr,
        knownNonNull = isKnownNonNull,
        knownHeapOnly = !isWideRefSlot && (knownHeapOnly || programAnalysis.isGuaranteedHeapOnlyType(ty))
      )
      buf.let(n, copyOrNamedValue(n, ty, resolved), unwind)
    } else {
      if (platform.useHelixGCBarriers && isHeapOrGlobal && !isModuleSlot &&
          ty == nir.Type.Ptr &&
          !canonLocal(origPtr).exists(loc => stackallocAliases.contains(loc) || precomputedStackLocals.contains(loc))) {
        rawPtrLoadSlots(n) = slotPtr
      }
      buf.let(
        n,
        nir.Op.Load(ty, slotPtr, effectiveLoadOrder, access, alignment),
        unwind
      )
    }
  }

  /** Whether `n` is the address of an object that leaves the method, see [[HelixObjectAddresses]] */
  def isEscapingObjectAddress(n: nir.Local): Boolean =
    escapingObjectAddresses.contains(n)

  /** Takes the address of an object that must not move from now on */
  def genEscapingObjectAddress(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      obj: nir.Val,
      loweredObj: nir.Val
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    val pinned = emitOffHeapRawPtrStorePin(
      buf,
      obj.ty,
      slotPtr = nir.Val.Null,
      storeVal = loweredObj,
      knownOffHeapDest = true,
      nir.Next.None
    )
    buf.let(n, nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, pinned), nir.Next.None)
  }

  /** Whether `arg` is an object that the foreign function `callee` can keep */
  def isKeptByForeignFunction(callee: nir.Global.Member, arg: nir.Val): Boolean =
    platform.useHelixGCBarriers && isHelixReferenceType(arg.ty) &&
      !programAnalysis.isImmortalOrOffHeapType(arg.ty) &&
      externName(callee).exists(!HelixObjectAddresses.isNonRetaining(_))

  /** Pins an object that is passed to a foreign function as a reference */
  def genForeignArgument(
      buf: nir.InstructionBuilder,
      ty: nir.Type,
      loweredObj: nir.Val
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val =
    emitOffHeapRawPtrStorePin(
      buf,
      ty,
      slotPtr = nir.Val.Null,
      storeVal = loweredObj,
      knownOffHeapDest = true,
      nir.Next.None
    )

  def genRawToRefConv(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      conv: nir.Conv,
      toty: nir.Type,
      origVal: nir.Val,
      loweredVal: nir.Val,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    val origCanon = canonLocal(origVal)
    val elideLvb =
      !platform.useHelixGCBarriers ||
        isHelixConstantNonHeap(origVal) ||
        programAnalysis.isImmortalOrOffHeapType(toty) ||
        origCanon.exists(loc => stackallocAliases.contains(loc) || precomputedStackLocals.contains(loc)) ||
        (conv == nir.Conv.Bitcast &&
        origCanon.exists(loc =>
          freshSatbFreeObjects.contains(loc) ||
            safepointFreeDirectRefPtrs.contains(loc)
        ))
    if (elideLvb) {
      val isLoweredPtr = loweredVal.ty match {
        case nir.Type.Unit                                         => false
        case _: nir.Type.RefKind | nir.Type.Ptr | nir.Type.Nothing => true
        case _                                                     => false
      }
      if (conv == nir.Conv.Bitcast && isLoweredPtr)
        buf.let(n, nir.Op.Copy(loweredVal), unwind)
      else
        buf.let(n, nir.Op.Conv(conv, toty, loweredVal), unwind)
    } else {
      val rawPtr =
        if (conv == nir.Conv.Inttoptr)
          buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, loweredVal, unwind)
        else if (loweredVal.ty == nir.Type.Ptr) loweredVal
        else buf.conv(nir.Conv.Bitcast, nir.Type.Ptr, loweredVal, unwind)
      val selfHealSlot =
        if (conv == nir.Conv.Bitcast)
          origCanon.flatMap(rawPtrLoadSlots.get).getOrElse(nir.Val.Null)
        else nir.Val.Null
      val resolved = genLoadBarrier(
        buf,
        rawPtr,
        selfHealSlot,
        toty,
        unwind,
        isWide = true
      )
      buf.let(n, copyOrNamedValue(n, toty, resolved), unwind)
    }
  }

  def genStoreWithBarriers(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      ty: nir.Type,
      origPtr: nir.Val,
      slotPtr: nir.Val,
      origValue: nir.Val,
      storeVal: nir.Val,
      memoryOrder: Option[nir.MemoryOrder],
      access: nir.MemoryAccess,
      isHeapOrGlobal: Boolean,
      isTypedFieldOrArray: Boolean,
      isWideRefSlot: Boolean,
      elideSatb: Boolean,
      elideCardMark: Boolean,
      guaranteedInHeap: Boolean,
      knownHeapOnly: Boolean = false,
      currentDefnName: nir.Global,
      unwind: => nir.Next,
      origStoreLetId: Option[nir.Local] = None,
      alignment: Option[Int] = None
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    if (!platform.useHelixGCBarriers || !isHeapOrGlobal) {
      buf.let(
        n,
        nir.Op.Store(ty, slotPtr, storeVal, memoryOrder, access, alignment),
        unwind
      )
      return
    }
    val isModuleSlot = isModuleSlotPtr(origPtr, currentDefnName)
    val isCompressedSlot =
      meta.usesCompressedRefs && !isModuleSlot && !isWideRefSlot &&
        CompressedReferences.isCompressedFieldType(ty)
    val isWideBarrier = !isCompressedSlot
    val isNonHeapOrImmortalVal =
      isHelixConstantNonHeap(origValue) ||
        programAnalysis.isImmortalOrOffHeapType(origValue.ty)
    val isOffHeapSlotType =
      ty != nir.Type.Ptr && programAnalysis.isOffHeapOnlyType(ty)
    val isStackallocSlot =
      canonLocal(origPtr).exists(loc => stackallocAliases.contains(loc) || precomputedStackLocals.contains(loc))
    val derivedBaseObj =
      if (isStackallocSlot) None
      else canonLocal(origPtr).flatMap(rawPtrBaseObj.get)
    val derivedBaseCanon = derivedBaseObj.flatMap(canonLocal)
    val derivedFreshYoung =
      derivedBaseCanon.exists(freshYoungObjects.contains)
    val derivedFreshSatb =
      derivedFreshYoung || derivedBaseCanon.exists(freshSatbFreeObjects.contains)
    val derivedGuaranteedInHeap = derivedBaseObj.exists { baseObj =>
      !canonLocal(baseObj).exists(loc => stackallocAliases.contains(loc) || precomputedStackLocals.contains(loc)) &&
      (baseObj.ty match {
        case ClassRef(cls) if cls.name == nir.Rt.ObjectArray.name =>
          !programAnalysis.hasZoneAllocatedRefArray
        case ClassRef(cls) =>
          programAnalysis.isGuaranteedInHeapClass(cls)
        case nir.Type.Array(elemTy, _) if isHelixReferenceType(elemTy) =>
          !programAnalysis.hasZoneAllocatedRefArray
        case _ =>
          false
      })
    }
    val effElideCardMark =
      isStackallocSlot || elideCardMark || derivedFreshYoung
    val effElideSatb =
      isStackallocSlot || elideSatb || effElideCardMark || derivedFreshSatb ||
        inMustNotMarkingFastBlock
    val effGuaranteedInHeap =
      !isStackallocSlot && (guaranteedInHeap || derivedGuaranteedInHeap)
    val isPtrtointVal =
      !isTypedFieldOrArray && !isModuleSlot &&
        isPointerSizedIntType(ty) &&
        canonLocal(origValue).exists(ptrtointRefLocals.contains)
    val isPtrtointRefStore = !isStackallocSlot && isPtrtointVal
    val isStackallocVal =
      canonLocal(origValue).exists(loc => stackallocAliases.contains(loc) || precomputedStackLocals.contains(loc))
    val isEscapingStackallocSlot =
      isStackallocSlot && (origPtr match {
        case nir.Val.Local(id, _) =>
          externEscapingStackLocals.contains(id) ||
            localAliases.get(id).exists(externEscapingStackLocals.contains)
        case _ => false
      })
    val shouldPinOffHeapRawStore =
      !isTypedFieldOrArray && !isModuleSlot && !effGuaranteedInHeap &&
        !isNonHeapOrImmortalVal && !isStackallocVal &&
        (ty == nir.Type.Ptr || isPtrtointVal ||
        (!isCompressedSlot && isHelixReferenceType(ty))) &&
        (!isStackallocSlot || isEscapingStackallocSlot)
    val effStoreVal =
      if (shouldPinOffHeapRawStore) {
        emitOffHeapRawPtrStorePin(
          buf,
          ty,
          slotPtr,
          storeVal,
          knownOffHeapDest = isStackallocSlot,
          unwind
        )
      } else {
        storeVal
      }
    val isRefSlot =
      !isStackallocSlot &&
        (isPtrtointRefStore ||
        (!isModuleSlot && !isOffHeapSlotType &&
        (isHelixReferenceType(ty) || ty == nir.Type.Ptr)))
    val fastRawEncOpt =
      if (isCompressedSlot && inMustNotEvacFastBlock && inMustNotMarkingFastBlock)
        origStoreLetId
          .orElse(Some(n))
          .flatMap(loopVersioningResult.fastCompressedRawStores.get)
      else None
    if (isCompressedSlot && isRefSlot &&
        (buf.size > HelixInlineBarrierMaxInsts || coldBarrierBlocks.contains(currentBlockId)) &&
        !isHelixConstantNonHeap(origValue) &&
        memoryOrder.forall(_ == nir.MemoryOrder.Unordered) &&
        alignment.forall(_ >= 4) &&
        fastRawEncOpt.isEmpty) {
      val rawStoreVal =
        if (effStoreVal.ty == nir.Type.Ptr) effStoreVal
        else buf.conv(nir.Conv.Bitcast, nir.Type.Ptr, effStoreVal, unwind)
      buf.let(
        n,
        nir.Op.Call(
          GCHelixStoreRefCompressedColdSig,
          GCHelixStoreRefCompressedCold,
          Seq(slotPtr, rawStoreVal)
        ),
        nir.Next.None
      )
      return
    }
    if (isRefSlot && !effElideSatb) {
      genSatbPreWrite(buf, slotPtr, unwind, isWide = isWideBarrier)
    }
    if (isCompressedSlot) {
      val effectiveCompressedOrder =
        if (isRefSlot && memoryOrder.isEmpty) Some(nir.MemoryOrder.Unordered)
        else memoryOrder
      fastRawEncOpt match {
        case Some(preBoundEncId) =>
          buf.let(
            n,
            nir.Op.Store(
              nir.Type.Int,
              slotPtr,
              nir.Val.Local(preBoundEncId, nir.Type.Int),
              effectiveCompressedOrder,
              access,
              alignment
            ),
            unwind
          )
        case None =>
          val origCanon = canonLocal(origValue)
          val isFreshNonNull = origCanon.exists(freshSatbFreeObjects.contains)
          val knownNonNullEncode =
            isFreshNonNull || isNonNullableRefType(origValue.ty)
          val needsEncodePin =
            !isHelixConstantNonHeap(origValue) &&
              !isFreshNonNull &&
              !origCanon.exists(safepointFreeLoadedRefs.contains)
          val encoded = compressedLowering.genEncodeCompressedRef(
            buf,
            origValue,
            effStoreVal,
            ty,
            unwind,
            knownNonNull = knownNonNullEncode,
            needsPin = needsEncodePin,
            knownInHeap = isFreshNonNull,
            knownHeapOnly = knownHeapOnly
          )
          buf.let(
            n,
            nir.Op.Store(
              nir.Type.Int,
              slotPtr,
              encoded,
              effectiveCompressedOrder,
              access,
              alignment
            ),
            unwind
          )
      }
    } else {
      val effectiveOrder =
        if (isRefSlot && (isHelixReferenceType(ty) || isPtrtointRefStore) &&
            memoryOrder.isEmpty)
          Some(nir.MemoryOrder.Unordered)
        else memoryOrder
      buf.let(
        n,
        nir.Op.Store(ty, slotPtr, effStoreVal, effectiveOrder, access, alignment),
        unwind
      )
    }
    if (isRefSlot && !effElideCardMark &&
        (isPtrtointRefStore || !isNonHeapOrImmortalVal)) {
      genCardPostWrite(
        buf,
        slotPtr,
        effStoreVal,
        unwind,
        guaranteedInHeap = effGuaranteedInHeap
      )
    }
  }

  private def isStackallocSlotPtr(origPtr: nir.Val): Boolean =
    canonLocal(origPtr).exists(loc => stackallocAliases.contains(loc) || precomputedStackLocals.contains(loc))

  private def isWideRefSlotPtr(origPtr: nir.Val): Boolean =
    canonLocal(origPtr).exists(wideRefSlotPtrs.contains)

  private def isPtrtointCarrierVal(ty: nir.Type, origVal: nir.Val): Boolean =
    isPointerSizedIntType(ty) &&
      canonLocal(origVal).exists(ptrtointRefLocals.contains)

  private def resolveConstLoadOrder(order: nir.Val): Option[nir.MemoryOrder] =
    order match {
      case nir.Val.Int(o) =>
        o match {
          case nir.MemoryOrder.Value.Relaxed =>
            Some(nir.MemoryOrder.Monotonic)
          case nir.MemoryOrder.Value.Consume | nir.MemoryOrder.Value.Acquire =>
            Some(nir.MemoryOrder.Acquire)
          case _ =>
            Some(nir.MemoryOrder.SeqCst)
        }
      case _ => None
    }

  private def resolveConstStoreOrder(order: nir.Val): Option[nir.MemoryOrder] =
    order match {
      case nir.Val.Int(o) =>
        o match {
          case nir.MemoryOrder.Value.Relaxed =>
            Some(nir.MemoryOrder.Monotonic)
          case nir.MemoryOrder.Value.Release =>
            Some(nir.MemoryOrder.Release)
          case _ =>
            Some(nir.MemoryOrder.SeqCst)
        }
      case _ => None
    }

  private def resolveConstCasOrders(
      succ: nir.Val,
      fail: nir.Val
  ): Option[(nir.Val.Int, nir.Val.Int)] =
    (succ, fail) match {
      case (nir.Val.Int(s0), nir.Val.Int(f0)) =>
        import nir.MemoryOrder.{Value => Order}
        val s = s0 match {
          case Order.Consume                                                      => Order.Acquire
          case o @ (Order.Relaxed | Order.Acquire | Order.Release | Order.AcqRel) => o
          case _                                                                  => Order.SeqCst
        }
        val f = f0 match {
          case Order.Relaxed | Order.Release                => Order.Relaxed
          case Order.Consume | Order.Acquire | Order.AcqRel => Order.Acquire
          case _                                            => Order.SeqCst
        }
        val validPair =
          s == Order.SeqCst || f == Order.Relaxed ||
            (f == Order.Acquire && (s == Order.Acquire || s == Order.AcqRel))
        if (validPair) Some((nir.Val.Int(s), nir.Val.Int(f))) else None
      case _ => None
    }

  private def derivedBaseObjInfo(
      origPtr: nir.Val,
      isStackallocSlot: Boolean
  ): (Boolean, Boolean, Boolean) = {
    val derivedBaseObj =
      if (isStackallocSlot) None
      else canonLocal(origPtr).flatMap(rawPtrBaseObj.get)
    val derivedBaseCanon = derivedBaseObj.flatMap(canonLocal)
    val derivedFreshYoung =
      derivedBaseCanon.exists(freshYoungObjects.contains)
    val derivedFreshSatb =
      derivedFreshYoung || derivedBaseCanon.exists(freshSatbFreeObjects.contains)
    val derivedGuaranteedInHeap = derivedBaseObj.exists { baseObj =>
      !isStackallocSlotPtr(baseObj) && (baseObj.ty match {
        case ClassRef(cls) if cls.name == nir.Rt.ObjectArray.name =>
          !programAnalysis.hasZoneAllocatedRefArray
        case ClassRef(cls) =>
          programAnalysis.isGuaranteedInHeapClass(cls)
        case nir.Type.Array(elemTy, _) if isHelixReferenceType(elemTy) =>
          !programAnalysis.hasZoneAllocatedRefArray
        case _ =>
          false
      })
    }
    (derivedFreshYoung, derivedFreshSatb, derivedGuaranteedInHeap)
  }

  private def isEscapingStackallocPtr(
      origPtr: nir.Val,
      isStackallocSlot: Boolean
  ): Boolean =
    isStackallocSlot && (origPtr match {
      case nir.Val.Local(id, _) =>
        externEscapingStackLocals.contains(id) ||
          localAliases.get(id).exists(externEscapingStackLocals.contains)
      case _ => false
    })

  /** Whether `insts` contains any NIR `Op.CmpXchg` on a Helix reference, raw pointer, or pointer-sized `ptrtoint` carrier that requires a hoisted entry-block
   *  expected-value stack slot.
   */
  def hasHelixBarrierCmpXchg(insts: Seq[nir.Inst]): Boolean =
    platform.useHelixGCBarriers && insts.exists {
      case nir.Inst.Let(_, op: nir.Op.CmpXchg, _) =>
        isHelixReferenceType(op.ty) ||
          op.ty == nir.Type.Ptr ||
          isPtrtointCarrierVal(op.ty, op.desired)
      case _ => false
    }

  /** Lowers NIR `Op.AtomicLoad` on managed references and raw pointers with Helix compressed decoding and LVB. Returns `true` if handled. */
  def tryGenAtomicLoadWithBarriers(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      op: nir.Op.AtomicLoad,
      currentDefnName: nir.Global,
      genVal: (nir.InstructionBuilder, nir.Val) => nir.Val,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op,
      genAtomicOrder: (
          nir.InstructionBuilder,
          nir.Local,
          nir.Type,
          nir.Val,
          nir.Val.Int => nir.Op
      ) => Unit,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean = {
    val ty = op.ty
    if (!platform.useHelixGCBarriers ||
        !(isHelixReferenceType(ty) || ty == nir.Type.Ptr)) {
      return false
    }
    val origPtr = op.ptr
    val slotPtr = genVal(buf, origPtr)
    val isStackallocSlot = isStackallocSlotPtr(origPtr)
    val isModuleSlot = isModuleSlotPtr(origPtr, currentDefnName)
    val isWideRefSlot = isWideRefSlotPtr(origPtr)
    val isCompressedSlot =
      meta.usesCompressedRefs && !isStackallocSlot && !isModuleSlot &&
        !isWideRefSlot && CompressedReferences.isCompressedFieldType(ty)
    val constOrderOpt = resolveConstLoadOrder(op.order)
    val isNullCheckOnly =
      isHelixReferenceType(ty) && nullCheckOnlyLocals.contains(n)
    val needsLvb =
      !isStackallocSlot && !isModuleSlot && !isNullCheckOnly &&
        (ty == nir.Type.Ptr ||
        (isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty)))

    if (isCompressedSlot) {
      if (isNullCheckOnly) {
        val enc = constOrderOpt match {
          case Some(loadOrder) =>
            buf.let(nir.Op.Load(nir.Type.Int, slotPtr, Some(loadOrder)), unwind)
          case None =>
            val encId = fresh()
            genAtomicOrder(buf, encId, nir.Type.Int, op.order, o => nir.Op.AtomicLoad(nir.Type.Int, slotPtr, o))
            nir.Val.Local(encId, nir.Type.Int)
        }
        val enc64 = buf.conv(nir.Conv.Zext, nir.Type.Size, enc, unwind)
        val fakePtr = buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, enc64, unwind)
        val typed =
          if (ty == nir.Type.Ptr) fakePtr
          else buf.conv(nir.Conv.Bitcast, ty, fakePtr, unwind)
        buf.let(n, copyOrNamedValue(n, ty, typed), unwind)
      } else {
        constOrderOpt match {
          case Some(loadOrder) if buf.size <= HelixInlineBarrierMaxInsts =>
            val enc = buf.let(
              nir.Op.Load(nir.Type.Int, slotPtr, Some(loadOrder)),
              unwind
            )
            val isZero =
              buf.comp(nir.Comp.Ieq, nir.Type.Int, enc, nir.Val.Int(0), unwind)
            val nonNullL = fresh()
            val doneL = fresh()
            val merged = nir.Val.Local(fresh(), ty)
            val nullResult =
              if (ty == nir.Type.Ptr) nir.Val.Null
              else nir.Val.Zero(ty).canonicalize
            buf.branch(
              isZero,
              nir.Next.Label(doneL, Seq(nullResult)),
              nir.Next(nonNullL)
            )
            buf.label(nonNullL)
            val decoded = compressedLowering.genDecodeCompressedRef(
              buf,
              enc,
              ty,
              unwind,
              knownNonNull = true,
              needsPin = true
            )
            val resolved =
              if (needsLvb)
                // PITFALL: `nonNullL` does not dominate `doneL` (the `isZero`
                // fast edge skips `nonNullL`). Only read an already-dominating
                // `cachedIsEvac`; never populate `cachedIsEvac` inside `nonNullL`.
                genLoadBarrier(
                  buf,
                  decoded,
                  slotPtr,
                  ty,
                  unwind,
                  allowCachedFlag = cachedIsEvac.isDefined,
                  nullGuardFirst = false,
                  isWide = false,
                  knownNonNull = true
                )
              else decoded
            buf.jump(nir.Next.Label(doneL, Seq(resolved)))
            buf.label(doneL, Seq(merged))
            buf.let(n, copyOrNamedValue(n, ty, merged), unwind)
          case _ =>
            val resPtr = buf.call(
              GCHelixAtomicLoadRefSig,
              GCHelixAtomicLoadRef,
              Seq(slotPtr, genVal(buf, op.order)),
              nir.Next.None
            )
            clearCachedBarriers()
            val typed =
              if (ty == nir.Type.Ptr) resPtr
              else buf.conv(nir.Conv.Bitcast, ty, resPtr, unwind)
            buf.let(n, copyOrNamedValue(n, ty, typed), unwind)
        }
      }
    } else if (needsLvb) {
      val rawId = fresh()
      genAtomicOrder(buf, rawId, ty, op.order, o => nir.Op.AtomicLoad(ty, slotPtr, o))
      val rawVal = nir.Val.Local(rawId, ty)
      val nullGuardFirst =
        nullComparedLocals.contains(n) && cachedIsEvac.isEmpty &&
          !coldBarrierBlocks.contains(currentBlockId) &&
          !sameBlockDerefLocals.contains(n) &&
          !hoistEvacForNullCheckLocals.contains(n)
      val resolved = genLoadBarrier(
        buf,
        rawVal,
        slotPtr,
        ty,
        unwind,
        allowCachedFlag = true,
        nullGuardFirst = nullGuardFirst,
        isWide = true
      )
      buf.let(n, copyOrNamedValue(n, ty, resolved), unwind)
    } else {
      genAtomicOrder(buf, n, ty, op.order, o => nir.Op.AtomicLoad(ty, slotPtr, o))
    }
    true
  }

  /** Lowers NIR `Op.AtomicStore` on managed references, raw pointers, and pointer-sized `ptrtoint` carriers with Helix SATB, compressed encoding, off-heap
   *  pinning, and card marks. Returns `true` if handled.
   */
  def tryGenAtomicStoreWithBarriers(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      op: nir.Op.AtomicStore,
      currentDefnName: nir.Global,
      genVal: (nir.InstructionBuilder, nir.Val) => nir.Val,
      genAtomicOrder: (
          nir.InstructionBuilder,
          nir.Local,
          nir.Type,
          nir.Val,
          nir.Val.Int => nir.Op
      ) => Unit,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean = {
    val ty = op.ty
    val origValue = op.value
    if (!platform.useHelixGCBarriers ||
        !(isHelixReferenceType(ty) || ty == nir.Type.Ptr || isPtrtointCarrierVal(ty, origValue))) {
      return false
    }
    val origPtr = op.ptr
    val slotPtr = genVal(buf, origPtr)
    val storeVal = genVal(buf, origValue)
    val isModuleSlot = isModuleSlotPtr(origPtr, currentDefnName)
    val isStackallocSlot = isStackallocSlotPtr(origPtr)
    val isWideRefSlot = isWideRefSlotPtr(origPtr)
    val isCompressedSlot =
      meta.usesCompressedRefs && !isStackallocSlot && !isModuleSlot &&
        !isWideRefSlot && CompressedReferences.isCompressedFieldType(ty)
    if (isBoxedPtrVal(origValue)) {
      emitBoxedPtrEscapeRegister(buf, origValue, storeVal)
    }
    val isNonHeapOrImmortalVal =
      isHelixConstantNonHeap(origValue) ||
        programAnalysis.isImmortalOrOffHeapType(origValue.ty)
    val isOffHeapSlotType =
      ty != nir.Type.Ptr && programAnalysis.isOffHeapOnlyType(ty)
    val (derivedFreshYoung, derivedFreshSatb, derivedGuaranteedInHeap) =
      derivedBaseObjInfo(origPtr, isStackallocSlot)
    val effElideCardMark = isStackallocSlot || derivedFreshYoung
    val effElideSatb = isStackallocSlot || effElideCardMark || derivedFreshSatb
    val effGuaranteedInHeap = !isStackallocSlot && derivedGuaranteedInHeap
    val isPtrtointVal = !isModuleSlot && isPtrtointCarrierVal(ty, origValue)
    val isPtrtointRefStore = !isStackallocSlot && isPtrtointVal
    val isStackallocVal = isStackallocSlotPtr(origValue)
    val isEscapingStackallocSlot = isEscapingStackallocPtr(origPtr, isStackallocSlot)
    val shouldPinOffHeapRawStore =
      !isModuleSlot && !effGuaranteedInHeap &&
        !isNonHeapOrImmortalVal && !isStackallocVal &&
        (ty == nir.Type.Ptr || isPtrtointVal ||
        (!isCompressedSlot && isHelixReferenceType(ty))) &&
        (!isStackallocSlot || isEscapingStackallocSlot)
    val effStoreVal =
      if (shouldPinOffHeapRawStore) {
        emitOffHeapRawPtrStorePin(
          buf,
          ty,
          slotPtr,
          storeVal,
          knownOffHeapDest = isStackallocSlot,
          unwind
        )
      } else {
        storeVal
      }

    if (isCompressedSlot) {
      resolveConstStoreOrder(op.order) match {
        case Some(storeOrder) if buf.size <= HelixInlineBarrierMaxInsts =>
          if (!effElideSatb) {
            genSatbPreWrite(buf, slotPtr, unwind, allowCachedFlag = true, isWide = false)
          }
          val origCanon = canonLocal(origValue)
          val isFreshNonNull = origCanon.exists(freshSatbFreeObjects.contains)
          val knownNonNullEncode =
            isFreshNonNull || isNonNullableRefType(origValue.ty)
          val needsEncodePin =
            !isHelixConstantNonHeap(origValue) &&
              !isFreshNonNull &&
              !origCanon.exists(safepointFreeLoadedRefs.contains)
          val encoded = compressedLowering.genEncodeCompressedRef(
            buf,
            origValue,
            effStoreVal,
            ty,
            unwind,
            knownNonNull = knownNonNullEncode,
            needsPin = needsEncodePin
          )
          buf.let(
            n,
            nir.Op.Store(nir.Type.Int, slotPtr, encoded, Some(storeOrder)),
            unwind
          )
          if (!effElideCardMark && !isNonHeapOrImmortalVal) {
            genCardPostWrite(
              buf,
              slotPtr,
              effStoreVal,
              unwind,
              guaranteedInHeap = effGuaranteedInHeap
            )
          }
        case _ =>
          val valPtr =
            if (effStoreVal.ty == nir.Type.Ptr) effStoreVal
            else buf.conv(nir.Conv.Bitcast, nir.Type.Ptr, effStoreVal, unwind)
          buf.let(
            n,
            nir.Op.Call(
              GCHelixAtomicStoreRefSig,
              GCHelixAtomicStoreRef,
              Seq(slotPtr, valPtr, genVal(buf, op.order))
            ),
            nir.Next.None
          )
          clearCachedBarriers()
      }
    } else {
      val isRefSlot =
        !isStackallocSlot &&
          (isPtrtointRefStore ||
          (!isModuleSlot && !isOffHeapSlotType &&
          (isHelixReferenceType(ty) || ty == nir.Type.Ptr)))
      if (isRefSlot && !effElideSatb) {
        genSatbPreWrite(buf, slotPtr, unwind, allowCachedFlag = true, isWide = true)
      }
      genAtomicOrder(buf, n, op.resty, op.order, o => nir.Op.AtomicStore(ty, slotPtr, effStoreVal, o))
      if (isRefSlot && !effElideCardMark &&
          (isPtrtointRefStore || !isNonHeapOrImmortalVal)) {
        genCardPostWrite(
          buf,
          slotPtr,
          effStoreVal,
          unwind,
          guaranteedInHeap = effGuaranteedInHeap
        )
      }
    }
    true
  }

  /** Lowers NIR `Op.AtomicUpdate` on managed references, raw pointers, and pointer-sized `ptrtoint` carriers with Helix SATB, compressed exchange, card marks,
   *  and LVB. Returns `true` if handled.
   */
  def tryGenAtomicUpdateWithBarriers(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      op: nir.Op.AtomicUpdate,
      currentDefnName: nir.Global,
      genVal: (nir.InstructionBuilder, nir.Val) => nir.Val,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op,
      genAtomicOrder: (
          nir.InstructionBuilder,
          nir.Local,
          nir.Type,
          nir.Val,
          nir.Val.Int => nir.Op
      ) => Unit,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean = {
    val ty = op.ty
    val origValue = op.value
    if (!platform.useHelixGCBarriers ||
        !(isHelixReferenceType(ty) || ty == nir.Type.Ptr || isPtrtointCarrierVal(ty, origValue))) {
      return false
    }
    val origPtr = op.ptr
    val slotPtr = genVal(buf, origPtr)
    val storeVal = genVal(buf, origValue)
    val isModuleSlot = isModuleSlotPtr(origPtr, currentDefnName)
    val isStackallocSlot = isStackallocSlotPtr(origPtr)
    val isWideRefSlot = isWideRefSlotPtr(origPtr)
    val isCompressedSlot =
      meta.usesCompressedRefs && !isStackallocSlot && !isModuleSlot &&
        !isWideRefSlot && CompressedReferences.isCompressedFieldType(ty)
    if (isBoxedPtrVal(origValue)) {
      emitBoxedPtrEscapeRegister(buf, origValue, storeVal)
    }
    val isNonHeapOrImmortalVal =
      isHelixConstantNonHeap(origValue) ||
        programAnalysis.isImmortalOrOffHeapType(origValue.ty)
    val isOffHeapSlotType =
      ty != nir.Type.Ptr && programAnalysis.isOffHeapOnlyType(ty)
    val (derivedFreshYoung, derivedFreshSatb, derivedGuaranteedInHeap) =
      derivedBaseObjInfo(origPtr, isStackallocSlot)
    val effElideCardMark = isStackallocSlot || derivedFreshYoung
    val effElideSatb = isStackallocSlot || effElideCardMark || derivedFreshSatb
    val effGuaranteedInHeap = !isStackallocSlot && derivedGuaranteedInHeap
    val isPtrtointVal = !isModuleSlot && isPtrtointCarrierVal(ty, origValue)
    val isPtrtointRefStore = !isStackallocSlot && isPtrtointVal
    val isStackallocVal = isStackallocSlotPtr(origValue)
    val isEscapingStackallocSlot = isEscapingStackallocPtr(origPtr, isStackallocSlot)
    val shouldPinOffHeapRawStore =
      !isModuleSlot && !effGuaranteedInHeap &&
        !isNonHeapOrImmortalVal && !isStackallocVal &&
        (ty == nir.Type.Ptr || isPtrtointVal ||
        (!isCompressedSlot && isHelixReferenceType(ty))) &&
        (!isStackallocSlot || isEscapingStackallocSlot)
    val effStoreVal =
      if (shouldPinOffHeapRawStore) {
        emitOffHeapRawPtrStorePin(
          buf,
          ty,
          slotPtr,
          storeVal,
          knownOffHeapDest = isStackallocSlot,
          unwind
        )
      } else {
        storeVal
      }

    if (isCompressedSlot) {
      val valPtr =
        if (effStoreVal.ty == nir.Type.Ptr) effStoreVal
        else buf.conv(nir.Conv.Bitcast, nir.Type.Ptr, effStoreVal, unwind)
      val resPtr = buf.call(
        GCHelixAtomicExchangeRefSig,
        GCHelixAtomicExchangeRef,
        Seq(slotPtr, valPtr, genVal(buf, op.order)),
        nir.Next.None
      )
      clearCachedBarriers()
      val typed =
        if (ty == nir.Type.Ptr) resPtr
        else buf.conv(nir.Conv.Bitcast, ty, resPtr, unwind)
      buf.let(n, copyOrNamedValue(n, ty, typed), unwind)
    } else {
      val isRefSlot =
        !isStackallocSlot &&
          (isPtrtointRefStore ||
          (!isModuleSlot && !isOffHeapSlotType &&
          (isHelixReferenceType(ty) || ty == nir.Type.Ptr)))
      val needsLvb =
        !isStackallocSlot && !isModuleSlot &&
          (ty == nir.Type.Ptr ||
          (isHelixReferenceType(ty) && !programAnalysis.isImmortalOrOffHeapType(ty)))
      if (isRefSlot && !effElideSatb) {
        genSatbPreWrite(buf, slotPtr, unwind, allowCachedFlag = true, isWide = true)
      }
      val rawId = if (needsLvb) fresh() else n
      genAtomicOrder(buf, rawId, ty, op.order, o => op.copy(ty = ty, ptr = slotPtr, value = effStoreVal, order = o))
      if (isRefSlot && !effElideCardMark &&
          (isPtrtointRefStore || !isNonHeapOrImmortalVal)) {
        genCardPostWrite(
          buf,
          slotPtr,
          effStoreVal,
          unwind,
          guaranteedInHeap = effGuaranteedInHeap
        )
      }
      if (needsLvb) {
        val rawVal = nir.Val.Local(rawId, ty)
        val nullGuardFirst =
          nullComparedLocals.contains(n) && cachedIsEvac.isEmpty
        val resolved = genLoadBarrier(
          buf,
          rawVal,
          nir.Val.Null,
          ty,
          unwind,
          allowCachedFlag = true,
          nullGuardFirst = nullGuardFirst,
          isWide = true
        )
        buf.let(n, copyOrNamedValue(n, ty, resolved), unwind)
      }
    }
    true
  }

  /** Lowers NIR `Op.CmpXchg` on managed references, raw pointers, and pointer-sized `ptrtoint` carriers to `scalanative_GC_helix_atomic_cas_{ref,intptr}` using
   *  a single function-entry-hoisted `expSlot` so From-Space forwarding mismatches self-heal and SATB/card/LVB invariants hold atomically.
   */
  def tryGenCmpXchgWithBarriers(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      op: nir.Op.CmpXchg,
      expSlotOpt: Option[nir.Val.Local],
      currentDefnName: nir.Global,
      genVal: (nir.InstructionBuilder, nir.Val) => nir.Val,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean = {
    val ty = op.ty
    val origDesired = op.desired
    if (!platform.useHelixGCBarriers ||
        !(isHelixReferenceType(ty) || ty == nir.Type.Ptr || isPtrtointCarrierVal(ty, origDesired))) {
      return false
    }
    val expSlot = expSlotOpt.getOrElse(
      throw new IllegalStateException(
        s"Missing hoisted Helix CAS expected slot in ${currentDefnName.show}"
      )
    )
    val origPtr = op.ptr
    val slotPtr = genVal(buf, origPtr)
    val expVal = genVal(buf, op.expected)
    val desiredVal = genVal(buf, origDesired)
    val succOrder = genVal(buf, op.success)
    val failOrder = genVal(buf, op.failure)
    val isModuleSlot = isModuleSlotPtr(origPtr, currentDefnName)
    val isStackallocSlot = isStackallocSlotPtr(origPtr)
    val isWideRefSlot = isWideRefSlotPtr(origPtr)
    val isCompressedSlot =
      meta.usesCompressedRefs && !isStackallocSlot && !isModuleSlot &&
        !isWideRefSlot && CompressedReferences.isCompressedFieldType(ty)
    if (isBoxedPtrVal(origDesired)) {
      emitBoxedPtrEscapeRegister(buf, origDesired, desiredVal)
    }
    val isNonHeapOrImmortalVal =
      isHelixConstantNonHeap(origDesired) ||
        programAnalysis.isImmortalOrOffHeapType(origDesired.ty)
    val isOffHeapSlotType =
      ty != nir.Type.Ptr && programAnalysis.isOffHeapOnlyType(ty)
    val (derivedFreshYoung, _, derivedGuaranteedInHeap) =
      derivedBaseObjInfo(origPtr, isStackallocSlot)
    val effElideCardMark = isStackallocSlot || derivedFreshYoung
    val effGuaranteedInHeap = !isStackallocSlot && derivedGuaranteedInHeap
    val isPtrtointVal = !isModuleSlot && isPtrtointCarrierVal(ty, origDesired)
    val isPtrtointRefStore = !isStackallocSlot && isPtrtointVal
    val isStackallocVal = isStackallocSlotPtr(origDesired)
    val isEscapingStackallocSlot = isEscapingStackallocPtr(origPtr, isStackallocSlot)
    val shouldPinOffHeapRawStore =
      !isModuleSlot && !effGuaranteedInHeap &&
        !isNonHeapOrImmortalVal && !isStackallocVal &&
        (ty == nir.Type.Ptr || isPtrtointVal ||
        (!isCompressedSlot && isHelixReferenceType(ty))) &&
        (!isStackallocSlot || isEscapingStackallocSlot)
    val effDesiredVal =
      if (shouldPinOffHeapRawStore) {
        emitOffHeapRawPtrStorePin(
          buf,
          ty,
          slotPtr,
          desiredVal,
          knownOffHeapDest = isStackallocSlot,
          unwind
        )
      } else {
        desiredVal
      }

    def toPtrVal(v: nir.Val): nir.Val = v.ty match {
      case nir.Type.Ptr        => v
      case _: nir.Type.RefKind => buf.conv(nir.Conv.Bitcast, nir.Type.Ptr, v, unwind)
      case _                   => buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, v, unwind)
    }
    def toSizeVal(v: nir.Val): nir.Val = v.ty match {
      case nir.Type.Size                      => v
      case nir.Type.Ptr | _: nir.Type.RefKind => buf.conv(nir.Conv.Ptrtoint, nir.Type.Size, v, unwind)
      case _                                  => buf.conv(nir.Conv.ZSizeCast, nir.Type.Size, v, unwind)
    }
    def fromPtrVal(v: nir.Val): nir.Val = ty match {
      case nir.Type.Ptr        => v
      case _: nir.Type.RefKind => buf.conv(nir.Conv.Bitcast, ty, v, unwind)
      case _                   => buf.conv(nir.Conv.Ptrtoint, ty, v, unwind)
    }
    def coerceToTy(v: nir.Val): nir.Val =
      if (v.ty == ty) v
      else if (v == nir.Val.Null && (ty == nir.Type.Ptr || isHelixReferenceType(ty))) {
        if (ty == nir.Type.Ptr) nir.Val.Null else nir.Val.Zero(ty).canonicalize
      } else if (v.ty.isInstanceOf[nir.Type.RefKind] && ty.isInstanceOf[nir.Type.RefKind]) {
        buf.conv(nir.Conv.Bitcast, ty, v, unwind)
      } else if (ty == nir.Type.Ptr || isHelixReferenceType(ty)) {
        buf.conv(nir.Conv.Bitcast, ty, toPtrVal(v), unwind)
      } else {
        v
      }

    def emitSlowCasCall(): (nir.Val, nir.Val) = {
      // PITFALL: `expSlot` is hoisted in the function entry block before the
      // entry yieldpoint (never a dynamic alloca inside a CAS spin loop, which
      // would grow the stack and break multi-shot continuations), and is cleared
      // to null immediately after loading `actualPtr` so no dead ref is retained.
      buf.store(nir.Type.Ptr, expSlot, toPtrVal(expVal), nir.Next.None)
      val weakFlag = if (op.weak) nir.Val.True else nir.Val.False
      val ok =
        if (isCompressedSlot) {
          buf.call(
            GCHelixAtomicCasRefSig,
            GCHelixAtomicCasRef,
            Seq(slotPtr, expSlot, toPtrVal(effDesiredVal), succOrder, failOrder, weakFlag),
            nir.Next.None
          )
        } else {
          buf.call(
            GCHelixAtomicCasIntptrSig,
            GCHelixAtomicCasIntptr,
            Seq(slotPtr, expSlot, toSizeVal(effDesiredVal), succOrder, failOrder, weakFlag),
            nir.Next.None
          )
        }
      val actualPtr = buf.load(nir.Type.Ptr, expSlot, nir.Next.None)
      buf.store(nir.Type.Ptr, expSlot, nir.Val.Null, nir.Next.None)
      (fromPtrVal(actualPtr), ok)
    }

    val (actualVal, okVal) = resolveConstCasOrders(op.success, op.failure) match {
      case Some((constSucc, constFail)) if buf.size <= HelixInlineBarrierMaxInsts =>
        // Fast path: when `(evacActive | markingActive) == 0` (bytes 0..1 of
        // `@scalanative_GC_helix_state`), zero SATB pre-write, zero LVB witness
        // resolution, and zero From-Space mismatch retry are needed because both
        // phase flags flip strictly inside STW and there is no safepoint inside
        // `fastL`. Only a 2-instruction post-write card mark on CAS success is
        // emitted, eliminating C-ABI calls, caller-saved spills, and `expSlot`
        // stack traffic on the 99%+ idle-GC case.
        val isKnownLittleEndian =
          meta.buildConfig.compilerConfig.configuredOrDetectedTriple.arch match {
            case build.TargetTriple.Arch.aarch64 | build.TargetTriple.Arch.x86_64 =>
              true
            case _ =>
              false
          }
        val isSlow =
          if (isKnownLittleEndian) {
            val packed = buf.load(nir.Type.Int, GCHelixState, unwind)
            val masked =
              buf.bin(nir.Bin.And, nir.Type.Int, packed, nir.Val.Int(0x0000ffff), unwind)
            buf.comp(nir.Comp.Ine, nir.Type.Int, masked, nir.Val.Int(0), unwind)
          } else {
            val evac = buf.load(
              nir.Type.Byte,
              genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, unwind),
              unwind
            )
            val marking = buf.load(
              nir.Type.Byte,
              genHelixStateFieldPtr(buf, GCHelixStateMarkingIdx, unwind),
              unwind
            )
            val both = buf.bin(nir.Bin.Or, nir.Type.Byte, evac, marking, unwind)
            buf.comp(nir.Comp.Ine, nir.Type.Byte, both, nir.Val.Byte(0), unwind)
          }

        val isRefSlot =
          !isStackallocSlot &&
            (isPtrtointRefStore ||
            (!isModuleSlot && !isOffHeapSlotType &&
            (isHelixReferenceType(ty) || ty == nir.Type.Ptr)))
        val needsFastCardMark =
          isRefSlot && !effElideCardMark &&
            (isPtrtointRefStore || !isNonHeapOrImmortalVal)

        val fastL = fresh()
        val slowL = fresh()
        val doneL = fresh()
        val mergedActual = nir.Val.Local(fresh(), ty)
        val mergedOk = nir.Val.Local(fresh(), nir.Type.Bool)
        buf.branch(isSlow, nir.Next(slowL), nir.Next(fastL))

        buf.label(fastL)
        if (isCompressedSlot) {
          val expCanon = canonLocal(op.expected)
          val isExpFreshNonNull = expCanon.exists(freshSatbFreeObjects.contains)
          val expKnownNonNull =
            isExpFreshNonNull || isNonNullableRefType(op.expected.ty)
          val expNeedsPin =
            !isHelixConstantNonHeap(op.expected) &&
              !isExpFreshNonNull &&
              !expCanon.exists(safepointFreeLoadedRefs.contains)
          val expEnc = compressedLowering.genEncodeCompressedRef(
            buf,
            op.expected,
            expVal,
            ty,
            unwind,
            knownNonNull = expKnownNonNull,
            needsPin = expNeedsPin
          )
          val desCanon = canonLocal(origDesired)
          val isDesFreshNonNull = desCanon.exists(freshSatbFreeObjects.contains)
          val desKnownNonNull =
            isDesFreshNonNull || isNonNullableRefType(origDesired.ty)
          val desNeedsPin =
            !isHelixConstantNonHeap(origDesired) &&
              !isDesFreshNonNull &&
              !desCanon.exists(safepointFreeLoadedRefs.contains)
          val desEnc = compressedLowering.genEncodeCompressedRef(
            buf,
            origDesired,
            effDesiredVal,
            ty,
            unwind,
            knownNonNull = desKnownNonNull,
            needsPin = desNeedsPin
          )
          val casRes = buf.let(
            nir.Op.CmpXchg(
              nir.Type.Int,
              slotPtr,
              expEnc,
              desEnc,
              op.weak,
              constSucc,
              constFail
            ),
            nir.Next.None
          )
          val witnessEnc = buf.let(nir.Op.Extract(casRes, Seq(0)), nir.Next.None)
          val fastOk = buf.let(nir.Op.Extract(casRes, Seq(1)), nir.Next.None)
          val fastSuccL = fresh()
          val fastFailL = fresh()
          buf.branch(fastOk, nir.Next(fastSuccL), nir.Next(fastFailL))

          buf.label(fastSuccL)
          if (needsFastCardMark) {
            // PITFALL: `fastSuccL` does not dominate `doneL`; `clearCachedBarriers()`
            // runs immediately after `doneL` so any `cardTableBias` loaded here
            // cannot leak to later instructions.
            genCardPostWrite(
              buf,
              slotPtr,
              effDesiredVal,
              unwind,
              guaranteedInHeap = effGuaranteedInHeap
            )
          }
          buf.jump(nir.Next.Label(doneL, Seq(coerceToTy(expVal), nir.Val.True)))

          buf.label(fastFailL)
          val decodedWitness = compressedLowering.genDecodeCompressedRef(
            buf,
            witnessEnc,
            ty,
            unwind,
            knownNonNull = false,
            needsPin = true
          )
          buf.jump(nir.Next.Label(doneL, Seq(decodedWitness, nir.Val.False)))
        } else {
          val casRes = buf.let(
            nir.Op.CmpXchg(
              ty,
              slotPtr,
              coerceToTy(expVal),
              coerceToTy(effDesiredVal),
              op.weak,
              constSucc,
              constFail
            ),
            nir.Next.None
          )
          val fastActual = buf.let(nir.Op.Extract(casRes, Seq(0)), nir.Next.None)
          val fastOk = buf.let(nir.Op.Extract(casRes, Seq(1)), nir.Next.None)
          if (needsFastCardMark) {
            val fastCardL = fresh()
            buf.branch(
              fastOk,
              nir.Next(fastCardL),
              nir.Next.Label(doneL, Seq(fastActual, nir.Val.False))
            )
            buf.label(fastCardL)
            genCardPostWrite(
              buf,
              slotPtr,
              effDesiredVal,
              unwind,
              guaranteedInHeap = effGuaranteedInHeap
            )
            buf.jump(nir.Next.Label(doneL, Seq(fastActual, nir.Val.True)))
          } else {
            buf.jump(nir.Next.Label(doneL, Seq(fastActual, fastOk)))
          }
        }

        buf.label(slowL)
        val (slowActual, slowOk) = emitSlowCasCall()
        buf.jump(nir.Next.Label(doneL, Seq(slowActual, slowOk)))

        buf.label(doneL, Seq(mergedActual, mergedOk))
        clearCachedBarriers()
        (mergedActual, mergedOk)

      case _ =>
        val res = emitSlowCasCall()
        clearCachedBarriers()
        res
    }

    if (isBoxedPtrType(ty)) {
      emitBoxedPtrEscapeRegister(buf, actualVal, actualVal)
    }
    val withActual = buf.let(
      nir.Op.Insert(nir.Val.Zero(op.resty), actualVal, Seq(0)),
      nir.Next.None
    )
    buf.let(n, nir.Op.Insert(withActual, okVal, Seq(1)), unwind)
    true
  }

  /** Attempts to lower Helix GC intrinsic calls (`scalanative_GC_pin`, atomic intptr and managed-ref load/store/exchange/CAS). Returns `true` if handled
   *  (including the non-Helix no-op for `scalanative_GC_pin`).
   */
  def tryGenIntrinsicCall(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      op: nir.Op.Call,
      global: nir.Global.Member,
      genVal: (nir.InstructionBuilder, nir.Val) => nir.Val,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean = {
    val nir.Op.Call(ty, ptr, args) = op
    val extName = externName(global)

    def toSizeArg(v: nir.Val): nir.Val =
      if (v.ty == nir.Type.Size) v
      else buf.conv(nir.Conv.Ptrtoint, nir.Type.Size, v, unwind)

    def resolveAtomicOrder(v: nir.Val): Option[nir.MemoryOrder] =
      canonLocal(v).flatMap(atomicMemoryOrders.get)

    def toPtrArg(v: nir.Val): nir.Val =
      if (v.ty == nir.Type.Ptr) v
      else if (v.ty.isInstanceOf[nir.Type.RefKind])
        buf.conv(nir.Conv.Bitcast, nir.Type.Ptr, v, unwind)
      else buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, v, unwind)

    def fromPtrRet(v: nir.Val, retTy: nir.Type): Unit =
      if (retTy == nir.Type.Ptr)
        buf.let(n, copyOrNamedValue(n, retTy, v), unwind)
      else if (retTy.isInstanceOf[nir.Type.RefKind]) {
        val cast = buf.conv(nir.Conv.Bitcast, retTy, v, unwind)
        buf.let(n, copyOrNamedValue(n, retTy, cast), unwind)
      } else if (retTy == nir.Type.Size) {
        buf.let(n, nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Size, v), unwind)
      } else {
        buf.let(n, copyOrNamedValue(n, retTy, v), unwind)
      }

    def genWeakRefStateCheck(
        includeMarking: Boolean
    ): nir.Val = {
      // On known little-endian targets (AArch64-LE / x86_64; explicitly
      // excluding big-endian `aarch64_be`), pack the leading 3 flag bytes
      // (`evacActive` @ 0, `markingActive` @ 1, `weakProcFlags` @ 2; byte 3 is
      // `regionShift`) into one 32-bit load + single-instruction bitmask test
      // (`0x00FFFFFF` / `0x00FF00FF`).
      val isKnownLittleEndian =
        meta.buildConfig.compilerConfig.configuredOrDetectedTriple.arch match {
          case build.TargetTriple.Arch.aarch64 | build.TargetTriple.Arch.x86_64 =>
            true
          case _ =>
            false
        }
      if (isKnownLittleEndian) {
        val packed = buf.load(nir.Type.Int, GCHelixState, unwind)
        val mask = if (includeMarking) 0x00ffffff else 0x00ff00ff
        val masked =
          buf.bin(nir.Bin.And, nir.Type.Int, packed, nir.Val.Int(mask), unwind)
        buf.comp(nir.Comp.Ine, nir.Type.Int, masked, nir.Val.Int(0), unwind)
      } else {
        val evac = buf.load(
          nir.Type.Byte,
          genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, unwind),
          unwind
        )
        val wflags = buf.load(
          nir.Type.Byte,
          genHelixStateFieldPtr(buf, GCHelixStateWeakProcFlagsIdx, unwind),
          unwind
        )
        val anySlow =
          if (includeMarking) {
            val marking = buf.load(
              nir.Type.Byte,
              genHelixStateFieldPtr(buf, GCHelixStateMarkingIdx, unwind),
              unwind
            )
            val em = buf.bin(nir.Bin.Or, nir.Type.Byte, evac, marking, unwind)
            buf.bin(nir.Bin.Or, nir.Type.Byte, em, wflags, unwind)
          } else {
            buf.bin(nir.Bin.Or, nir.Type.Byte, evac, wflags, unwind)
          }
        buf.comp(nir.Comp.Ine, nir.Type.Byte, anySlow, nir.Val.Byte(0), unwind)
      }
    }

    def genWeakRefGetInline(): Unit = {
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = toPtrArg(loweredArgs.head)
      if (buf.size > HelixInlineBarrierMaxInsts) {
        buf.let(
          n,
          nir.Op.Call(ty = ty, ptr = genVal(buf, ptr), args = loweredArgs),
          unwind
        )
        return
      }
      val knownNonNullSlot = canonLocal(args.head).exists(fieldPtrLocals.contains)
      val fastL = fresh()
      val slowL = fresh()
      val doneL = fresh()
      val merged = nir.Val.Local(fresh(), nir.Type.Ptr)
      if (!knownNonNullSlot) {
        val isNullSlot =
          buf.comp(nir.Comp.Ieq, nir.Type.Ptr, slotPtr, nir.Val.Null, unwind)
        val nonNullSlotL = fresh()
        buf.branch(
          isNullSlot,
          nir.Next.Label(doneL, Seq(nir.Val.Null)),
          nir.Next(nonNullSlotL)
        )
        buf.label(nonNullSlotL)
      }
      // All three bytes (`evacActive`, `markingActive`, `weakProcFlags`) are
      // armed exclusively inside STW before safepoint release, so observing
      // `(evac | marking | weakFlags) == 0` guarantees none can become non-zero
      // before the adjacent atomic acquire load (zero safepoints in between).
      val isSlow = genWeakRefStateCheck(includeMarking = true)
      buf.branch(isSlow, nir.Next(slowL), nir.Next(fastL))

      buf.label(fastL)
      if (meta.usesCompressedRefs) {
        val enc = buf.let(
          nir.Op.Load(nir.Type.Int, slotPtr, Some(nir.MemoryOrder.Acquire)),
          unwind
        )
        val isZero =
          buf.comp(nir.Comp.Ieq, nir.Type.Int, enc, nir.Val.Int(0), unwind)
        val decL = fresh()
        buf.branch(
          isZero,
          nir.Next.Label(doneL, Seq(nir.Val.Null)),
          nir.Next(decL)
        )
        buf.label(decL)
        val decoded = compressedLowering.genDecodeCompressedRef(
          buf,
          enc,
          nir.Type.Ptr,
          unwind,
          knownNonNull = true,
          needsPin = true
        )
        buf.jump(nir.Next.Label(doneL, Seq(decoded)))
      } else {
        val raw = buf.let(
          nir.Op.Load(nir.Type.Ptr, slotPtr, Some(nir.MemoryOrder.Acquire)),
          unwind
        )
        buf.jump(nir.Next.Label(doneL, Seq(raw)))
      }

      buf.label(slowL)
      val slowRes = buf.call(ty, genVal(buf, ptr), loweredArgs, nir.Next.None)
      val slowPtr = toPtrArg(slowRes)
      buf.jump(nir.Next.Label(doneL, Seq(slowPtr)))

      buf.label(doneL, Seq(merged))
      fromPtrRet(merged, ty.ret)
    }

    def genWeakRefRefersToInline(): Unit = {
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = toPtrArg(loweredArgs(0))
      val expectedPtr = toPtrArg(loweredArgs(1))
      if (buf.size > HelixInlineBarrierMaxInsts) {
        buf.let(
          n,
          nir.Op.Call(ty = ty, ptr = genVal(buf, ptr), args = loweredArgs),
          unwind
        )
        return
      }
      val knownNonNullSlot = canonLocal(args(0)).exists(fieldPtrLocals.contains)
      val fastL = fresh()
      val slowL = fresh()
      val doneL = fresh()
      val merged = nir.Val.Local(fresh(), nir.Type.Bool)
      if (!knownNonNullSlot) {
        val isNullSlot =
          buf.comp(nir.Comp.Ieq, nir.Type.Ptr, slotPtr, nir.Val.Null, unwind)
        val nullSlotL = fresh()
        val nonNullSlotL = fresh()
        buf.branch(isNullSlot, nir.Next(nullSlotL), nir.Next(nonNullSlotL))

        buf.label(nullSlotL)
        val expIsNull =
          buf.comp(nir.Comp.Ieq, nir.Type.Ptr, expectedPtr, nir.Val.Null, unwind)
        buf.jump(nir.Next.Label(doneL, Seq(expIsNull)))

        buf.label(nonNullSlotL)
      }
      // `refersTo` never resurrects (no SATB enqueue needed during Old Mark),
      // so fast path holds whenever `(evacActive | weakProcFlags) == 0`.
      val isSlow = genWeakRefStateCheck(includeMarking = false)
      buf.branch(isSlow, nir.Next(slowL), nir.Next(fastL))

      buf.label(fastL)
      val curPtr =
        if (meta.usesCompressedRefs) {
          val enc = buf.let(
            nir.Op.Load(nir.Type.Int, slotPtr, Some(nir.MemoryOrder.Acquire)),
            unwind
          )
          val isZero =
            buf.comp(nir.Comp.Ieq, nir.Type.Int, enc, nir.Val.Int(0), unwind)
          val decL = fresh()
          val cmpL = fresh()
          val decMerged = nir.Val.Local(fresh(), nir.Type.Ptr)
          buf.branch(
            isZero,
            nir.Next.Label(cmpL, Seq(nir.Val.Null)),
            nir.Next(decL)
          )
          buf.label(decL)
          val decoded = compressedLowering.genDecodeCompressedRef(
            buf,
            enc,
            nir.Type.Ptr,
            unwind,
            knownNonNull = true,
            needsPin = false
          )
          buf.jump(nir.Next.Label(cmpL, Seq(decoded)))
          buf.label(cmpL, Seq(decMerged))
          decMerged
        } else {
          buf.let(
            nir.Op.Load(nir.Type.Ptr, slotPtr, Some(nir.MemoryOrder.Acquire)),
            unwind
          )
        }
      val eqRes =
        buf.comp(nir.Comp.Ieq, nir.Type.Ptr, curPtr, expectedPtr, unwind)
      buf.jump(nir.Next.Label(doneL, Seq(eqRes)))

      buf.label(slowL)
      val slowRes = buf.call(ty, genVal(buf, ptr), loweredArgs, nir.Next.None)
      buf.jump(nir.Next.Label(doneL, Seq(slowRes)))

      buf.label(doneL, Seq(merged))
      buf.let(n, copyOrNamedValue(n, ty.ret, merged), unwind)
    }

    def genWideAtomicLoad(name: String): Unit = {
      val isExplicit = name.contains("_explicit_")
      val knownOrder =
        if (!isExplicit) Some(nir.MemoryOrder.SeqCst)
        else
          resolveAtomicOrder(args(1)).map {
            case nir.MemoryOrder.Release | nir.MemoryOrder.AcqRel =>
              nir.MemoryOrder.Acquire
            case other => other
          }
      val loweredArgs = args.map(genVal(buf, _))
      val slotArg = loweredArgs.head
      val rawRet = knownOrder match {
        case Some(loadOrder) if buf.size <= HelixInlineBarrierMaxInsts =>
          val slotPtr = toPtrArg(slotArg)
          val loadedPtr = buf.let(
            nir.Op.Load(nir.Type.Ptr, slotPtr, Some(loadOrder)),
            unwind
          )
          val retTy = ty.ret
          if (retTy == nir.Type.Ptr) loadedPtr
          else if (isHelixReferenceType(retTy))
            buf.conv(nir.Conv.Bitcast, retTy, loadedPtr, unwind)
          else if (retTy == nir.Type.Size)
            buf.conv(nir.Conv.Ptrtoint, nir.Type.Size, loadedPtr, unwind)
          else loadedPtr
        case _ =>
          val callRes = buf.let(
            nir.Op.Call(
              ty = ty,
              ptr = genVal(buf, ptr),
              args = loweredArgs
            ),
            unwind
          )
          clearCachedBarriers()
          callRes
      }
      val retTy = ty.ret
      if (retTy == nir.Type.Ptr || isHelixReferenceType(retTy)) {
        val resolved =
          genLoadBarrier(
            buf,
            rawRet,
            slotArg,
            retTy,
            unwind,
            allowCachedFlag = true,
            nullGuardFirst = true,
            isWide = true
          )
        buf.let(n, copyOrNamedValue(n, retTy, resolved), unwind)
      } else if (retTy == nir.Type.Size) {
        val asPtr = buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, rawRet, unwind)
        val resolvedPtr =
          genLoadBarrier(
            buf,
            asPtr,
            slotArg,
            nir.Type.Ptr,
            unwind,
            allowCachedFlag = true,
            nullGuardFirst = true,
            isWide = true
          )
        buf.let(n, nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Size, resolvedPtr), unwind)
      } else {
        buf.let(n, nir.Op.Copy(rawRet), unwind)
      }
    }

    def genWideAtomicStore(name: String): Unit = {
      val isExplicit = name.contains("_explicit_")
      val knownOrder =
        if (!isExplicit) Some(nir.MemoryOrder.SeqCst)
        else
          resolveAtomicOrder(args(2)).map {
            case nir.MemoryOrder.Acquire | nir.MemoryOrder.AcqRel =>
              nir.MemoryOrder.Release
            case other => other
          }
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = loweredArgs.head
      val storeVal = loweredArgs(1)
      genSatbPreWrite(buf, slotPtr, unwind, allowCachedFlag = true, isWide = true)
      knownOrder match {
        case Some(storeOrder) if buf.size <= HelixInlineBarrierMaxInsts =>
          buf.let(
            n,
            nir.Op.Store(
              nir.Type.Ptr,
              toPtrArg(slotPtr),
              toPtrArg(storeVal),
              Some(storeOrder)
            ),
            unwind
          )
        case _ =>
          buf.let(n, nir.Op.Call(ty = ty, ptr = genVal(buf, ptr), args = loweredArgs), unwind)
          clearCachedBarriers()
      }
      genCardPostWrite(buf, slotPtr, storeVal, unwind)
    }

    def genWideAtomicExchange(): Unit = {
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = loweredArgs.head
      val storeVal = loweredArgs(1)
      genSatbPreWrite(buf, slotPtr, unwind, allowCachedFlag = true, isWide = true)
      val rawRet = buf.let(
        nir.Op.Call(ty = ty, ptr = genVal(buf, ptr), args = loweredArgs),
        unwind
      )
      clearCachedBarriers()
      genCardPostWrite(buf, slotPtr, storeVal, unwind)
      val retTy = ty.ret
      if (retTy == nir.Type.Ptr || isHelixReferenceType(retTy)) {
        val resolved =
          genLoadBarrier(buf, rawRet, nir.Val.Null, retTy, unwind, allowCachedFlag = false, isWide = true)
        buf.let(n, copyOrNamedValue(n, retTy, resolved), unwind)
      } else if (retTy == nir.Type.Size) {
        val asPtr = buf.conv(nir.Conv.Inttoptr, nir.Type.Ptr, rawRet, unwind)
        val resolvedPtr =
          genLoadBarrier(buf, asPtr, nir.Val.Null, nir.Type.Ptr, unwind, allowCachedFlag = false, isWide = true)
        buf.let(n, nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Size, resolvedPtr), unwind)
      } else {
        buf.let(n, nir.Op.Copy(rawRet), unwind)
      }
    }

    def genWideAtomicCas(name: String): Unit = {
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = loweredArgs(0)
      val expPtr = loweredArgs(1)
      val desired = toSizeArg(loweredArgs(2))
      val isExplicit = name.contains("_explicit_")
      val isWeak = name.contains("_weak_")
      val succOrder = if (isExplicit) loweredArgs(3) else nir.Val.Int(-1)
      val failOrder = if (isExplicit) loweredArgs(4) else nir.Val.Int(-1)
      val weakFlag = if (isWeak) nir.Val.True else nir.Val.False
      buf.let(
        n,
        nir.Op.Call(
          GCHelixAtomicCasIntptrSig,
          GCHelixAtomicCasIntptr,
          Seq(slotPtr, expPtr, desired, succOrder, failOrder, weakFlag)
        ),
        unwind
      )
    }

    if (extName.contains(GCPinName)) {
      if (platform.useHelixGCBarriers) {
        buf.call(
          GCHelixPinSig,
          GCHelixPin,
          Seq(genVal(buf, args.head)),
          nir.Next.None
        )
      }
      true
    } else if (!platform.useHelixGCBarriers) {
      false
    } else if (extName.contains(GCHelixWeakRefGetName)) {
      genWeakRefGetInline()
      true
    } else if (extName.contains(GCHelixWeakRefRefersToName)) {
      genWeakRefRefersToInline()
      true
    } else if (extName.exists(
          compressedLowering.tryGenAtomicRefCall(
            buf,
            n,
            _,
            ty,
            args,
            genVal,
            copyOrNamedValue,
            resolveAtomicOrder,
            (b, loaded, slot, rTy) =>
              // PITFALL: callback executes inside `nonNullL`, which does not
              // dominate `doneL`; only reuse an already-dominating cached flag.
              genLoadBarrier(
                b,
                loaded,
                slot,
                rTy,
                unwind,
                allowCachedFlag = cachedIsEvac.isDefined,
                nullGuardFirst = false,
                isWide = false,
                knownNonNull = true
              ),
            (b, slot) =>
              genSatbPreWrite(
                b,
                slot,
                unwind,
                allowCachedFlag = true,
                isWide = false
              ),
            (b, slot, v) => genCardPostWrite(b, slot, v, unwind, guaranteedInHeap = false),
            unwind
          )
        )) {
      true
    } else if (extName.exists(HelixAtomicRefLoadNames.contains)) {
      genWideAtomicLoad(extName.get)
      true
    } else if (extName.exists(HelixAtomicRefStoreNames.contains)) {
      genWideAtomicStore(extName.get)
      true
    } else if (extName.exists(HelixAtomicRefExchangeNames.contains)) {
      genWideAtomicExchange()
      true
    } else if (extName.exists(HelixAtomicRefCasNames.contains)) {
      genWideAtomicCas(extName.get)
      true
    } else if (extName.exists(HelixAtomicLoadNames.contains)) {
      genWideAtomicLoad(extName.get)
      true
    } else if (extName.exists(HelixAtomicStoreNames.contains)) {
      genWideAtomicStore(extName.get)
      true
    } else if (extName.exists(HelixAtomicExchangeNames.contains)) {
      genWideAtomicExchange()
      true
    } else if (extName.exists(HelixAtomicCasNames.contains)) {
      genWideAtomicCas(extName.get)
      true
    } else {
      false
    }
  }

  /** Helix GC Loaded Value Barrier (LVB): Ensures any loaded heap reference pointing into the active evacuation Collection Set is forwarded to its To-Space
   *  copy and the slot is self-healed.
   */
  private def genLoadBarrier(
      buf: nir.InstructionBuilder,
      loadedVal: nir.Val,
      slotPtr: nir.Val,
      resultTy: nir.Type,
      unwind: => nir.Next,
      allowCachedFlag: Boolean = true,
      nullGuardFirst: Boolean = false,
      isWide: Boolean = false,
      lazySlotPtr: Option[() => nir.Val] = None,
      knownNonNull: Boolean = false,
      knownHeapOnly: Boolean = false
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val = {
    import buf._
    val useWideEntry = isWide && meta.usesCompressedRefs
    val barrierSlow =
      if (useWideEntry) GCHelixLoadBarrierWide else GCHelixLoadBarrier
    val barrierFast =
      if (useWideEntry) GCHelixLoadBarrierWideFast else GCHelixLoadBarrierFast
    val rawPtr =
      if (loadedVal.ty == nir.Type.Ptr) loadedVal
      else conv(nir.Conv.Bitcast, nir.Type.Ptr, loadedVal, unwind)
    val barrierSig = helixLoadBarrierSig(meta)
    def loadBarrierCallSig(assumeNonNull: Boolean): nir.Type.Function =
      if (!assumeNonNull) barrierSig
      else
        resultTy match {
          case nir.Type.Ref(name, exact, _)
              if resultTy != nir.Type.Unit &&
                resultTy != nir.Type.Null &&
                resultTy != nir.Type.Nothing =>
            barrierSig.copy(
              ret = nir.Type.Ref(name, exact, nullable = false)
            )
          case nir.Type.Array(elem, _) =>
            barrierSig.copy(
              ret = nir.Type.Array(elem, nullable = false)
            )
          case _ => barrierSig
        }

    if (buf.size > HelixInlineBarrierMaxInsts || coldBarrierBlocks.contains(currentBlockId)) {
      val effectiveSlotPtr = lazySlotPtr match {
        case Some(mk) => mk()
        case None     => slotPtr
      }
      val callSig = loadBarrierCallSig(knownNonNull)
      val fastPtr = call(
        callSig,
        barrierFast,
        Seq(rawPtr, effectiveSlotPtr),
        nir.Next.None
      )
      return (if (resultTy == callSig.ret) fastPtr
              else conv(nir.Conv.Bitcast, resultTy, fastPtr, unwind))
    }

    val inlineColdCsetFilter =
      (HelixInlineCsetFilterMaxInsts > 0 &&
        buf.size <= HelixInlineCsetFilterMaxInsts) ||
        (HelixInlineLoopCsetFilterMaxInsts > 0 &&
        buf.size <= HelixInlineLoopCsetFilterMaxInsts &&
        loopMemberBlocks.contains(currentBlockId))
    val guaranteedInHeapIfNonNull =
      knownHeapOnly && !programAnalysis.hasCustomOffHeapObjects

    def emitColdSlowBlock(
        slowEntryL: nir.Local,
        doneTargetL: nir.Local,
        assumeNonNull: Boolean
    ): Unit = {
      label(slowEntryL)
      if (inlineColdCsetFilter) {
        val callL = fresh()
        val sizeTy = nir.Type.Size
        val ptrInt = conv(nir.Conv.Ptrtoint, sizeTy, rawPtr, nir.Next.None)
        // Load cold-only `csetTable` filter metadata monotonically (1-cycle plain
        // `ldr`/`mov` on ARM64/x86-64, zero fence) so LLVM LICM never hoists
        // these cold-block loads into hot function prologues / loop preheaders
        // or inflates callee-saved register spills on the `evacActive == 0` path.
        val coldOrder = Some(nir.MemoryOrder.Monotonic)
        val heapBase = load(
          sizeTy,
          genHelixStateFieldPtr(buf, GCHelixStateHeapBaseIdx, nir.Next.None),
          nir.Next.None,
          coldOrder
        )
        val off = bin(nir.Bin.Isub, sizeTy, ptrInt, heapBase, nir.Next.None)
        if (!(guaranteedInHeapIfNonNull && assumeNonNull)) {
          val checkCsetL = fresh()
          val heapSize = load(
            sizeTy,
            genHelixStateFieldPtr(buf, GCHelixStateHeapSizeIdx, nir.Next.None),
            nir.Next.None,
            coldOrder
          )
          val inHeap = comp(nir.Comp.Ult, sizeTy, off, heapSize, nir.Next.None)
          branch(
            inHeap,
            nir.Next(checkCsetL),
            nir.Next.Label(doneTargetL, Seq(loadedVal))
          )
          label(checkCsetL)
        }
        val shiftByte = load(
          nir.Type.Byte,
          genHelixStateFieldPtr(buf, GCHelixStateRegionShiftIdx, nir.Next.None),
          nir.Next.None,
          coldOrder
        )
        val shiftSize = conv(nir.Conv.Zext, sizeTy, shiftByte, nir.Next.None)
        val rIdx = bin(nir.Bin.Lshr, sizeTy, off, shiftSize, nir.Next.None)
        val csetTable = load(
          nir.Type.Ptr,
          genHelixStateFieldPtr(buf, GCHelixStateCSetTableIdx, nir.Next.None),
          nir.Next.None,
          coldOrder
        )
        val csetSlot = elem(nir.Type.Byte, csetTable, Seq(rIdx), nir.Next.None)
        // `csetTable` contents are mutated at STW safepoints: load monotonically
        // and never attach `!invariant.load` to `csetTable` elements.
        val csetByte = load(
          nir.Type.Byte,
          csetSlot,
          nir.Next.None,
          Some(nir.MemoryOrder.Monotonic)
        )
        val inCset =
          comp(nir.Comp.Ine, nir.Type.Byte, csetByte, nir.Val.Byte(0), nir.Next.None)
        branch(
          inCset,
          nir.Next(callL),
          nir.Next.Label(doneTargetL, Seq(loadedVal))
        )

        label(callL)
      }
      val effectiveSlotPtr = lazySlotPtr match {
        case Some(mk) => mk()
        case None     => slotPtr
      }
      val callSig = loadBarrierCallSig(assumeNonNull)
      val forwardedPtr = call(
        callSig,
        barrierSlow,
        Seq(rawPtr, effectiveSlotPtr),
        nir.Next.None
      )
      val forwardedTyped =
        if (resultTy == callSig.ret) forwardedPtr
        else conv(nir.Conv.Bitcast, resultTy, forwardedPtr, unwind)
      jump(nir.Next.Label(doneTargetL, Seq(forwardedTyped)))
    }

    // PITFALL: When a dominating `cachedIsEvac` is already in a register, take
    // the single-branch reuse path below rather than re-loading `evacActive`
    // inside `checkEvacL`. Conversely, when `cachedIsEvac` is empty, `checkEvacL`
    // does NOT dominate `doneL` (the `isNull` fast edge skips it), so never
    // assign `cachedIsEvac` inside `checkEvacL`.
    if (nullGuardFirst && !(allowCachedFlag && cachedIsEvac.isDefined)) {
      val isNull = comp(nir.Comp.Ieq, nir.Type.Ptr, rawPtr, nir.Val.Null, unwind)
      val checkEvacL = fresh()
      val slowL = fresh()
      val doneL = fresh()
      val merged = nir.Val.Local(fresh(), resultTy)
      val nullResult =
        if (resultTy == nir.Type.Ptr) nir.Val.Null
        else nir.Val.Zero(resultTy).canonicalize

      branch(isNull, nir.Next.Label(doneL, Seq(nullResult)), nir.Next(checkEvacL))

      label(checkEvacL)
      val evacPtr = genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, unwind)
      val evac = load(nir.Type.Byte, evacPtr, unwind)
      val isEvac = comp(nir.Comp.Ine, nir.Type.Byte, evac, nir.Val.Byte(0), unwind)
      branch(isEvac, nir.Next(slowL), nir.Next.Label(doneL, Seq(loadedVal)))

      emitColdSlowBlock(slowL, doneL, assumeNonNull = true)

      label(doneL, Seq(merged))
      return merged
    }

    val isEvac =
      if (allowCachedFlag) {
        cachedIsEvac.getOrElse {
          val evacPtr = genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, unwind)
          val evac = load(nir.Type.Byte, evacPtr, unwind)
          val cond = comp(nir.Comp.Ine, nir.Type.Byte, evac, nir.Val.Byte(0), unwind)
          cachedIsEvac = Some(cond)
          cond
        }
      } else {
        val evacPtr = genHelixStateFieldPtr(buf, GCHelixStateEvacIdx, unwind)
        val evac = load(nir.Type.Byte, evacPtr, unwind)
        comp(nir.Comp.Ine, nir.Type.Byte, evac, nir.Val.Byte(0), unwind)
      }

    val slowL = fresh()
    val doneL = fresh()
    val merged = nir.Val.Local(fresh(), resultTy)

    // Hot path stays a single unlikely branch (`isEvac != 0`), while the cold
    // block filters NULL/off-heap and non-CSet heap references inline and sinks
    // `slotPtr` GEP materialization to true CSet hits.
    branch(isEvac, nir.Next(slowL), nir.Next.Label(doneL, Seq(loadedVal)))

    emitColdSlowBlock(slowL, doneL, assumeNonNull = knownNonNull)

    label(doneL, Seq(merged))
    merged
  }

  /** Helix GC SATB pre-write barrier: records overwritten heap references while concurrent old marking is active.
   */
  private def genSatbPreWrite(
      buf: nir.InstructionBuilder,
      slotPtr: nir.Val,
      unwind: => nir.Next,
      allowCachedFlag: Boolean = true,
      isWide: Boolean = false
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    import buf._
    val useWideEntry = isWide && meta.usesCompressedRefs
    val satbSlow =
      if (useWideEntry) GCHelixSatbBarrierWide else GCHelixSatbBarrier
    val satbFast =
      if (useWideEntry) GCHelixSatbWideFast else GCHelixSatbFast
    if (buf.size > HelixInlineBarrierMaxInsts || coldBarrierBlocks.contains(currentBlockId)) {
      call(GCHelixSatbBarrierSig, satbFast, Seq(slotPtr), nir.Next.None)
      return
    }
    val isMarking =
      if (allowCachedFlag) {
        cachedIsMarking.getOrElse {
          val markPtr = genHelixStateFieldPtr(buf, GCHelixStateMarkingIdx, unwind)
          val marking = load(nir.Type.Byte, markPtr, unwind)
          val cond = comp(nir.Comp.Ine, nir.Type.Byte, marking, nir.Val.Byte(0), unwind)
          cachedIsMarking = Some(cond)
          cond
        }
      } else {
        val markPtr = genHelixStateFieldPtr(buf, GCHelixStateMarkingIdx, unwind)
        val marking = load(nir.Type.Byte, markPtr, unwind)
        comp(nir.Comp.Ine, nir.Type.Byte, marking, nir.Val.Byte(0), unwind)
      }
    val slowL = fresh()
    val doneL = fresh()
    branch(isMarking, nir.Next(slowL), nir.Next(doneL))
    label(slowL)
    call(GCHelixSatbBarrierSig, satbSlow, Seq(slotPtr), nir.Next.None)
    jump(nir.Next(doneL))
    label(doneL)
  }

  /** Helix GC post-write card mark (512B card granularity). When `guaranteedInHeap` is true (non-module, non-SafeZone class fields and heap reference arrays),
   *  emits a branchless 2-instruction biased card mark (`cardTableBias[slot >> 9] = 1`) with zero extra basic blocks.
   */
  private def genCardPostWrite(
      buf: nir.InstructionBuilder,
      slotPtr: nir.Val,
      value: nir.Val,
      unwind: => nir.Next,
      guaranteedInHeap: Boolean = false
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    if (isHelixConstantNonHeap(value)) return
    import buf._
    val sizeTy = nir.Type.Size
    val slotInt = conv(nir.Conv.Ptrtoint, sizeTy, slotPtr, unwind)
    if (guaranteedInHeap) {
      // Branchless 2-instruction card mark adds zero basic blocks, so always
      // emit inline regardless of function size. Cache `cardTableBias` across
      // safepoint-free regions so the STW-swappable double card table reloads
      // cleanly after any safepoint while avoiding redundant loads in a block.
      val cardIdx = bin(nir.Bin.Lshr, sizeTy, slotInt, nir.Val.Size(9), unwind)
      val cardBias = cachedCardTableBias.getOrElse {
        val b = load(
          nir.Type.Ptr,
          genHelixStateFieldPtr(buf, GCHelixStateCardTableBiasIdx, unwind),
          unwind
        )
        cachedCardTableBias = Some(b)
        b
      }
      val cardPtr = elem(nir.Type.Byte, cardBias, Seq(cardIdx), unwind)
      // Monotonic (C11 memory_order_relaxed) byte store compiles to the same
      // single strb/mov instruction on ARM64/x86_64 while remaining race-free
      // with HelixBarrier_MarkCardYoungOnly's CAS(CLEAN -> YOUNG_ONLY).
      store(
        nir.Type.Byte,
        cardPtr,
        nir.Val.Byte(1),
        unwind,
        Some(nir.MemoryOrder.Monotonic)
      )
    } else if (buf.size > HelixInlineBarrierMaxInsts || coldBarrierBlocks.contains(currentBlockId)) {
      call(GCHelixSatbBarrierSig, GCHelixCardFast, Seq(slotPtr), nir.Next.None)
    } else {
      val heapBase =
        load(sizeTy, genHelixStateFieldPtr(buf, GCHelixStateHeapBaseIdx, unwind), unwind)
      val heapSize =
        load(sizeTy, genHelixStateFieldPtr(buf, GCHelixStateHeapSizeIdx, unwind), unwind)
      val offset = bin(nir.Bin.Isub, sizeTy, slotInt, heapBase, unwind)
      val inHeap = comp(nir.Comp.Ult, sizeTy, offset, heapSize, unwind)

      val markL = fresh()
      val doneL = fresh()
      branch(inHeap, nir.Next(markL), nir.Next(doneL))

      label(markL)
      val cardIdx = bin(nir.Bin.Lshr, sizeTy, offset, nir.Val.Size(9), unwind)
      val cardTable =
        load(nir.Type.Ptr, genHelixStateFieldPtr(buf, GCHelixStateCardTableIdx, unwind), unwind)
      val cardPtr = elem(nir.Type.Byte, cardTable, Seq(cardIdx), unwind)
      store(
        nir.Type.Byte,
        cardPtr,
        nir.Val.Byte(1),
        unwind,
        Some(nir.MemoryOrder.Monotonic)
      )
      jump(nir.Next(doneL))
      label(doneL)
    }
  }

  private lazy val boxedPtrRawFieldOffset: Option[Long] =
    meta.analysis.infos.get(nir.Rt.BoxedPtr.name).collect {
      case cls: scala.scalanative.linker.Class if meta.layout(cls).hasConservativeFields =>
        meta.layout(cls).layout.rawPointerFieldsOffsets.head.toLong
    }

  def isBoxedPtrType(ty: nir.Type): Boolean = ty match {
    case nir.Type.Ref(name, _, _) => name == nir.Rt.BoxedPtr.name
    case _                        => false
  }

  def isBoxedPtrVal(v: nir.Val): Boolean =
    v != nir.Val.Null && !v.isInstanceOf[nir.Val.Zero] && isBoxedPtrType(v.ty)

  /** Inline escape-site registration for `final class scala.scalanative.unsafe.Ptr`: stack-ephemeral `BoxedPtr`s (e.g. `UTF_8.decodeLoop` / `array.at(off)`
   *  temporaries that never escape to the heap or upcast to `java.lang.Object`) register ZERO `specialObjects` entries and are pinned directly via
   *  `HELIX_REGION_FLAG_RAW_PTR` if live on a thread stack/register during STW. When a `BoxedPtr` escapes into a heap slot or loses its static `Ptr` type
   *  (upcast to `Object`/raw ptr), this emits a fast inline null + unsigned `(rawAddr - heapBase) <u heapSize` guard calling the cold
   *  `scalanative_GC_helix_register_raw_ptr_owner(obj)` helper ONLY for in-heap interior pointers.
   */
  def emitBoxedPtrEscapeRegister(
      buf: nir.InstructionBuilder,
      origPtrVal: nir.Val,
      loweredPtrVal: nir.Val
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    if (!platform.useHelixGCBarriers || !isBoxedPtrVal(origPtrVal)) return
    val rawOff = boxedPtrRawFieldOffset.getOrElse {
      throw new IllegalStateException(
        s"Helix GC: BoxedPtr (${nir.Rt.BoxedPtr.name.show}) is reachable in escape registration but has no raw pointer field offset in FieldLayout"
      )
    }
    import buf._
    val sizeTy = nir.Type.Size
    val objPtr =
      if (loweredPtrVal.ty == nir.Type.Ptr) loweredPtrVal
      else conv(nir.Conv.Bitcast, nir.Type.Ptr, loweredPtrVal, nir.Next.None)
    val doneL = fresh()
    val checkHeapL = fresh()
    val knownNonNull =
      isNonNullableRefType(origPtrVal.ty) ||
        canonLocal(origPtrVal).exists(freshSatbFreeObjects.contains)
    if (!knownNonNull) {
      val notNull =
        comp(nir.Comp.Ine, nir.Type.Ptr, objPtr, nir.Val.Null, nir.Next.None)
      branch(notNull, nir.Next(checkHeapL), nir.Next(doneL))
      label(checkHeapL)
    }
    val rawFieldPtr =
      elem(nir.Type.Byte, objPtr, Seq(nir.Val.Size(rawOff)), nir.Next.None)
    val rawVal = load(nir.Type.Ptr, rawFieldPtr, nir.Next.None)
    val rawAddr = conv(nir.Conv.Ptrtoint, sizeTy, rawVal, nir.Next.None)
    val heapBase = load(
      sizeTy,
      genHelixStateFieldPtr(buf, GCHelixStateHeapBaseIdx, nir.Next.None),
      nir.Next.None
    )
    val heapSize = load(
      sizeTy,
      genHelixStateFieldPtr(buf, GCHelixStateHeapSizeIdx, nir.Next.None),
      nir.Next.None
    )
    val off = bin(nir.Bin.Isub, sizeTy, rawAddr, heapBase, nir.Next.None)
    val inHeap = comp(nir.Comp.Ult, sizeTy, off, heapSize, nir.Next.None)
    val regL = fresh()
    branch(inHeap, nir.Next(regL), nir.Next(doneL))
    label(regL)
    call(
      GCHelixRegisterRawPtrOwnerSig,
      GCHelixRegisterRawPtrOwner,
      Seq(objPtr),
      nir.Next.None
    )
    jump(nir.Next(doneL))
    label(doneL)
  }

  /** Evacuates-and-pins a heap pointer before storing it into off-heap C/OS memory (e.g. `epoll_event.data`, `kevent.udata`, native structs, or extern-escaping
   *  `stackalloc` structs) so concurrent moving collections never relocate the object behind the kernel or native library's back. In-heap destinations and
   *  non-heap stored values skip the cold C helper via unsigned range checks `(addr - heapBase) <_u heapSize`.
   *
   *  Trade-off: because the compiler and GC cannot track when an arbitrary off-heap slot is cleared or freed, `scalanative_GC_helix_pin_raw_ptr` must
   *  conservatively permanently pin the object's region until the object dies (cleared at Old Final-Mark / Full STW). Hot runtime paths with call-scoped
   *  lifetimes (such as `java.util.zip.{Deflater,Inflater}`) should pass pointers to a `scalanative_*` C helper under `GC.pinScoped`/`GC.unpinScoped` (or use
   *  `StableRef`) rather than storing raw heap pointers into off-heap structs from Scala.
   */
  private def emitOffHeapRawPtrStorePin(
      buf: nir.InstructionBuilder,
      ty: nir.Type,
      slotPtr: nir.Val,
      storeVal: nir.Val,
      knownOffHeapDest: Boolean,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val = {
    import buf._
    val sizeTy = nir.Type.Size
    val heapBase = load(
      sizeTy,
      genHelixStateFieldPtr(buf, GCHelixStateHeapBaseIdx, unwind),
      unwind
    )
    val heapSize = load(
      sizeTy,
      genHelixStateFieldPtr(buf, GCHelixStateHeapSizeIdx, unwind),
      unwind
    )
    val doneL = fresh()
    val mergedVal = nir.Val.Local(fresh(), ty)
    if (!knownOffHeapDest) {
      val checkValL = fresh()
      val slotInt = conv(nir.Conv.Ptrtoint, sizeTy, slotPtr, unwind)
      val slotOff = bin(nir.Bin.Isub, sizeTy, slotInt, heapBase, unwind)
      val slotOffHeap = comp(nir.Comp.Uge, sizeTy, slotOff, heapSize, unwind)
      branch(
        slotOffHeap,
        nir.Next(checkValL),
        nir.Next.Label(doneL, Seq(storeVal))
      )
      label(checkValL)
    }
    val isWideRef = isHelixReferenceType(ty)
    val ptrVal =
      if (ty == nir.Type.Ptr) storeVal
      else if (isWideRef) conv(nir.Conv.Bitcast, nir.Type.Ptr, storeVal, unwind)
      else storeVal
    val valInt =
      if (ty == nir.Type.Ptr || isWideRef)
        conv(nir.Conv.Ptrtoint, sizeTy, ptrVal, unwind)
      else if (ty == sizeTy) storeVal
      else conv(nir.Conv.ZSizeCast, sizeTy, storeVal, unwind)
    val valOff = bin(nir.Bin.Isub, sizeTy, valInt, heapBase, unwind)
    val valInHeap = comp(nir.Comp.Ult, sizeTy, valOff, heapSize, unwind)
    val pinL = fresh()
    branch(valInHeap, nir.Next(pinL), nir.Next.Label(doneL, Seq(storeVal)))

    label(pinL)
    val rawPtrArg =
      if (ty == nir.Type.Ptr || isWideRef) ptrVal
      else conv(nir.Conv.Inttoptr, nir.Type.Ptr, storeVal, unwind)
    val pinnedPtr = call(
      GCHelixPinRawPtrSig,
      GCHelixPinRawPtr,
      Seq(rawPtrArg),
      nir.Next.None
    )
    val pinnedTyped =
      if (ty == nir.Type.Ptr) pinnedPtr
      else if (isWideRef) conv(nir.Conv.Bitcast, ty, pinnedPtr, unwind)
      else conv(nir.Conv.Ptrtoint, ty, pinnedPtr, unwind)
    jump(nir.Next.Label(doneL, Seq(pinnedTyped)))

    label(doneL, Seq(mergedVal))
    mergedVal
  }
}

private[scalanative] object HelixLowering {
  final case class StoreBarrierHints(
      objCanon: Option[nir.Local],
      elideSatb: Boolean,
      elideCardMark: Boolean,
      guaranteedInHeap: Boolean
  )

  object StoreBarrierHints {
    val Default: StoreBarrierHints =
      StoreBarrierHints(None, elideSatb = false, elideCardMark = false, guaranteedInHeap = false)
  }
}
