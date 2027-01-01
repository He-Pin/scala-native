// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.nir.ControlFlow.{Block, Graph}

/** Pre-lowering NIR innermost leaf-loop strip-mining, 64-bit widened affine strip range-check elimination (RCE), and dual-gate (`evacActive == 0` /
 *  `(evacActive | markingActive) == 0`) barrier-free loop versioning for Helix GC.
 *
 *  Eliminates per-element Loaded Value Barrier (LVB) branches/calls, Yuasa-SATB pre-write barriers, inline safepoint memory fences, loop-invariant read/write
 *  array null & bounds checks, intra-cluster multi-block `GCHelixPinRefReg` barriers, and redundant 64-bit compressed-reference decode/re-encode pairs inside
 *  hot leaf loops while preserving exact Java/Scala exception semantics, bounded Time-To-Safepoint (TTSP), and full `HelixBarrierVerifier` (`V1`..`V6`)
 *  soundness (mechanically proved in `HelixBarrierSoundness.lean` Section 4 and `HelixLoopVersioning.tla`).
 */
private[scalanative] object HelixLoopVersioning {

  final val CountedStripElements = 1024L
  final val UncountedStripIters = 256
  private final val MaxMethodInsts = 4096
  private final val MaxLoopBlocks = 24
  private final val MaxLoopInsts = 128
  private final val MaxLoopsPerMethod = 8
  private final val MaxRceArraysPerLoop = 6
  private final val MaxHoistedFieldLoads = 6
  private final val MaxAffineIndexOffset = 1024
  private final val MaxCountedPositiveStride = 64

  final case class PreEncodeSpec(
      encodedId: nir.Local,
      targetVal: nir.Val,
      slotTy: nir.Type
  )

  final case class PreEncodedCompSpec(
      comp: nir.Comp,
      fastLoadId: nir.Local,
      encodedId: nir.Local,
      rhsIsFastLoad: Boolean = false,
      rhsIsZeroConst: Boolean = false
  )

  final case class SunkDecodeSpec(
      loadId: nir.Local,
      rawEncId: nir.Local,
      slotTy: nir.Type,
      knownNonNull: Boolean,
      needsPin: Boolean,
      recordSafeHeapLoad: Boolean
  )

  final case class Result(
      insts: Seq[nir.Inst],
      rewrote: Boolean,
      evacGateBlocks: Set[nir.Local],
      evacAndMarkingGateBlocks: Set[nir.Local],
      mustNotEvacFastBlocks: Set[nir.Local],
      mustNotMarkingFastBlocks: Set[nir.Local],
      suppressYieldBackedges: Set[(nir.Local, nir.Local)],
      fastRceArrayLoads: Set[nir.Local],
      fastRceArrayStores: Set[nir.Local],
      iterationConfinedFastRefLoads: Set[nir.Local],
      fastEqOnlyRefLoads: Set[nir.Local],
      fastCompressedRawEncLoads: Map[nir.Local, nir.Local],
      fastCompressedRawStores: Map[nir.Local, nir.Local],
      fastSetupPreEncodes: Map[nir.Local, Seq[PreEncodeSpec]],
      fastPreEncodedComparisons: Map[nir.Local, PreEncodedCompSpec],
      fastSetupPreloadCardBiasBlocks: Set[nir.Local] = Set.empty,
      fastSunkDecodes: Map[nir.Local, Seq[SunkDecodeSpec]] = Map.empty
  )

  object Result {
    def unchanged(insts: Seq[nir.Inst]): Result =
      Result(
        insts = insts,
        rewrote = false,
        evacGateBlocks = Set.empty,
        evacAndMarkingGateBlocks = Set.empty,
        mustNotEvacFastBlocks = Set.empty,
        mustNotMarkingFastBlocks = Set.empty,
        suppressYieldBackedges = Set.empty,
        fastRceArrayLoads = Set.empty,
        fastRceArrayStores = Set.empty,
        iterationConfinedFastRefLoads = Set.empty,
        fastEqOnlyRefLoads = Set.empty,
        fastCompressedRawEncLoads = Map.empty,
        fastCompressedRawStores = Map.empty,
        fastSetupPreEncodes = Map.empty,
        fastPreEncodedComparisons = Map.empty,
        fastSetupPreloadCardBiasBlocks = Set.empty,
        fastSunkDecodes = Map.empty
      )
  }

  private final case class AffineRceArraySpec(
      arr: nir.Val.Local,
      invBaseOpt: Option[nir.Val.Local],
      minOffset: Int,
      maxOffset: Int
  )

  private final case class AffineIndexExpr(
      invBaseOpt: Option[nir.Val.Local],
      constOffset: Int
  )

  private final case class HoistedFieldSpec(
      hoistedLocal: nir.Val.Local,
      objLocal: nir.Val.Local,
      fieldName: nir.Global.Member
  )

  private final case class CountedLoopSpec(
      idxParamPos: Int,
      idxParam: nir.Val.Local,
      boundVal: nir.Val,
      step: Int,
      isInclusive: Boolean,
      isIneExit: Boolean,
      headerCopyPrefix: Seq[nir.Inst.Let],
      condLetId: nir.Local,
      bodyNext: nir.Next.Label,
      exitNext: nir.Next.Label,
      rceArrays: Seq[AffineRceArraySpec]
  )

  private final case class LoopPlan(
      header: Block,
      bodyBlocks: IndexedSeq[Block],
      bodyIds: Set[nir.Local],
      forwardPreds: Set[nir.Local],
      backPreds: Set[nir.Local],
      exitIds: IndexedSeq[nir.Local],
      exitIdSet: Set[nir.Local],
      liveOutExitIds: IndexedSeq[nir.Local],
      liveOutExitIdSet: Set[nir.Local],
      singleExitParams: Seq[nir.Val.Local],
      liveOutVars: IndexedSeq[nir.Val.Local],
      hasLvbLoad: Boolean,
      needsMarkingZeroGate: Boolean,
      hoistedFields: Seq[HoistedFieldSpec],
      hoistedByLoadId: Map[nir.Local, nir.Val.Local],
      hoistedModules: Seq[(nir.Global.Top, nir.Val.Local)],
      hoistedModuleByName: Map[nir.Global.Top, nir.Val.Local],
      countedOpt: Option[CountedLoopSpec]
  ) {
    def needsAnyBarrierGate: Boolean = hasLvbLoad || needsMarkingZeroGate
  }

  private final case class FastClusterRecord(
      fastHeaderId: nir.Local,
      blockIds: Set[nir.Local],
      fastSetupLOpt: Option[nir.Local],
      hasMustNotEvac: Boolean,
      hasMustNotMarking: Boolean,
      fastIdxParamOpt: Option[nir.Local],
      rceArrayOffsetRanges: Map[(nir.Local, Option[nir.Local]), (Int, Int)],
      insts: Seq[nir.Inst]
  )

  def rewrite(
      defn: nir.Defn.Define,
      origInsts: Seq[nir.Inst],
      fresh: nir.Fresh,
      hasYieldPoints: Boolean,
      helixLowering: HelixLowering
  ): Result = {
    if (origInsts.size < 4 || origInsts.size > MaxMethodInsts) {
      return Result.unchanged(origInsts)
    }

    val cfg = Graph(origInsts)
    if (cfg.all.size < 2) return Result.unchanged(origInsts)

    val labelPos = mutable.Map.empty[nir.Local, Int]
    val blockOrder = mutable.ArrayBuffer.empty[nir.Local]
    val rawBlockInsts = mutable.Map.empty[nir.Local, IndexedSeq[nir.Inst]]
    locally {
      var curLabelOpt: Option[nir.Local] = None
      var curBuf: mutable.ArrayBuffer[nir.Inst] = null
      var pos = 0
      origInsts.foreach {
        case lbl @ nir.Inst.Label(id, _) =>
          curLabelOpt.foreach { prev =>
            rawBlockInsts(prev) = curBuf.toIndexedSeq
          }
          curLabelOpt = Some(id)
          curBuf = mutable.ArrayBuffer[nir.Inst](lbl)
          labelPos(id) = pos
          blockOrder += id
          pos += 1
        case inst =>
          if (curBuf != null) curBuf += inst
      }
      curLabelOpt.foreach { prev =>
        rawBlockInsts(prev) = curBuf.toIndexedSeq
      }
    }

    val origNullOnly = computeNullCheckOnlyLocals(defn, origInsts, helixLowering)

    val origDom = mutable.Map.empty[nir.Local, Set[nir.Local]]
    locally {
      val allIds = cfg.all.map(_.id).toSet
      val entryBlk = cfg.entry
      cfg.all.foreach { b =>
        origDom(b.id) = if (b eq entryBlk) Set(b.id) else allIds
      }
      var domChanged = true
      while (domChanged) {
        domChanged = false
        cfg.all.foreach { b =>
          if (b ne entryBlk) {
            val nonUnwPreds = b.inEdges.collect {
              case e if !e.next.isInstanceOf[nir.Next.Unwind] => e.from.id
            }
            val nextDom =
              if (nonUnwPreds.isEmpty) Set(b.id)
              else nonUnwPreds.map(origDom).reduce(_ intersect _) + b.id
            if (nextDom != origDom(b.id)) {
              origDom(b.id) = nextDom
              domChanged = true
            }
          }
        }
      }
    }

    val defOrigBlock = mutable.Map.empty[nir.Local, nir.Local]
    val blockUsedLocals = mutable.Map.empty[nir.Local, Set[nir.Local]]
    val allDefinedInBlock =
      mutable.Map.empty[nir.Local, IndexedSeq[nir.Val.Local]]
    cfg.all.foreach { blk =>
      val used = mutable.Set.empty[nir.Local]
      val defs = mutable.ArrayBuffer.empty[nir.Val.Local]
      defs ++= blk.params
      val uv = new nir.Traverse {
        override def onVal(v: nir.Val): Unit = v match {
          case nir.Val.Local(id, _) => used += id
          case _                    => super.onVal(v)
        }
        override def onInst(inst: nir.Inst): Unit = inst match {
          case _: nir.Inst.Label         => ()
          case nir.Inst.Let(id, op, unw) =>
            defs += nir.Val.Local(id, op.resty)
            onOp(op)
            onNext(unw)
          case other => super.onInst(other)
        }
      }
      blk.insts.foreach(uv.onInst)
      defs.foreach(d => defOrigBlock(d.id) = blk.id)
      blockUsedLocals(blk.id) = used.toSet
      allDefinedInBlock(blk.id) = defs.toIndexedSeq
    }

    val claimedBlocks = mutable.Set.empty[nir.Local]
    val plans = mutable.ArrayBuffer.empty[LoopPlan]

    cfg.all.foreach { header =>
      if (plans.size < MaxLoopsPerMethod && !header.isEntry &&
          !claimedBlocks.contains(header.id) &&
          labelPos.contains(header.id)) {
        val hPos = labelPos(header.id)
        val backPreds = mutable.Set.empty[Block]
        val forwardPreds = mutable.Set.empty[Block]
        var hasUnwindPred = false
        header.inEdges.foreach { e =>
          if (e.next.isInstanceOf[nir.Next.Unwind]) {
            hasUnwindPred = true
          } else {
            val pPos = labelPos.getOrElse(e.from.id, -1)
            if (pPos >= hPos) backPreds += e.from
            else if (pPos >= 0) forwardPreds += e.from
            else hasUnwindPred = true
          }
        }

        if (!hasUnwindPred && backPreds.nonEmpty && forwardPreds.nonEmpty) {
          val loopBodySet = mutable.Set[Block](header)
          val worklist = mutable.Queue.empty[Block]
          backPreds.foreach { bp =>
            if (loopBodySet.add(bp)) worklist.enqueue(bp)
          }
          var valid = true
          while (worklist.nonEmpty && valid) {
            val cur = worklist.dequeue()
            if (loopBodySet.size > MaxLoopBlocks ||
                claimedBlocks.contains(cur.id) ||
                labelPos.getOrElse(cur.id, -1) < hPos) {
              valid = false
            } else {
              cur.inEdges.foreach { pe =>
                if (pe.next.isInstanceOf[nir.Next.Unwind]) {
                  valid = false
                } else if (!loopBodySet.contains(pe.from)) {
                  if (pe.from.isEntry ||
                      labelPos.getOrElse(pe.from.id, -1) < hPos) {
                    valid = false
                  } else if (loopBodySet.add(pe.from)) {
                    worklist.enqueue(pe.from)
                  }
                }
              }
            }
          }

          if (valid && loopBodySet.size <= MaxLoopBlocks) {
            val bodyBlocks = loopBodySet.toIndexedSeq.sortBy(b => labelPos(b.id))
            val bodyIds = bodyBlocks.map(_.id).toSet
            val totalInsts = bodyBlocks.foldLeft(0)(_ + _.insts.size)
            if (totalInsts > MaxLoopInsts || bodyBlocks.head.id != header.id) {
              valid = false
            }

            val externalExitIds = mutable.ArrayBuffer.empty[nir.Local]
            val externalExitSet = mutable.Set.empty[nir.Local]
            var hasLvbLoad = false
            var hasAnyHeapWriteOrCall = false
            var needsMarkingZeroGate = false

            def recordTarget(target: nir.Local, fromPos: Int): Unit = {
              if (bodyIds.contains(target)) {
                if (target != header.id &&
                    labelPos.getOrElse(target, -1) <= fromPos) {
                  valid = false
                }
              } else if (externalExitSet.add(target)) {
                if (externalExitIds.size >= MaxLoopBlocks) {
                  valid = false
                } else {
                  externalExitIds += target
                }
              }
            }

            val boxScanner = new nir.Traverse {
              override def onType(ty: nir.Type): Unit = {
                if (helixLowering.isBoxedPtrType(ty)) valid = false
              }
              override def onVal(v: nir.Val): Unit = {
                if (helixLowering.isBoxedPtrVal(v)) valid = false
                onType(v.ty)
                super.onVal(v)
              }
            }

            val hoistedModNamesOrder = mutable.ArrayBuffer.empty[nir.Global.Top]
            val hoistedModNameSet = mutable.Set.empty[nir.Global.Top]
            locally {
              var prefixOk = true
              val hit = header.insts.iterator
              while (hit.hasNext && prefixOk) {
                hit.next() match {
                  case _: nir.Inst.Label                  => ()
                  case nir.Inst.Let(_, op, nir.Next.None) =>
                    op match {
                      case nir.Op.Module(modName) =>
                        if (!helixLowering.isConstantModule(modName) &&
                            hoistedModNameSet.add(modName)) {
                          hoistedModNamesOrder += modName
                        }
                      case _: nir.Op.Copy | _: nir.Op.Comp | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf =>
                        ()
                      case binOp: nir.Op.Bin if binOp.isPure =>
                        ()
                      case nir.Op.Conv(conv, toty, v)
                          if conv != nir.Conv.Ptrtoint &&
                            !((conv == nir.Conv.Bitcast || conv == nir.Conv.Inttoptr) &&
                              HelixBarriers.isHelixReferenceType(toty) &&
                              !HelixBarriers.isHelixReferenceType(v.ty)) =>
                        ()
                      case _ =>
                        prefixOk = false
                    }
                  case _ =>
                    prefixOk = false
                }
              }
            }

            val bIt = bodyBlocks.iterator
            while (bIt.hasNext && valid) {
              val blk = bIt.next()
              val bPos = labelPos(blk.id)
              blk.params.foreach(p => boxScanner.onVal(p))
              val iIt = blk.insts.iterator
              while (iIt.hasNext && valid) {
                iIt.next() match {
                  case _: nir.Inst.Label            => ()
                  case nir.Inst.Let(id, op, unwind) =>
                    if (unwind != nir.Next.None) {
                      valid = false
                    } else {
                      boxScanner.onType(op.resty)
                      boxScanner.onOp(op)
                      if (!isAllowedLoopOp(op, helixLowering, hoistedModNameSet)) {
                        valid = false
                      } else {
                        op match {
                          case nir.Op.Arrayload(ty, _, _) =>
                            if (helixLowering.wouldEmitLvbForLoopLoad(ty) &&
                                !origNullOnly.contains(id)) {
                              hasLvbLoad = true
                            }
                          case nir.Op.Fieldload(ty, _, _) =>
                            if (helixLowering.wouldEmitLvbForLoopLoad(ty) &&
                                !origNullOnly.contains(id)) {
                              hasLvbLoad = true
                            }
                          case nir.Op.Arraystore(ty, _, _, _) =>
                            hasAnyHeapWriteOrCall = true
                            if (helixLowering.wouldRequireMarkingZeroForLoopStore(ty)) {
                              needsMarkingZeroGate = true
                            }
                          case nir.Op.Fieldstore(ty, _, _, _) =>
                            hasAnyHeapWriteOrCall = true
                            if (helixLowering.wouldRequireMarkingZeroForLoopStore(ty)) {
                              needsMarkingZeroGate = true
                            }
                          case _: nir.Op.Call =>
                            hasAnyHeapWriteOrCall = true
                          case _ => ()
                        }
                      }
                    }
                  case nir.Inst.Jump(nir.Next.Label(target, args)) =>
                    args.foreach(boxScanner.onVal)
                    recordTarget(target, bPos)
                  case nir.Inst.If(
                        cond,
                        nir.Next.Label(tTarget, tArgs),
                        nir.Next.Label(eTarget, eArgs)
                      ) =>
                    boxScanner.onVal(cond)
                    tArgs.foreach(boxScanner.onVal)
                    eArgs.foreach(boxScanner.onVal)
                    recordTarget(tTarget, bPos)
                    recordTarget(eTarget, bPos)
                  case _ =>
                    valid = false
                }
              }
            }

            if (valid && externalExitIds.nonEmpty) {
              val exitIds = externalExitIds.toIndexedSeq
              val exitBlks = exitIds.flatMap(cfg.blockOption)
              if (exitBlks.size != exitIds.size ||
                  exitIds.exists(eid => claimedBlocks.contains(eid) || labelPos.getOrElse(eid, -1) <= hPos)) {
                valid = false
              } else {
                val exitIdSet = exitIds.toSet
                val usedOutside = mutable.Set.empty[nir.Local]
                cfg.all.foreach { ob =>
                  if (!bodyIds.contains(ob.id)) {
                    usedOutside ++= blockUsedLocals.getOrElse(ob.id, Set.empty)
                  }
                }
                val liveOutBuf = mutable.ArrayBuffer.empty[nir.Val.Local]
                val seenDef = mutable.Set.empty[nir.Local]
                bodyBlocks.foreach { bb =>
                  allDefinedInBlock
                    .getOrElse(bb.id, IndexedSeq.empty)
                    .foreach { lv =>
                      if (usedOutside.contains(lv.id) && seenDef.add(lv.id)) {
                        liveOutBuf += lv
                      }
                    }
                }
                val hParamIdSet = header.params.map(_.id).toSet
                var liveOutExitBlks: IndexedSeq[Block] = IndexedSeq.empty
                if (liveOutBuf.nonEmpty) {
                  val liveOutIdSetForReach = liveOutBuf.map(_.id).toSet
                  val canReachLiveOutUse = mutable.HashSet.empty[Block]
                  val revTodo = mutable.ArrayBuffer.empty[Block]
                  cfg.all.foreach { ob =>
                    if (!bodyIds.contains(ob.id) &&
                        blockUsedLocals.getOrElse(ob.id, Set.empty).exists(liveOutIdSetForReach.contains)) {
                      if (canReachLiveOutUse.add(ob)) revTodo += ob
                    }
                  }
                  var ri = 0
                  while (ri < revTodo.length) {
                    val cur = revTodo(ri)
                    ri += 1
                    cur.inEdges.foreach { e =>
                      val pred = e.from
                      if (!bodyIds.contains(pred.id) && canReachLiveOutUse.add(pred)) {
                        revTodo += pred
                      }
                    }
                  }
                  liveOutExitBlks = exitBlks.filter(canReachLiveOutUse.contains)
                  val allExitPredsInLoop = liveOutExitBlks.nonEmpty &&
                    !canReachLiveOutUse.contains(cfg.entry) &&
                    liveOutExitBlks.forall { eb =>
                      eb.inEdges.forall { e =>
                        !e.next.isInstanceOf[nir.Next.Unwind] &&
                        bodyIds.contains(e.from.id)
                      }
                    }
                  val exitParamsCompatible =
                    liveOutExitBlks.size == 1 || liveOutExitBlks.forall(_.params.isEmpty)
                  val liveOutsDominanceRoutable = liveOutBuf.forall { v =>
                    hParamIdSet.contains(v.id) ||
                    defOrigBlock.get(v.id).exists(_ != header.id)
                  }
                  if (!allExitPredsInLoop ||
                      !exitParamsCompatible ||
                      !liveOutsDominanceRoutable) {
                    valid = false
                  }
                }

                if (valid) {
                  val (hoistedFields, hoistedByLoadId) =
                    collectHoistableFieldLoads(
                      bodyBlocks,
                      origNullOnly,
                      fresh,
                      helixLowering
                    )
                  val liveOutIdSet = liveOutBuf.map(_.id).toSet
                  val countedOpt = detectCountedIntPlusOne(
                    header,
                    bodyBlocks,
                    bodyIds,
                    backPreds.toSet,
                    exitIdSet,
                    liveOutIdSet,
                    hoistedByLoadId
                  )
                  // Note on mutating uncounted loops: uncounted loops have no pre-strip RCE
                  // fallback (`slowHeader` is only entered from `preheaderL` / `outerHeaderL`
                  // BEFORE a strip begins), so both counted and uncounted mutating loops
                  // satisfy the non-duplication invariant (`Inv5_WriteNonDuplicationExactness`).
                  val _ = hasAnyHeapWriteOrCall
                  val shouldRewrite =
                    if (hasLvbLoad || needsMarkingZeroGate || hoistedFields.nonEmpty || hoistedModNamesOrder.nonEmpty) true
                    else
                      countedOpt.exists(spec => hasYieldPoints || spec.rceArrays.nonEmpty)

                  if (shouldRewrite) {
                    val hoistedModules: Seq[(nir.Global.Top, nir.Val.Local)] =
                      hoistedModNamesOrder.toSeq.map { modName =>
                        modName -> nir.Val.Local(
                          fresh(),
                          nir.Type.Ref(modName, exact = true, nullable = false)
                        )
                      }
                    val hoistedModuleByName: Map[nir.Global.Top, nir.Val.Local] =
                      hoistedModules.toMap
                    val liveOutExitIds = liveOutExitBlks.map(_.id)
                    claimedBlocks ++= bodyIds
                    if (liveOutBuf.nonEmpty) claimedBlocks ++= liveOutExitIds
                    plans += LoopPlan(
                      header = header,
                      bodyBlocks = bodyBlocks,
                      bodyIds = bodyIds,
                      forwardPreds = forwardPreds.map(_.id).toSet,
                      backPreds = backPreds.map(_.id).toSet,
                      exitIds = exitIds,
                      exitIdSet = exitIdSet,
                      liveOutExitIds = liveOutExitIds,
                      liveOutExitIdSet = liveOutExitIds.toSet,
                      singleExitParams =
                        if (liveOutExitBlks.size == 1) liveOutExitBlks.head.params
                        else Nil,
                      liveOutVars = liveOutBuf.toIndexedSeq,
                      hasLvbLoad = hasLvbLoad,
                      needsMarkingZeroGate = needsMarkingZeroGate,
                      hoistedFields = hoistedFields,
                      hoistedByLoadId = hoistedByLoadId,
                      hoistedModules = hoistedModules,
                      hoistedModuleByName = hoistedModuleByName,
                      countedOpt = countedOpt
                    )
                  }
                }
              }
            }
          }
        }
      }
    }

    if (plans.isEmpty) return Result.unchanged(origInsts)

    val nonHeaderLoopBlocks =
      plans.flatMap(p => p.bodyBlocks.tail.map(_.id)).toSet
    val forwardRedirect = mutable.Map.empty[(nir.Local, nir.Local), nir.Local]

    val evacGateBlocks = mutable.Set.empty[nir.Local]
    val evacAndMarkingGateBlocks = mutable.Set.empty[nir.Local]
    val mustNotEvacFastBlocks = mutable.Set.empty[nir.Local]
    val mustNotMarkingFastBlocks = mutable.Set.empty[nir.Local]
    val suppressYieldBackedges = mutable.Set.empty[(nir.Local, nir.Local)]
    val fastClusters = mutable.ArrayBuffer.empty[FastClusterRecord]
    val clusterByHeader = mutable.Map.empty[nir.Local, Seq[nir.Inst]]

    plans.foreach { plan =>
      implicit val pos: nir.SourcePosition = plan.header.pos
      implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel
      implicit val freshImpl: nir.Fresh = fresh

      val hParams = plan.header.params
      val hasExitMerge = plan.liveOutVars.nonEmpty
      val isMultiExitMerge = hasExitMerge && plan.liveOutExitIds.size > 1
      val exitMergeLOpt = if (hasExitMerge) Some(fresh()) else None
      val exitTagParamOpt =
        if (isMultiExitMerge) Some(nir.Val.Local(fresh(), nir.Type.Int))
        else None
      val exitIndexById =
        if (isMultiExitMerge) plan.liveOutExitIds.zipWithIndex.toMap
        else Map.empty[nir.Local, Int]
      val mergeFreshExitParams =
        if (hasExitMerge && !isMultiExitMerge)
          plan.singleExitParams.map(p => nir.Val.Local(fresh(), p.ty))
        else Nil

      val markEvac = plan.needsAnyBarrierGate
      val markMarking = plan.needsMarkingZeroGate

      def markFastBlock(blkId: nir.Local): Unit = {
        if (markEvac) mustNotEvacFastBlocks += blkId
        if (markMarking) mustNotMarkingFastBlocks += blkId
      }

      def defaultDeadLiveOutVal(ty: nir.Type): nir.Val = ty match {
        case nir.Type.Unit                                      => nir.Val.Unit
        case _: nir.Type.RefKind | nir.Type.Ptr | nir.Type.Null => nir.Val.Null
        case nir.Type.Bool                                      => nir.Val.False
        case nir.Type.Char                                      => nir.Val.Char(0)
        case nir.Type.Byte                                      => nir.Val.Byte(0)
        case nir.Type.Short                                     => nir.Val.Short(0)
        case nir.Type.Int                                       => nir.Val.Int(0)
        case nir.Type.Long                                      => nir.Val.Long(0L)
        case nir.Type.Float                                     => nir.Val.Float(0.0f)
        case nir.Type.Double                                    => nir.Val.Double(0.0)
        case nir.Type.Size                                      => nir.Val.Size(0L)
        case other                                              => nir.Val.Zero(other)
      }

      def routeToExitFrom(
          origFromBlkId: nir.Local,
          targetExitId: nir.Local,
          origExitArgs: Seq[nir.Val],
          paramLookup: nir.Local => nir.Val
      ): nir.Next.Label =
        if (!plan.liveOutExitIdSet.contains(targetExitId)) {
          nir.Next.Label(targetExitId, origExitArgs)
        } else {
          exitMergeLOpt match {
            case None =>
              nir.Next.Label(targetExitId, origExitArgs)
            case Some(mergeL) =>
              val domSet = origDom.getOrElse(origFromBlkId, Set(origFromBlkId))
              val liveArgs = plan.liveOutVars.map { lv =>
                if (defOrigBlock.get(lv.id).exists(domSet.contains)) paramLookup(lv.id)
                else defaultDeadLiveOutVal(lv.ty)
              }
              if (!isMultiExitMerge) {
                nir.Next.Label(mergeL, origExitArgs ++ liveArgs)
              } else {
                val tagVal = nir.Val.Int(exitIndexById(targetExitId))
                nir.Next.Label(mergeL, tagVal +: liveArgs)
              }
          }
        }

      def emitExitMergeBlock(buf: nir.InstructionBuilder): Unit =
        exitMergeLOpt.foreach { mergeL =>
          if (!isMultiExitMerge) {
            buf.label(mergeL, mergeFreshExitParams ++ plan.liveOutVars)
            buf.jump(nir.Next.Label(plan.liveOutExitIds.head, mergeFreshExitParams))
          } else {
            val tagP = exitTagParamOpt.get
            buf.label(mergeL, (tagP +: plan.liveOutVars).toSeq)
            var k = 0
            while (k < plan.liveOutExitIds.size - 1) {
              val isK = buf.comp(
                nir.Comp.Ieq,
                nir.Type.Int,
                tagP,
                nir.Val.Int(k),
                nir.Next.None
              )
              val hasNextDispatch = k + 1 < plan.liveOutExitIds.size - 1
              val elseTarget =
                if (hasNextDispatch) fresh() else plan.liveOutExitIds.last
              buf.branch(
                isK,
                nir.Next.Label(plan.liveOutExitIds(k), Nil),
                nir.Next.Label(elseTarget, Nil)
              )
              if (hasNextDispatch) {
                buf.label(elseTarget, Nil)
              }
              k += 1
            }
          }
        }

      def emitClonedLoopBlocks(
          blockIdMap: Map[nir.Local, nir.Local],
          localMap: Map[nir.Local, nir.Val.Local],
          onExitEdge: (nir.Local, nir.Local, Seq[nir.Val], nir.Local => nir.Val) => nir.Next.Label,
          onBackedgeToHeader: Seq[nir.Val] => nir.Next.Label,
          overrideHeaderBody: Option[
            (nir.Transform, nir.Local => nir.Val, nir.Val => nir.Val) => Seq[nir.Inst]
          ] = None,
          hoistedReplacements: Map[nir.Local, nir.Val.Local] = Map.empty,
          hoistedModuleByName: Map[nir.Global.Top, nir.Val.Local] = plan.hoistedModuleByName
      ): Seq[nir.Inst] = {
        var curOrigBlkId: nir.Local = plan.header.id
        def mapVal(v: nir.Val): nir.Val = v match {
          case nir.Val.Local(id, _) => localMap.getOrElse(id, v)
          case other                => other
        }
        def mapNext(n: nir.Next): nir.Next = n match {
          case nir.Next.Label(target, args) =>
            val mappedArgs = args.map(mapVal)
            if (target == plan.header.id) {
              onBackedgeToHeader(mappedArgs)
            } else if (plan.exitIdSet.contains(target)) {
              onExitEdge(
                curOrigBlkId,
                target,
                mappedArgs,
                id => localMap.getOrElse(id, nir.Val.Local(id, nir.Type.Nothing))
              )
            } else {
              nir.Next.Label(blockIdMap.getOrElse(target, target), mappedArgs)
            }
          case other => other
        }
        val xform = new nir.Transform {
          override def onVal(v: nir.Val): nir.Val = mapVal(v)
          override def onNext(n: nir.Next): nir.Next = mapNext(n)
        }
        val out = mutable.ArrayBuffer.empty[nir.Inst]
        plan.bodyBlocks.foreach { blk =>
          curOrigBlkId = blk.id
          val newBlkId = blockIdMap(blk.id)
          val newParams = blk.params.map(p => localMap(p.id))
          out += nir.Inst.Label(newBlkId, newParams)(blk.pos)
          if (blk.id == plan.header.id && overrideHeaderBody.isDefined) {
            out ++= overrideHeaderBody.get(xform, id => localMap(id), mapVal)
          } else {
            rawBlockInsts(blk.id).tail.foreach {
              case letInst @ nir.Inst.Let(id, op, unw) =>
                val newId = localMap.get(id).map(_.id).getOrElse(id)
                val replacementOpt = hoistedReplacements.get(id).orElse {
                  op match {
                    case nir.Op.Module(modName) => hoistedModuleByName.get(modName)
                    case _                      => None
                  }
                }
                replacementOpt match {
                  case Some(hoistedLocal) =>
                    out += nir.Inst.Let(newId, nir.Op.Copy(hoistedLocal), nir.Next.None)(
                      letInst.pos,
                      letInst.scopeId
                    )
                  case None =>
                    out += nir.Inst.Let(newId, xform.onOp(op), xform.onNext(unw))(
                      letInst.pos,
                      letInst.scopeId
                    )
                }
              case cf =>
                out += xform.onInst(cf)
            }
          }
        }
        out.toSeq
      }

      def freshSubstForLoop(
          keepOrigBlockIds: Boolean,
          keepNonLiveOutLets: Boolean
      ): (Map[nir.Local, nir.Local], Map[nir.Local, nir.Val.Local]) = {
        val liveOutIds = plan.liveOutVars.map(_.id).toSet
        val bMap = plan.bodyBlocks.map { b =>
          b.id -> (if (keepOrigBlockIds) b.id else fresh())
        }.toMap
        val lMap = mutable.Map.empty[nir.Local, nir.Val.Local]
        plan.bodyBlocks.foreach { b =>
          b.params.foreach { p =>
            val needFresh = !keepNonLiveOutLets || liveOutIds.contains(p.id)
            lMap(p.id) = if (needFresh) nir.Val.Local(fresh(), p.ty) else p
          }
          b.insts.foreach {
            case nir.Inst.Let(id, op, _) =>
              val needFresh = !keepNonLiveOutLets || liveOutIds.contains(id)
              lMap(id) =
                if (needFresh) nir.Val.Local(fresh(), op.resty)
                else nir.Val.Local(id, op.resty)
            case _ => ()
          }
        }
        (bMap, lMap.toMap)
      }

      def emitEffectiveExclusiveBound(
          buf: nir.InstructionBuilder,
          spec: CountedLoopSpec
      ): nir.Val =
        if (!spec.isInclusive) spec.boundVal
        else if (spec.step > 0)
          buf.bin(nir.Bin.Iadd, nir.Type.Int, spec.boundVal, nir.Val.Int(1), nir.Next.None)
        else
          buf.bin(nir.Bin.Isub, nir.Type.Int, spec.boundVal, nir.Val.Int(1), nir.Next.None)

      def emitStripBoundLongSafe(
          buf: nir.InstructionBuilder,
          curIdx: nir.Val,
          effExclBound: nir.Val,
          step: Int
      ): nir.Val = {
        val idx64 = buf.conv(nir.Conv.Sext, nir.Type.Long, curIdx, nir.Next.None)
        val bound64 =
          buf.conv(nir.Conv.Sext, nir.Type.Long, effExclBound, nir.Next.None)
        if (step > 0) {
          val spanCap = CountedStripElements * step.toLong
          val diff64 =
            buf.bin(nir.Bin.Isub, nir.Type.Long, bound64, idx64, nir.Next.None)
          val gtCap = buf.comp(
            nir.Comp.Sgt,
            nir.Type.Long,
            diff64,
            nir.Val.Long(spanCap),
            nir.Next.None
          )
          val mask = buf.conv(nir.Conv.Sext, nir.Type.Long, gtCap, nir.Next.None)
          val xorDiff = buf.bin(
            nir.Bin.Xor,
            nir.Type.Long,
            diff64,
            nir.Val.Long(spanCap),
            nir.Next.None
          )
          val masked =
            buf.bin(nir.Bin.And, nir.Type.Long, xorDiff, mask, nir.Next.None)
          val clamped =
            buf.bin(nir.Bin.Xor, nir.Type.Long, diff64, masked, nir.Next.None)
          val end64 =
            buf.bin(nir.Bin.Iadd, nir.Type.Long, idx64, clamped, nir.Next.None)
          buf.conv(nir.Conv.Trunc, nir.Type.Int, end64, nir.Next.None)
        } else {
          val diff64 =
            buf.bin(nir.Bin.Isub, nir.Type.Long, idx64, bound64, nir.Next.None)
          val gtCap = buf.comp(
            nir.Comp.Sgt,
            nir.Type.Long,
            diff64,
            nir.Val.Long(CountedStripElements),
            nir.Next.None
          )
          val mask = buf.conv(nir.Conv.Sext, nir.Type.Long, gtCap, nir.Next.None)
          val xorDiff = buf.bin(
            nir.Bin.Xor,
            nir.Type.Long,
            diff64,
            nir.Val.Long(CountedStripElements),
            nir.Next.None
          )
          val masked =
            buf.bin(nir.Bin.And, nir.Type.Long, xorDiff, mask, nir.Next.None)
          val clamped =
            buf.bin(nir.Bin.Xor, nir.Type.Long, diff64, masked, nir.Next.None)
          val floor64 =
            buf.bin(nir.Bin.Isub, nir.Type.Long, idx64, clamped, nir.Next.None)
          buf.conv(nir.Conv.Trunc, nir.Type.Int, floor64, nir.Next.None)
        }
      }

      def emitBarrierGateBranch(
          buf: nir.InstructionBuilder,
          blockId: nir.Local,
          slowNext: nir.Next.Label,
          fastNext: nir.Next.Label
      ): Unit = {
        if (plan.needsMarkingZeroGate) {
          evacAndMarkingGateBlocks += blockId
        } else {
          evacGateBlocks += blockId
        }
        buf.branch(nir.Val.True, slowNext, fastNext)
      }

      // Emits non-throwing loop-invariant field loads (`if obj == null goto slowFallbackNext`
      // followed by `Fieldload(ty, obj, fieldName)`) strictly inside the `evacActive == 0`
      // strip preheader, returning the final block ID so pre-encodes/RCE guards chain after it.
      def emitHoistedFieldLoads(
          buf: nir.InstructionBuilder,
          startBlockId: nir.Local,
          slowFallbackNext: nir.Next.Label
      ): nir.Local = {
        var curBlk = startBlockId
        val checkedObjs = mutable.Set.empty[nir.Local]
        plan.hoistedFields.foreach { hf =>
          if (checkedObjs.add(hf.objLocal.id)) {
            val nonNull = buf.comp(
              nir.Comp.Ine,
              hf.objLocal.ty,
              hf.objLocal,
              nir.Val.Null,
              nir.Next.None
            )
            val loadBlk = fresh()
            markFastBlock(loadBlk)
            buf.branch(nonNull, nir.Next.Label(loadBlk, Nil), slowFallbackNext)
            buf.label(loadBlk, Nil)
            curBlk = loadBlk
          }
          buf.let(
            hf.hoistedLocal.id,
            nir.Op.Fieldload(hf.hoistedLocal.ty, hf.objLocal, hf.fieldName),
            nir.Next.None
          )
        }
        curBlk
      }

      // Emits non-throwing 64-bit widened interval RCE guards strictly BEFORE entering
      // `fastHeaderId`, branching to `slowFallbackNext` if any guard fails (zero duplicate writes;
      // 1:1 with Lean 4 `universal_interval_signed_affine_rce_bitvec_sound` and
      // `counted_descending_step_minus_one_bitvec_sound`):
      //   - Ascending (`step > 0`): active `i in [curIdx, exclBound - 1]`
      //   - Descending (`step == -1`): active `i in [exclBound + 1, curIdx]`
      def emitRceGuardsAndLaunch(
          buf: nir.InstructionBuilder,
          rceArrays: Seq[AffineRceArraySpec],
          curIdx: nir.Val,
          exclBound: nir.Val,
          step: Int,
          slowFallbackNext: nir.Next.Label,
          fastEntryNext: nir.Next.Label
      ): nir.Local = {
        val fastLaunchL = fresh()
        markFastBlock(fastLaunchL)

        if (rceArrays.nonEmpty) {
          val okNonEmpty =
            if (step > 0)
              buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, exclBound, nir.Next.None)
            else
              buf.comp(nir.Comp.Sgt, nir.Type.Int, curIdx, exclBound, nir.Next.None)
          val firstArrL = fresh()
          markFastBlock(firstArrL)
          buf.branch(okNonEmpty, nir.Next.Label(firstArrL, Nil), slowFallbackNext)
          buf.label(firstArrL, Nil)

          val minIdx64 =
            if (step > 0) {
              buf.conv(nir.Conv.Sext, nir.Type.Long, curIdx, nir.Next.None)
            } else {
              val floor64 =
                buf.conv(nir.Conv.Sext, nir.Type.Long, exclBound, nir.Next.None)
              buf.bin(nir.Bin.Iadd, nir.Type.Long, floor64, nir.Val.Long(1L), nir.Next.None)
            }

          val arrLenCache = mutable.Map.empty[nir.Local, nir.Val]
          val arrLen64Cache = mutable.Map.empty[nir.Local, nir.Val]
          val base64Cache = mutable.Map.empty[nir.Local, nir.Val]
          var exclBound64Opt: Option[nir.Val] = None
          var curIdx64Opt: Option[nir.Val] = None

          def getExclBound64(): nir.Val =
            exclBound64Opt.getOrElse {
              val v = buf.conv(nir.Conv.Sext, nir.Type.Long, exclBound, nir.Next.None)
              exclBound64Opt = Some(v)
              v
            }

          def getCurIdx64(): nir.Val =
            curIdx64Opt.getOrElse {
              val v = buf.conv(nir.Conv.Sext, nir.Type.Long, curIdx, nir.Next.None)
              curIdx64Opt = Some(v)
              v
            }

          var aIdx = 0
          while (aIdx < rceArrays.size) {
            val rceSpec = rceArrays(aIdx)
            val arrLocal = rceSpec.arr
            val passNextL =
              if (aIdx + 1 < rceArrays.size) fresh() else fastLaunchL
            markFastBlock(passNextL)

            val arrLen: nir.Val = arrLenCache.get(arrLocal.id) match {
              case Some(existingLen) =>
                existingLen
              case None =>
                val lenCheckL = fresh()
                markFastBlock(lenCheckL)
                val nonNull = buf.comp(
                  nir.Comp.Ine,
                  arrLocal.ty,
                  arrLocal,
                  nir.Val.Null,
                  nir.Next.None
                )
                buf.branch(nonNull, nir.Next.Label(lenCheckL, Nil), slowFallbackNext)
                buf.label(lenCheckL, Nil)
                val loadedLen = buf.let(nir.Op.Arraylength(arrLocal), nir.Next.None)
                arrLenCache(arrLocal.id) = loadedLen
                loadedLen
            }

            def getArrLen64(): nir.Val =
              arrLen64Cache.getOrElseUpdate(
                arrLocal.id,
                buf.conv(nir.Conv.Sext, nir.Type.Long, arrLen, nir.Next.None)
              )

            val (okLo, okHi) = rceSpec.invBaseOpt match {
              case None =>
                val lo =
                  if (step > 0 && rceSpec.minOffset == 0) {
                    buf.comp(nir.Comp.Sge, nir.Type.Int, curIdx, nir.Val.Int(0), nir.Next.None)
                  } else {
                    val reqLo64 =
                      if (rceSpec.minOffset == 0) minIdx64
                      else
                        buf.bin(
                          nir.Bin.Iadd,
                          nir.Type.Long,
                          minIdx64,
                          nir.Val.Long(rceSpec.minOffset.toLong),
                          nir.Next.None
                        )
                    buf.comp(nir.Comp.Sge, nir.Type.Long, reqLo64, nir.Val.Long(0L), nir.Next.None)
                  }
                val hi =
                  if (step > 0) {
                    if (rceSpec.maxOffset == 0) {
                      buf.comp(nir.Comp.Sle, nir.Type.Int, exclBound, arrLen, nir.Next.None)
                    } else {
                      val reqEnd64 = buf.bin(
                        nir.Bin.Iadd,
                        nir.Type.Long,
                        getExclBound64(),
                        nir.Val.Long(rceSpec.maxOffset.toLong),
                        nir.Next.None
                      )
                      buf.comp(nir.Comp.Sle, nir.Type.Long, reqEnd64, getArrLen64(), nir.Next.None)
                    }
                  } else {
                    if (rceSpec.maxOffset == 0) {
                      buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, arrLen, nir.Next.None)
                    } else {
                      val reqMax64 = buf.bin(
                        nir.Bin.Iadd,
                        nir.Type.Long,
                        getCurIdx64(),
                        nir.Val.Long(rceSpec.maxOffset.toLong),
                        nir.Next.None
                      )
                      buf.comp(nir.Comp.Slt, nir.Type.Long, reqMax64, getArrLen64(), nir.Next.None)
                    }
                  }
                (lo, hi)

              case Some(baseLocal) =>
                // 64-bit widened interval guard (`universal_interval_invbase_affine_rce_bitvec_sound`):
                // `sext(invBase) + sext(idx) + constOff` lies within `[-4.3e9, +4.3e9]`,
                // so zero 64-bit overflow is possible and `[0, arrLen)` precludes 32-bit
                // wraparound even when intermediate `Int32` additions wrap.
                val base64 = base64Cache.getOrElseUpdate(
                  baseLocal.id,
                  buf.conv(nir.Conv.Sext, nir.Type.Long, baseLocal, nir.Next.None)
                )
                val loBase64 =
                  buf.bin(nir.Bin.Iadd, nir.Type.Long, minIdx64, base64, nir.Next.None)
                val reqLo64 =
                  if (rceSpec.minOffset == 0) loBase64
                  else
                    buf.bin(
                      nir.Bin.Iadd,
                      nir.Type.Long,
                      loBase64,
                      nir.Val.Long(rceSpec.minOffset.toLong),
                      nir.Next.None
                    )
                val lo =
                  buf.comp(nir.Comp.Sge, nir.Type.Long, reqLo64, nir.Val.Long(0L), nir.Next.None)
                val hi =
                  if (step > 0) {
                    val hiBase64 =
                      buf.bin(nir.Bin.Iadd, nir.Type.Long, getExclBound64(), base64, nir.Next.None)
                    val reqEnd64 =
                      if (rceSpec.maxOffset == 0) hiBase64
                      else
                        buf.bin(
                          nir.Bin.Iadd,
                          nir.Type.Long,
                          hiBase64,
                          nir.Val.Long(rceSpec.maxOffset.toLong),
                          nir.Next.None
                        )
                    buf.comp(nir.Comp.Sle, nir.Type.Long, reqEnd64, getArrLen64(), nir.Next.None)
                  } else {
                    val hiBase64 =
                      buf.bin(nir.Bin.Iadd, nir.Type.Long, getCurIdx64(), base64, nir.Next.None)
                    val reqMax64 =
                      if (rceSpec.maxOffset == 0) hiBase64
                      else
                        buf.bin(
                          nir.Bin.Iadd,
                          nir.Type.Long,
                          hiBase64,
                          nir.Val.Long(rceSpec.maxOffset.toLong),
                          nir.Next.None
                        )
                    buf.comp(nir.Comp.Slt, nir.Type.Long, reqMax64, getArrLen64(), nir.Next.None)
                  }
                (lo, hi)
            }

            val okBoth =
              buf.bin(nir.Bin.And, nir.Type.Bool, okLo, okHi, nir.Next.None)
            buf.branch(okBoth, nir.Next.Label(passNextL, Nil), slowFallbackNext)
            if (passNextL != fastLaunchL) {
              buf.label(passNextL, Nil)
            }
            aIdx += 1
          }
          buf.label(fastLaunchL, Nil)
        } else {
          buf.jump(nir.Next.Label(fastLaunchL, Nil))
          buf.label(fastLaunchL, Nil)
        }
        buf.jump(fastEntryNext)
        fastLaunchL
      }

      // Emits outer/preheader index & `Int32` overflow/underflow entry checks (1:1 with Lean 4
      // `counted_inclusive_and_strided_ascending_bitvec_sound`,
      // `counted_descending_step_minus_one_bitvec_sound`, and Counterexamples 10a/10b).
      def emitCountedEntryCheck(
          buf: nir.InstructionBuilder,
          spec: CountedLoopSpec,
          curIdx: nir.Val,
          gateNext: nir.Next.Label,
          exitNext: nir.Next.Label,
          slowFallbackNext: nir.Next.Label
      ): Unit = {
        if (spec.step > 0) {
          val k = spec.step
          if (spec.isIneExit) {
            val dirCheckL = fresh()
            val isAtBound =
              buf.comp(nir.Comp.Ieq, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(isAtBound, exitNext, nir.Next.Label(dirCheckL, Nil))
            buf.label(dirCheckL, Nil)
            val canAscend =
              buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(canAscend, gateNext, slowFallbackNext)
          } else if (spec.isInclusive) {
            val ovCheckL = fresh()
            val hasMore =
              buf.comp(nir.Comp.Sle, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(hasMore, nir.Next.Label(ovCheckL, Nil), exitNext)
            buf.label(ovCheckL, Nil)
            val noOv = buf.comp(
              nir.Comp.Sle,
              nir.Type.Int,
              spec.boundVal,
              nir.Val.Int(Int.MaxValue - k),
              nir.Next.None
            )
            buf.branch(noOv, gateNext, slowFallbackNext)
          } else if (k == 1) {
            val hasMore =
              buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(hasMore, gateNext, exitNext)
          } else {
            val ovCheckL = fresh()
            val hasMore =
              buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(hasMore, nir.Next.Label(ovCheckL, Nil), exitNext)
            buf.label(ovCheckL, Nil)
            val noOv = buf.comp(
              nir.Comp.Sle,
              nir.Type.Int,
              spec.boundVal,
              nir.Val.Int(Int.MaxValue - (k - 1)),
              nir.Next.None
            )
            buf.branch(noOv, gateNext, slowFallbackNext)
          }
        } else {
          if (spec.isIneExit) {
            val dirCheckL = fresh()
            val isAtBound =
              buf.comp(nir.Comp.Ieq, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(isAtBound, exitNext, nir.Next.Label(dirCheckL, Nil))
            buf.label(dirCheckL, Nil)
            val canDescend =
              buf.comp(nir.Comp.Sgt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(canDescend, gateNext, slowFallbackNext)
          } else if (spec.isInclusive) {
            val ufCheckL = fresh()
            val hasMore =
              buf.comp(nir.Comp.Sge, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(hasMore, nir.Next.Label(ufCheckL, Nil), exitNext)
            buf.label(ufCheckL, Nil)
            val noUf = buf.comp(
              nir.Comp.Ine,
              nir.Type.Int,
              spec.boundVal,
              nir.Val.Int(Int.MinValue),
              nir.Next.None
            )
            buf.branch(noUf, gateNext, slowFallbackNext)
          } else {
            val hasMore =
              buf.comp(nir.Comp.Sgt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
            buf.branch(hasMore, gateNext, exitNext)
          }
        }
      }

      def emitHeaderPrefixCopies(
          sub: nir.InstructionBuilder,
          spec: CountedLoopSpec,
          xform: nir.Transform,
          localMap: Map[nir.Local, nir.Val.Local]
      ): Unit = {
        spec.headerCopyPrefix.foreach { letInst =>
          val newId = localMap.get(letInst.id).map(_.id).getOrElse(letInst.id)
          sub += nir.Inst.Let(
            newId,
            xform.onOp(letInst.op),
            xform.onNext(letInst.unwind)
          )(letInst.pos, letInst.scopeId)
        }
      }

      val buf = new nir.InstructionBuilder()

      def emitEntryRedirect(entryTargetL: nir.Local): Unit =
        if (plan.hoistedModules.isEmpty) {
          plan.forwardPreds.foreach { fp =>
            forwardRedirect((fp, plan.header.id)) = entryTargetL
          }
        } else {
          val modPreL = fresh()
          val modPreParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
          plan.forwardPreds.foreach { fp =>
            forwardRedirect((fp, plan.header.id)) = modPreL
          }
          buf.label(modPreL, modPreParams)
          plan.hoistedModules.foreach {
            case (modName, modLocal) =>
              buf.let(modLocal.id, nir.Op.Module(modName), nir.Next.None)
          }
          buf.jump(nir.Next.Label(entryTargetL, modPreParams))
        }

      if (plan.countedOpt.isDefined &&
          (hasYieldPoints || plan.needsAnyBarrierGate || plan.countedOpt.get.rceArrays.nonEmpty || plan.hoistedFields.nonEmpty || plan.hoistedModules.nonEmpty)) {
        val spec = plan.countedOpt.get
        val rceOffsetMap =
          spec.rceArrays
            .map(a => (a.arr.id, a.invBaseOpt.map(_.id)) -> ((a.minOffset, a.maxOffset)))
            .toMap
        if (hasYieldPoints) {
          // -------------------------------------------------------------------
          // Modes 1 & 3a: Multithreaded Counted Strip-Mined Loop (1024 iters/strip)
          // With 64-bit Signed Interval Strip RCE + optional `EvacZero` / `EvacAndMarkingZero` gate
          // -------------------------------------------------------------------
          val outerHeaderL = fresh()
          val gateL = fresh()
          val fastCalcL = fresh()
          val stripRefillL = fresh()

          emitEntryRedirect(outerHeaderL)

          val outerParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
          val outerByOrig =
            hParams.zip(outerParams).map { case (origP, outP) => origP.id -> outP }.toMap

          val needSlowClone =
            plan.needsAnyBarrierGate || spec.rceArrays.nonEmpty ||
              spec.isIneExit || spec.isInclusive || spec.step != 1 ||
              plan.hoistedFields.nonEmpty

          if (!needSlowClone) {
            // Pure Mode 1 (`Slt` + `step == 1` only, zero RCE arrays, zero barrier gate): in-place strip-mining
            val (bMap, lMap) = freshSubstForLoop(
              keepOrigBlockIds = true,
              keepNonLiveOutLets = !hasExitMerge
            )
            plan.backPreds.foreach { bp =>
              suppressYieldBackedges += ((bMap(bp), plan.header.id))
            }

            buf.label(outerHeaderL, outerParams)
            val outerIdx = outerParams(spec.idxParamPos)
            val hasMore =
              buf.comp(nir.Comp.Slt, nir.Type.Int, outerIdx, spec.boundVal, nir.Next.None)
            val outerExitArgs = spec.exitNext.args.map {
              case nir.Val.Local(id, _) if outerByOrig.contains(id) => outerByOrig(id)
              case other                                            => other
            }
            buf.branch(
              hasMore,
              nir.Next.Label(fastCalcL, Nil),
              routeToExitFrom(plan.header.id, spec.exitNext.id, outerExitArgs, id => outerByOrig(id))
            )

            buf.label(fastCalcL, Nil)
            val stripEnd = emitStripBoundLongSafe(buf, outerIdx, spec.boundVal, step = 1)
            buf.jump(nir.Next.Label(plan.header.id, outerParams))

            val bodyInsts = emitClonedLoopBlocks(
              blockIdMap = bMap,
              localMap = lMap,
              onExitEdge = routeToExitFrom,
              onBackedgeToHeader = args => nir.Next.Label(plan.header.id, args),
              overrideHeaderBody = Some { (xform, lookupParam, mapVal) =>
                val sub = new nir.InstructionBuilder()
                emitHeaderPrefixCopies(sub, spec, xform, lMap)
                val curIdx = lookupParam(spec.idxParam.id)
                val inStrip =
                  sub.comp(nir.Comp.Slt, nir.Type.Int, curIdx, stripEnd, nir.Next.None)
                val mappedBodyNext = nir.Next.Label(
                  bMap.getOrElse(spec.bodyNext.id, spec.bodyNext.id),
                  spec.bodyNext.args.map(mapVal)
                )
                val curHArgs =
                  hParams.map(p => lookupParam(p.id)).updated(spec.idxParamPos, stripEnd)
                sub.branch(inStrip, mappedBodyNext, nir.Next.Label(stripRefillL, curHArgs))
                sub.toSeq
              }
            )
            bodyInsts.foreach(buf += _)
            fastClusters += FastClusterRecord(
              fastHeaderId = plan.header.id,
              blockIds = plan.bodyIds,
              fastSetupLOpt = None,
              hasMustNotEvac = false,
              hasMustNotMarking = false,
              fastIdxParamOpt = Some(lMap(spec.idxParam.id).id),
              rceArrayOffsetRanges = Map.empty,
              insts = bodyInsts
            )

            val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
            val refillByOrig =
              hParams.zip(refillParams).map { case (origP, refP) => origP.id -> refP }.toMap
            val refillBackedgeL = fresh()
            buf.label(stripRefillL, refillParams)
            val refillIdx = refillParams(spec.idxParamPos)
            val refillHasMore =
              buf.comp(nir.Comp.Slt, nir.Type.Int, refillIdx, spec.boundVal, nir.Next.None)
            val refillExitArgs = spec.exitNext.args.map {
              case nir.Val.Local(id, _) if refillByOrig.contains(id) => refillByOrig(id)
              case other                                             => other
            }
            // Exit directly when the loop finished within this strip (zero GC
            // yieldpoint poll and zero clobber on 1-strip short loops <= 1024
            // iterations); only multi-strip continuations take the backedge.
            buf.branch(
              refillHasMore,
              nir.Next.Label(refillBackedgeL, Nil),
              routeToExitFrom(plan.header.id, spec.exitNext.id, refillExitArgs, id => refillByOrig(id))
            )
            buf.label(refillBackedgeL, Nil)
            buf.jump(nir.Next.Label(outerHeaderL, refillParams))

            emitExitMergeBlock(buf)
          } else {
            // Mode 1+RCE or Mode 3a (Barrier Gate + Generalized Counted RCE): 2-way fast/slow with 1024-iter strips
            val (fastBMap, fastLMap) =
              freshSubstForLoop(keepOrigBlockIds = false, keepNonLiveOutLets = false)
            val (slowBMap, slowLMap) = freshSubstForLoop(
              keepOrigBlockIds = true,
              keepNonLiveOutLets = !hasExitMerge
            )
            val fastHeaderId = fastBMap(plan.header.id)
            markFastBlock(fastCalcL)
            fastBMap.values.foreach(markFastBlock)
            plan.backPreds.foreach { bp =>
              suppressYieldBackedges += ((fastBMap(bp), fastHeaderId))
            }

            buf.label(outerHeaderL, outerParams)
            val outerIdx = outerParams(spec.idxParamPos)
            val outerExitArgs = spec.exitNext.args.map {
              case nir.Val.Local(id, _) if outerByOrig.contains(id) => outerByOrig(id)
              case other                                            => other
            }
            emitCountedEntryCheck(
              buf = buf,
              spec = spec,
              curIdx = outerIdx,
              gateNext = nir.Next.Label(gateL, Nil),
              exitNext = routeToExitFrom(plan.header.id, spec.exitNext.id, outerExitArgs, id => outerByOrig(id)),
              slowFallbackNext = nir.Next.Label(plan.header.id, outerParams)
            )

            buf.label(gateL, Nil)
            if (plan.needsAnyBarrierGate) {
              emitBarrierGateBranch(
                buf,
                gateL,
                nir.Next.Label(plan.header.id, outerParams),
                nir.Next.Label(fastCalcL, Nil)
              )
            } else {
              buf.jump(nir.Next.Label(fastCalcL, Nil))
            }

            buf.label(fastCalcL, Nil)
            val effExclBound = emitEffectiveExclusiveBound(buf, spec)
            val stripBound = emitStripBoundLongSafe(buf, outerIdx, effExclBound, spec.step)
            emitHoistedFieldLoads(
              buf = buf,
              startBlockId = fastCalcL,
              slowFallbackNext = nir.Next.Label(plan.header.id, outerParams)
            )
            val fastLaunchL = emitRceGuardsAndLaunch(
              buf = buf,
              rceArrays = spec.rceArrays,
              curIdx = outerIdx,
              exclBound = stripBound,
              step = spec.step,
              slowFallbackNext = nir.Next.Label(plan.header.id, outerParams),
              fastEntryNext = nir.Next.Label(fastHeaderId, outerParams)
            )

            // PITFALL: Unsigned `Ult` strip compare is ONLY valid when an unbased RCE
            // guard (`invBaseOpt.isEmpty && minOffset <= 0`) proves `curIdx >= 0`.
            // With a positive `invBase`, `curIdx` can be negative while
            // `invBase + curIdx >= 0` (Lean 4 Counterexample 10d).
            val canUseUnsignedAscComp =
              spec.step == 1 &&
                spec.rceArrays.exists(a => a.invBaseOpt.isEmpty && a.minOffset <= 0)

            val fastInsts = emitClonedLoopBlocks(
              blockIdMap = fastBMap,
              localMap = fastLMap,
              onExitEdge = routeToExitFrom,
              onBackedgeToHeader = args => nir.Next.Label(fastHeaderId, args),
              overrideHeaderBody = Some { (xform, lookupParam, mapVal) =>
                val sub = new nir.InstructionBuilder()
                emitHeaderPrefixCopies(sub, spec, xform, fastLMap)
                val curIdx = lookupParam(spec.idxParam.id)
                val stripComp =
                  if (spec.step < 0) nir.Comp.Sgt
                  else if (canUseUnsignedAscComp) nir.Comp.Ult
                  else nir.Comp.Slt
                val inStrip =
                  sub.comp(stripComp, nir.Type.Int, curIdx, stripBound, nir.Next.None)
                val mappedBodyNext = nir.Next.Label(
                  fastBMap.getOrElse(spec.bodyNext.id, spec.bodyNext.id),
                  spec.bodyNext.args.map(mapVal)
                )
                val refillIdxVal =
                  if (spec.step == 1 || spec.step == -1) stripBound else curIdx
                val curFastHArgs =
                  hParams.map(p => lookupParam(p.id)).updated(spec.idxParamPos, refillIdxVal)
                sub.branch(
                  inStrip,
                  mappedBodyNext,
                  nir.Next.Label(stripRefillL, curFastHArgs)
                )
                sub.toSeq
              },
              hoistedReplacements = plan.hoistedByLoadId
            )
            fastInsts.foreach(buf += _)
            fastClusters += FastClusterRecord(
              fastHeaderId = fastHeaderId,
              blockIds = fastBMap.values.toSet,
              fastSetupLOpt = if (plan.needsAnyBarrierGate) Some(fastLaunchL) else None,
              hasMustNotEvac = markEvac,
              hasMustNotMarking = markMarking,
              fastIdxParamOpt = Some(fastLMap(spec.idxParam.id).id),
              rceArrayOffsetRanges = rceOffsetMap,
              insts = fastInsts
            )

            val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
            val refillByOrig =
              hParams.zip(refillParams).map { case (origP, refP) => origP.id -> refP }.toMap
            val refillBackedgeL = fresh()
            buf.label(stripRefillL, refillParams)
            val refillIdx = refillParams(spec.idxParamPos)
            val refillExitArgs = spec.exitNext.args.map {
              case nir.Val.Local(id, _) if refillByOrig.contains(id) => refillByOrig(id)
              case other                                             => other
            }
            // Exit directly when the loop finished within this strip (zero GC
            // yieldpoint poll and zero clobber on 1-strip short loops <= 1024
            // iterations); only multi-strip continuations take the backedge.
            val refillContinueComp =
              if (spec.isIneExit) nir.Comp.Ine
              else if (spec.step > 0) {
                if (spec.isInclusive) nir.Comp.Sle else nir.Comp.Slt
              } else {
                if (spec.isInclusive) nir.Comp.Sge else nir.Comp.Sgt
              }
            val refillHasMore =
              buf.comp(refillContinueComp, nir.Type.Int, refillIdx, spec.boundVal, nir.Next.None)
            buf.branch(
              refillHasMore,
              nir.Next.Label(refillBackedgeL, Nil),
              routeToExitFrom(plan.header.id, spec.exitNext.id, refillExitArgs, id => refillByOrig(id))
            )
            buf.label(refillBackedgeL, Nil)
            buf.jump(nir.Next.Label(outerHeaderL, refillParams))

            val slowInsts = emitClonedLoopBlocks(
              blockIdMap = slowBMap,
              localMap = slowLMap,
              onExitEdge = routeToExitFrom,
              onBackedgeToHeader = args => nir.Next.Label(plan.header.id, args)
            )
            slowInsts.foreach(buf += _)

            emitExitMergeBlock(buf)
          }
        } else {
          // -------------------------------------------------------------------
          // Mode 2 (Counted ST): Single-Threaded 2-Way Barriers-Free + Affine RCE
          // -------------------------------------------------------------------
          val preheaderL = fresh()
          val gateL = fresh()
          emitEntryRedirect(preheaderL)

          val entryParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
          val entryByOrig =
            hParams.zip(entryParams).map { case (origP, inP) => origP.id -> inP }.toMap

          val (fastBMap, fastLMap) =
            freshSubstForLoop(keepOrigBlockIds = false, keepNonLiveOutLets = false)
          val (slowBMap, slowLMap) = freshSubstForLoop(
            keepOrigBlockIds = true,
            keepNonLiveOutLets = !hasExitMerge
          )
          val fastHeaderId = fastBMap(plan.header.id)
          fastBMap.values.foreach(markFastBlock)

          buf.label(preheaderL, entryParams)
          val initIdx = entryParams(spec.idxParamPos)
          val initExitArgs = spec.exitNext.args.map {
            case nir.Val.Local(id, _) if entryByOrig.contains(id) => entryByOrig(id)
            case other                                            => other
          }
          emitCountedEntryCheck(
            buf = buf,
            spec = spec,
            curIdx = initIdx,
            gateNext = nir.Next.Label(gateL, Nil),
            exitNext = routeToExitFrom(plan.header.id, spec.exitNext.id, initExitArgs, id => entryByOrig(id)),
            slowFallbackNext = nir.Next.Label(plan.header.id, entryParams)
          )

          buf.label(gateL, Nil)
          val rceStartL = fresh()
          if (plan.needsAnyBarrierGate) {
            markFastBlock(rceStartL)
            emitBarrierGateBranch(
              buf,
              gateL,
              nir.Next.Label(plan.header.id, entryParams),
              nir.Next.Label(rceStartL, Nil)
            )
          } else {
            buf.jump(nir.Next.Label(rceStartL, Nil))
          }

          buf.label(rceStartL, Nil)
          val effExclBound = emitEffectiveExclusiveBound(buf, spec)
          emitHoistedFieldLoads(
            buf = buf,
            startBlockId = rceStartL,
            slowFallbackNext = nir.Next.Label(plan.header.id, entryParams)
          )
          val fastLaunchL = emitRceGuardsAndLaunch(
            buf = buf,
            rceArrays = spec.rceArrays,
            curIdx = initIdx,
            exclBound = effExclBound,
            step = spec.step,
            slowFallbackNext = nir.Next.Label(plan.header.id, entryParams),
            fastEntryNext = nir.Next.Label(fastHeaderId, entryParams)
          )

          val fastInsts = emitClonedLoopBlocks(
            blockIdMap = fastBMap,
            localMap = fastLMap,
            onExitEdge = routeToExitFrom,
            onBackedgeToHeader = args => nir.Next.Label(fastHeaderId, args),
            hoistedReplacements = plan.hoistedByLoadId
          )
          fastInsts.foreach(buf += _)
          fastClusters += FastClusterRecord(
            fastHeaderId = fastHeaderId,
            blockIds = fastBMap.values.toSet,
            fastSetupLOpt = if (plan.needsAnyBarrierGate) Some(fastLaunchL) else None,
            hasMustNotEvac = markEvac,
            hasMustNotMarking = markMarking,
            fastIdxParamOpt = Some(fastLMap(spec.idxParam.id).id),
            rceArrayOffsetRanges = rceOffsetMap,
            insts = fastInsts
          )

          val slowInsts = emitClonedLoopBlocks(
            blockIdMap = slowBMap,
            localMap = slowLMap,
            onExitEdge = routeToExitFrom,
            onBackedgeToHeader = args => nir.Next.Label(plan.header.id, args)
          )
          slowInsts.foreach(buf += _)

          emitExitMergeBlock(buf)
        }
      } else if (!hasYieldPoints) {
        // ---------------------------------------------------------------------
        // Mode 2 (Uncounted ST): Single-Threaded 2-Way Barriers-Free Versioning
        // ---------------------------------------------------------------------
        val preheaderL = fresh()
        val fastSetupL = fresh()
        emitEntryRedirect(preheaderL)

        val entryParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
        val (fastBMap, fastLMap) =
          freshSubstForLoop(keepOrigBlockIds = false, keepNonLiveOutLets = false)
        val (slowBMap, slowLMap) = freshSubstForLoop(
          keepOrigBlockIds = true,
          keepNonLiveOutLets = !hasExitMerge
        )
        val fastHeaderId = fastBMap(plan.header.id)

        markFastBlock(fastSetupL)
        fastBMap.values.foreach(markFastBlock)

        buf.label(preheaderL, entryParams)
        if (plan.needsAnyBarrierGate) {
          emitBarrierGateBranch(
            buf,
            preheaderL,
            nir.Next.Label(plan.header.id, entryParams),
            nir.Next.Label(fastSetupL, Nil)
          )
        } else {
          buf.jump(nir.Next.Label(fastSetupL, Nil))
        }

        buf.label(fastSetupL, Nil)
        val postHoistSetupL = emitHoistedFieldLoads(
          buf = buf,
          startBlockId = fastSetupL,
          slowFallbackNext = nir.Next.Label(plan.header.id, entryParams)
        )
        buf.jump(nir.Next.Label(fastHeaderId, entryParams))

        val fastInsts = emitClonedLoopBlocks(
          blockIdMap = fastBMap,
          localMap = fastLMap,
          onExitEdge = routeToExitFrom,
          onBackedgeToHeader = args => nir.Next.Label(fastHeaderId, args),
          hoistedReplacements = plan.hoistedByLoadId
        )
        fastInsts.foreach(buf += _)
        fastClusters += FastClusterRecord(
          fastHeaderId = fastHeaderId,
          blockIds = fastBMap.values.toSet,
          fastSetupLOpt = if (plan.needsAnyBarrierGate) Some(postHoistSetupL) else None,
          hasMustNotEvac = markEvac,
          hasMustNotMarking = markMarking,
          fastIdxParamOpt = None,
          rceArrayOffsetRanges = Map.empty,
          insts = fastInsts
        )

        val slowInsts = emitClonedLoopBlocks(
          blockIdMap = slowBMap,
          localMap = slowLMap,
          onExitEdge = routeToExitFrom,
          onBackedgeToHeader = args => nir.Next.Label(plan.header.id, args)
        )
        slowInsts.foreach(buf += _)

        emitExitMergeBlock(buf)
      } else {
        // ---------------------------------------------------------------------
        // Mode 3b (Uncounted MT): Leaf-Loop Strip-Mining (256 hops/poll)
        // ---------------------------------------------------------------------
        val outerHeaderL = fresh()
        val fastSetupL = fresh()
        val fastLatchL = fresh()
        val stripRefillL = fresh()

        emitEntryRedirect(outerHeaderL)

        val outerParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
        val (fastBMap, fastLMap) =
          freshSubstForLoop(keepOrigBlockIds = false, keepNonLiveOutLets = false)
        val (slowBMap, slowLMap) = freshSubstForLoop(
          keepOrigBlockIds = true,
          keepNonLiveOutLets = !hasExitMerge
        )
        val fastHeaderId = fastBMap(plan.header.id)
        val remParam = nir.Val.Local(fresh(), nir.Type.Int)

        markFastBlock(fastSetupL)
        markFastBlock(fastLatchL)
        fastBMap.values.foreach(markFastBlock)
        suppressYieldBackedges += ((fastLatchL, fastHeaderId))

        buf.label(outerHeaderL, outerParams)
        if (plan.needsAnyBarrierGate) {
          emitBarrierGateBranch(
            buf,
            outerHeaderL,
            nir.Next.Label(plan.header.id, outerParams),
            nir.Next.Label(fastSetupL, Nil)
          )
        } else {
          buf.jump(nir.Next.Label(fastSetupL, Nil))
        }

        buf.label(fastSetupL, Nil)
        val postHoistSetupL = emitHoistedFieldLoads(
          buf = buf,
          startBlockId = fastSetupL,
          slowFallbackNext = nir.Next.Label(plan.header.id, outerParams)
        )
        buf.jump(
          nir.Next.Label(
            fastHeaderId,
            outerParams :+ nir.Val.Int(UncountedStripIters)
          )
        )

        val rawFastInsts = emitClonedLoopBlocks(
          blockIdMap = fastBMap,
          localMap = fastLMap,
          onExitEdge = routeToExitFrom,
          onBackedgeToHeader = args => nir.Next.Label(fastLatchL, args),
          hoistedReplacements = plan.hoistedByLoadId
        )
        val patchedFastInsts = rawFastInsts.map {
          case lbl @ nir.Inst.Label(id, params) if id == fastHeaderId =>
            nir.Inst.Label(id, params :+ remParam)(lbl.pos)
          case other => other
        }
        patchedFastInsts.foreach(buf += _)

        val latchParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
        buf.label(fastLatchL, latchParams)
        val remNext =
          buf.bin(nir.Bin.Isub, nir.Type.Int, remParam, nir.Val.Int(1), nir.Next.None)
        val hasBudget =
          buf.comp(nir.Comp.Sgt, nir.Type.Int, remNext, nir.Val.Int(0), nir.Next.None)
        buf.branch(
          hasBudget,
          nir.Next.Label(fastHeaderId, latchParams :+ remNext),
          nir.Next.Label(stripRefillL, latchParams)
        )

        fastClusters += FastClusterRecord(
          fastHeaderId = fastHeaderId,
          blockIds = fastBMap.values.toSet,
          fastSetupLOpt = if (plan.needsAnyBarrierGate) Some(postHoistSetupL) else None,
          hasMustNotEvac = markEvac,
          hasMustNotMarking = markMarking,
          fastIdxParamOpt = None,
          rceArrayOffsetRanges = Map.empty,
          insts = patchedFastInsts
        )

        val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
        buf.label(stripRefillL, refillParams)
        buf.jump(nir.Next.Label(outerHeaderL, refillParams))

        val slowInsts = emitClonedLoopBlocks(
          blockIdMap = slowBMap,
          localMap = slowLMap,
          onExitEdge = routeToExitFrom,
          onBackedgeToHeader = args => nir.Next.Label(plan.header.id, args)
        )
        slowInsts.foreach(buf += _)

        emitExitMergeBlock(buf)
      }

      clusterByHeader(plan.header.id) = buf.toSeq
    }

    val finalBuf = mutable.ArrayBuffer.empty[nir.Inst]
    blockOrder.foreach { blkId =>
      if (nonHeaderLoopBlocks.contains(blkId)) {
        ()
      } else if (clusterByHeader.contains(blkId)) {
        finalBuf ++= clusterByHeader(blkId)
      } else {
        val raw = rawBlockInsts(blkId)
        val redirectXform = new nir.Transform {
          override def onNext(n: nir.Next): nir.Next = n match {
            case nir.Next.Label(target, args) =>
              forwardRedirect.get((blkId, target)) match {
                case Some(newHeader) => nir.Next.Label(newHeader, args)
                case None            => n
              }
            case other => super.onNext(other)
          }
        }
        var i = 0
        while (i < raw.size - 1) {
          finalBuf += raw(i)
          i += 1
        }
        finalBuf += redirectXform.onInst(raw.last)
      }
    }

    val rewrittenInsts = finalBuf.toSeq

    val (
      finalInstsWithTrampolines,
      extraEvacFastBlks,
      extraMarkingFastBlks,
      extraSuppressBackedges,
      rceArrayLoads,
      rceArrayStores,
      iterConfinedLoads,
      fastEqOnlyLoads,
      fastRawEncLoads,
      fastRawStores,
      preEncodeMap,
      preEncodedCompMap,
      preloadCardBiasBlks,
      sunkDecodeMap
    ) = analyzeFastBlocks(
      defn,
      rewrittenInsts,
      fastClusters.toSeq,
      mustNotMarkingFastBlocks.toSet,
      fresh,
      helixLowering
    )

    mustNotEvacFastBlocks ++= extraEvacFastBlks
    mustNotMarkingFastBlocks ++= extraMarkingFastBlks
    suppressYieldBackedges ++= extraSuppressBackedges

    Result(
      insts = finalInstsWithTrampolines,
      rewrote = true,
      evacGateBlocks = evacGateBlocks.toSet,
      evacAndMarkingGateBlocks = evacAndMarkingGateBlocks.toSet,
      mustNotEvacFastBlocks = mustNotEvacFastBlocks.toSet,
      mustNotMarkingFastBlocks = mustNotMarkingFastBlocks.toSet,
      suppressYieldBackedges = suppressYieldBackedges.toSet,
      fastRceArrayLoads = rceArrayLoads,
      fastRceArrayStores = rceArrayStores,
      iterationConfinedFastRefLoads = iterConfinedLoads,
      fastEqOnlyRefLoads = fastEqOnlyLoads,
      fastCompressedRawEncLoads = fastRawEncLoads,
      fastCompressedRawStores = fastRawStores,
      fastSetupPreEncodes = preEncodeMap,
      fastPreEncodedComparisons = preEncodedCompMap,
      fastSetupPreloadCardBiasBlocks = preloadCardBiasBlks,
      fastSunkDecodes = sunkDecodeMap
    )
  }

  private def computeNullCheckOnlyLocals(
      defn: nir.Defn.Define,
      insts: Seq[nir.Inst],
      helixLowering: HelixLowering
  ): Set[nir.Local] = {
    val refLoads = mutable.Set.empty[nir.Local]
    val nullUses = mutable.Set.empty[nir.Local]
    val otherUses = mutable.Set.empty[nir.Local]
    insts.foreach {
      case nir.Inst.Let(id, nir.Op.Arrayload(ty, _, _), nir.Next.None)
          if HelixBarriers.isHelixReferenceType(ty) &&
            !helixLowering.hasDebugLocalName(defn, id) =>
        refLoads += id
      case nir.Inst.Let(id, nir.Op.Fieldload(ty, _, _), nir.Next.None)
          if HelixBarriers.isHelixReferenceType(ty) &&
            !helixLowering.hasDebugLocalName(defn, id) =>
        refLoads += id
      case _ => ()
    }
    if (refLoads.isEmpty) return Set.empty
    val scanner = new nir.Traverse {
      override def onOp(op: nir.Op): Unit = op match {
        case nir.Op.Comp(
              nir.Comp.Ieq | nir.Comp.Ine,
              _,
              nir.Val.Local(id, _),
              nir.Val.Null
            ) if refLoads.contains(id) =>
          nullUses += id
        case nir.Op.Comp(
              nir.Comp.Ieq | nir.Comp.Ine,
              _,
              nir.Val.Null,
              nir.Val.Local(id, _)
            ) if refLoads.contains(id) =>
          nullUses += id
        case _ => super.onOp(op)
      }
      override def onVal(v: nir.Val): Unit = v match {
        case nir.Val.Local(id, _) if refLoads.contains(id) =>
          otherUses += id
        case _ => super.onVal(v)
      }
      override def onInst(inst: nir.Inst): Unit = inst match {
        case _: nir.Inst.Label           => ()
        case nir.Inst.Let(_, op, unwind) => onOp(op); onNext(unwind)
        case other                       => super.onInst(other)
      }
    }
    insts.foreach(scanner.onInst)
    nullUses.filterNot(otherUses.contains).toSet
  }

  private def isAllowedLoopOp(
      op: nir.Op,
      helixLowering: HelixLowering,
      hoistedModules: scala.collection.Set[nir.Global.Top]
  ): Boolean =
    op match {
      case _: nir.Op.Arrayload | _: nir.Op.Fieldload | _: nir.Op.Arraystore | _: nir.Op.Fieldstore | _: nir.Op.Arraylength | _: nir.Op.Comp | _: nir.Op.Copy |
          _: nir.Op.Elem | _: nir.Op.Field | _: nir.Op.Extract | _: nir.Op.Insert | _: nir.Op.Vector | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf =>
        true
      case nir.Op.Load(_: nir.Type.PrimitiveKind, _, memOrder, _, _)
          if memOrder.forall(o => o == nir.MemoryOrder.Unordered || o == nir.MemoryOrder.Monotonic) =>
        true
      case binOp: nir.Op.Bin =>
        binOp.isPure
      case nir.Op.Conv(conv, toty, v) =>
        if (conv == nir.Conv.Ptrtoint) false
        else if ((conv == nir.Conv.Bitcast || conv == nir.Conv.Inttoptr) &&
            HelixBarriers.isHelixReferenceType(toty) &&
            !HelixBarriers.isHelixReferenceType(v.ty)) false
        else true
      case isOp: nir.Op.Is =>
        helixLowering.isSafepointFreeLoopIs(isOp)
      case asOp: nir.Op.As =>
        helixLowering.isSafepointFreeLoopAs(asOp)
      case unboxOp: nir.Op.Unbox =>
        helixLowering.isSafepointFreeLoopUnbox(unboxOp)
      case nir.Op.Module(name) =>
        helixLowering.isConstantModule(name) || hoistedModules.contains(name)
      case nir.Op.Call(_, nir.Val.Global(callee: nir.Global.Member, _), args) =>
        helixLowering.isLoopSafepointFreeCall(callee, args)
      case _ =>
        false
    }

  private def buildCopyAliasResolver(insts: Iterable[nir.Inst]): nir.Local => nir.Local = {
    val copyMap = mutable.Map.empty[nir.Local, nir.Local]
    insts.foreach {
      case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Local(src, _)), nir.Next.None) =>
        copyMap(id) = src
      case _ => ()
    }
    (id0: nir.Local) => {
      var cur = id0
      var steps = 0
      val limit = copyMap.size
      var done = false
      while (!done && steps <= limit) {
        copyMap.get(cur) match {
          case Some(nxt) if nxt != cur =>
            cur = nxt
            steps += 1
          case _ =>
            done = true
        }
      }
      cur
    }
  }

  private def buildAffineIndexExprMap(
      insts: Iterable[nir.Inst],
      copyRoot: nir.Local => nir.Local,
      targetIdxRoot: nir.Local,
      loopDefinedIds: Set[nir.Local],
      hoistedByLoadId: Map[nir.Local, nir.Val.Local]
  ): nir.Val => Option[AffineIndexExpr] = {
    val exprByLocal = mutable.Map.empty[nir.Local, AffineIndexExpr]
    val invShiftByLocal = mutable.Map.empty[nir.Local, (nir.Val.Local, Int)]

    def inOffsetBounds(off: Long): Boolean =
      off >= -MaxAffineIndexOffset.toLong && off <= MaxAffineIndexOffset.toLong

    def resolveInvBase(v: nir.Val): Option[(nir.Val.Local, Int)] = v match {
      case loc @ nir.Val.Local(id, nir.Type.Int) =>
        val root = copyRoot(id)
        if (root == targetIdxRoot) None
        else if (!loopDefinedIds.contains(root)) {
          val canon = if (root == id) loc else nir.Val.Local(root, nir.Type.Int)
          Some((canon, 0))
        } else {
          hoistedByLoadId
            .get(root)
            .filter(_.ty == nir.Type.Int)
            .map(h => (h, 0))
            .orElse(invShiftByLocal.get(root).orElse(invShiftByLocal.get(id)))
        }
      case _ => None
    }

    def lookupExpr(v: nir.Val): Option[AffineIndexExpr] = v match {
      case nir.Val.Local(id, nir.Type.Int) =>
        val root = copyRoot(id)
        if (root == targetIdxRoot) Some(AffineIndexExpr(None, 0))
        else exprByLocal.get(root).orElse(exprByLocal.get(id))
      case _ => None
    }

    def tryCombine(binOp: nir.Bin, l: nir.Val, r: nir.Val): Option[AffineIndexExpr] =
      if (binOp == nir.Bin.Iadd) {
        (l, r) match {
          case (lv, nir.Val.Int(c)) =>
            lookupExpr(lv).flatMap { e =>
              val off = e.constOffset.toLong + c.toLong
              if (inOffsetBounds(off)) Some(e.copy(constOffset = off.toInt)) else None
            }
          case (nir.Val.Int(c), rv) =>
            lookupExpr(rv).flatMap { e =>
              val off = e.constOffset.toLong + c.toLong
              if (inOffsetBounds(off)) Some(e.copy(constOffset = off.toInt)) else None
            }
          case (lv, rv) =>
            (lookupExpr(lv), resolveInvBase(rv)) match {
              case (Some(e), Some((base, baseOff))) if e.invBaseOpt.isEmpty =>
                val off = e.constOffset.toLong + baseOff.toLong
                if (inOffsetBounds(off)) Some(AffineIndexExpr(Some(base), off.toInt)) else None
              case _ =>
                (resolveInvBase(lv), lookupExpr(rv)) match {
                  case (Some((base, baseOff)), Some(e)) if e.invBaseOpt.isEmpty =>
                    val off = e.constOffset.toLong + baseOff.toLong
                    if (inOffsetBounds(off)) Some(AffineIndexExpr(Some(base), off.toInt)) else None
                  case _ => None
                }
            }
        }
      } else {
        // Isub: only `(expr) - const` preserves the +1 direction on `idx`.
        (l, r) match {
          case (lv, nir.Val.Int(c)) =>
            lookupExpr(lv).flatMap { e =>
              val off = e.constOffset.toLong - c.toLong
              if (inOffsetBounds(off)) Some(e.copy(constOffset = off.toInt)) else None
            }
          case _ => None
        }
      }

    def tryInvShift(binOp: nir.Bin, l: nir.Val, r: nir.Val): Option[(nir.Val.Local, Int)] =
      if (binOp == nir.Bin.Iadd) {
        (l, r) match {
          case (lv, nir.Val.Int(c)) =>
            resolveInvBase(lv).flatMap {
              case (b, off0) =>
                val off = off0.toLong + c.toLong
                if (inOffsetBounds(off)) Some((b, off.toInt)) else None
            }
          case (nir.Val.Int(c), rv) =>
            resolveInvBase(rv).flatMap {
              case (b, off0) =>
                val off = off0.toLong + c.toLong
                if (inOffsetBounds(off)) Some((b, off.toInt)) else None
            }
          case _ => None
        }
      } else {
        (l, r) match {
          case (lv, nir.Val.Int(c)) =>
            resolveInvBase(lv).flatMap {
              case (b, off0) =>
                val off = off0.toLong - c.toLong
                if (inOffsetBounds(off)) Some((b, off.toInt)) else None
            }
          case _ => None
        }
      }

    var changed = true
    var rounds = 0
    while (changed && rounds < 3) {
      changed = false
      rounds += 1
      insts.foreach {
        case nir.Inst.Let(
              id,
              nir.Op.Bin(binOp @ (nir.Bin.Iadd | nir.Bin.Isub), nir.Type.Int, l, r),
              nir.Next.None
            ) =>
          if (!exprByLocal.contains(id)) {
            tryCombine(binOp, l, r).foreach { expr =>
              exprByLocal(id) = expr
              changed = true
            }
          }
          if (!exprByLocal.contains(id) && !invShiftByLocal.contains(id)) {
            tryInvShift(binOp, l, r).foreach { shift =>
              invShiftByLocal(id) = shift
              changed = true
            }
          }
        case _ => ()
      }
    }
    lookupExpr
  }

  private sealed trait CountedCmpKind
  private object CountedCmpKind {
    case object AscLt extends CountedCmpKind
    case object AscLe extends CountedCmpKind
    case object DescGt extends CountedCmpKind
    case object DescGe extends CountedCmpKind
    case object Ine extends CountedCmpKind
  }

  private def collectHoistableFieldLoads(
      bodyBlocks: IndexedSeq[Block],
      origNullOnly: Set[nir.Local],
      fresh: nir.Fresh,
      helixLowering: HelixLowering
  ): (Seq[HoistedFieldSpec], Map[nir.Local, nir.Val.Local]) = {
    val loopDefinedIds = mutable.Set.empty[nir.Local]
    val writtenFields = mutable.Set.empty[nir.Global.Member]
    var hasNonReadOnlyCall = false
    var hasAcquireSync = false
    bodyBlocks.foreach { b =>
      b.params.foreach(p => loopDefinedIds += p.id)
      b.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          loopDefinedIds += id
          op match {
            case nir.Op.Fieldstore(_, _, name, _) =>
              writtenFields += name
            case nir.Op.Field(_, name) =>
              writtenFields += name
            case nir.Op.Fieldload(_, _, name) =>
              if (helixLowering.isFieldVolatileOrFinal(name)._1) {
                hasAcquireSync = true
              }
            case nir.Op.Load(_, _, Some(ord), _, _) if ord != nir.MemoryOrder.Unordered && ord != nir.MemoryOrder.Monotonic =>
              hasAcquireSync = true
            case _: nir.Op.Fence | _: nir.Op.AtomicFence | _: nir.Op.AtomicLoad | _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate | _: nir.Op.CmpXchg =>
              hasAcquireSync = true
            case nir.Op.Call(_, nir.Val.Global(callee: nir.Global.Member, _), _) =>
              if (!helixLowering.isReadOnlyLoopCall(callee)) {
                hasNonReadOnlyCall = true
              }
              if (!helixLowering.isReadOnlyNonAcquireLoopCall(callee)) {
                hasAcquireSync = true
              }
            case _: nir.Op.Call =>
              hasNonReadOnlyCall = true
              hasAcquireSync = true
            case _ => ()
          }
        case _ => ()
      }
    }

    val specs = mutable.ArrayBuffer.empty[HoistedFieldSpec]
    val byKey = mutable.Map.empty[(nir.Local, nir.Global.Member, nir.Type), nir.Val.Local]
    val byLoadId = mutable.Map.empty[nir.Local, nir.Val.Local]
    bodyBlocks.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(
              id,
              nir.Op.Fieldload(ty, obj @ nir.Val.Local(objId, objTy), fieldName),
              nir.Next.None
            )
            if !loopDefinedIds.contains(objId) &&
              objTy.isInstanceOf[nir.Type.RefKind] &&
              !origNullOnly.contains(id) &&
              !writtenFields.contains(fieldName) &&
              (HelixBarriers.isHelixReferenceType(ty) || ty.isInstanceOf[nir.Type.PrimitiveKind]) =>
          val (isVol, isFin) = helixLowering.isFieldVolatileOrFinal(fieldName)
          if (!isVol && ((!hasNonReadOnlyCall && !hasAcquireSync) || isFin)) {
            val key = (objId, fieldName, ty)
            byKey.get(key) match {
              case Some(existing) =>
                byLoadId(id) = existing
              case None if specs.size < MaxHoistedFieldLoads =>
                val hoistedLocal = nir.Val.Local(fresh(), ty)
                specs += HoistedFieldSpec(hoistedLocal, obj, fieldName)
                byKey(key) = hoistedLocal
                byLoadId(id) = hoistedLocal
              case None => ()
            }
          }
        case _ => ()
      }
    }
    (specs.toSeq, byLoadId.toMap)
  }

  private def detectCountedIntPlusOne(
      header: Block,
      bodyBlocks: IndexedSeq[Block],
      bodyIds: Set[nir.Local],
      backPreds: Set[Block],
      exitIdSet: Set[nir.Local],
      liveOutIdSet: Set[nir.Local],
      hoistedByLoadId: Map[nir.Local, nir.Val.Local]
  ): Option[CountedLoopSpec] = {
    if (header.insts.size < 2) return None
    val prefixInsts = header.insts.slice(0, header.insts.size - 2)
    val prefixCopies = mutable.ArrayBuffer.empty[nir.Inst.Let]
    val allPrefixAreCopies = prefixInsts.forall {
      case letCopy @ nir.Inst.Let(_, _: nir.Op.Copy, nir.Next.None) =>
        prefixCopies += letCopy
        true
      case _ =>
        false
    }
    if (!allPrefixAreCopies) return None

    val (condLetId, comp, lhs, rhs, thenNext, elseNext) =
      (header.insts(header.insts.size - 2), header.insts.last) match {
        case (
              nir.Inst.Let(cid, nir.Op.Comp(c, nir.Type.Int, l, r), nir.Next.None),
              nir.Inst.If(
                nir.Val.Local(ifCid, _),
                tNext: nir.Next.Label,
                eNext: nir.Next.Label
              )
            ) if cid == ifCid =>
          (cid, c, l, r, tNext, eNext)
        case _ =>
          return None
      }

    // `overrideHeaderBody` replaces `condLetId` with a strip-bounded compare;
    // require `condLetId` to have zero other uses inside the loop or exit args.
    var condOtherUse = false
    val condUseCheck = new nir.Traverse {
      override def onVal(v: nir.Val): Unit = {
        v match {
          case nir.Val.Local(id, _) if id == condLetId => condOtherUse = true
          case _                                       => ()
        }
        super.onVal(v)
      }
    }
    thenNext.args.foreach(condUseCheck.onVal)
    elseNext.args.foreach(condUseCheck.onVal)
    prefixInsts.foreach(condUseCheck.onInst)
    bodyBlocks.tail.foreach(b => b.insts.foreach(condUseCheck.onInst))
    if (condOtherUse) return None

    val copyRoot = buildCopyAliasResolver(bodyBlocks.flatMap(_.insts))
    def resolveVal(v: nir.Val): nir.Val = v match {
      case nir.Val.Local(id, ty) => nir.Val.Local(copyRoot(id), ty)
      case other                 => other
    }

    val blockById = bodyBlocks.map(b => b.id -> b).toMap
    val loopDefinedIds = mutable.Set.empty[nir.Local]
    bodyBlocks.foreach { b =>
      b.params.foreach(p => loopDefinedIds += p.id)
      b.insts.foreach {
        case nir.Inst.Let(id, _, _) => loopDefinedIds += id
        case _                      => ()
      }
    }
    val headerParamIdSet = header.params.map(_.id).toSet

    // Resolve direct external exits as well as pure Scala 3 `while (i < n && cond)`
    // short-circuit join blocks (`else -> join(false)` where `join(%c)` immediately
    // branches `if %c then body else exit(...)` with zero side effects).
    def resolveConstExit(next: nir.Next.Label, depth: Int): Option[nir.Next.Label] =
      if (exitIdSet.contains(next.id)) {
        val argsValid = next.args.forall {
          case nir.Val.Local(id, _) => !loopDefinedIds.contains(id) || headerParamIdSet.contains(id)
          case _                    => true
        }
        if (argsValid) Some(next) else None
      } else if (depth < 4 && bodyIds.contains(next.id) && next.id != header.id) {
        blockById.get(next.id).flatMap { blk =>
          if (blk.params.size != next.args.size || blk.insts.isEmpty) None
          else {
            val env = mutable.Map.empty[nir.Local, nir.Val]
            blk.params.zip(next.args).foreach { case (p, a) => env(p.id) = a }
            def subst(v: nir.Val): nir.Val = v match {
              case nir.Val.Local(id, _) => env.getOrElse(id, v)
              case other                => other
            }
            val definesLiveOut =
              blk.params.exists(p => liveOutIdSet.contains(p.id)) ||
                blk.insts.exists {
                  case nir.Inst.Let(id, _, _) => liveOutIdSet.contains(id)
                  case _                      => false
                }
            val pureBody = !definesLiveOut && blk.insts.init.forall {
              case nir.Inst.Let(id, nir.Op.Copy(src), nir.Next.None) =>
                env(id) = subst(src)
                true
              case _ => false
            }
            if (!pureBody) None
            else
              blk.insts.last match {
                case nir.Inst.Jump(nir.Next.Label(t, a)) =>
                  resolveConstExit(nir.Next.Label(t, a.map(subst)), depth + 1)
                case nir.Inst.If(c, nir.Next.Label(t1, a1), nir.Next.Label(t2, a2)) =>
                  subst(c) match {
                    case nir.Val.True  => resolveConstExit(nir.Next.Label(t1, a1.map(subst)), depth + 1)
                    case nir.Val.False => resolveConstExit(nir.Next.Label(t2, a2.map(subst)), depth + 1)
                    case _             => None
                  }
                case _ => None
              }
          }
        }
      } else None

    val thenExitOpt = resolveConstExit(thenNext, 0)
    val elseExitOpt = resolveConstExit(elseNext, 0)

    val normLhs = resolveVal(lhs)
    val normRhs = resolveVal(rhs)
    val thenIsBody =
      bodyIds.contains(thenNext.id) && thenNext.id != header.id && elseExitOpt.isDefined
    val elseIsBody =
      thenExitOpt.isDefined && bodyIds.contains(elseNext.id) && elseNext.id != header.id
    if (thenIsBody == elseIsBody) return None

    val (bodyNext, exitNext) =
      if (thenIsBody) (thenNext, elseExitOpt.get) else (elseNext, thenExitOpt.get)
    val effComp: nir.Comp =
      if (thenIsBody) comp
      else
        comp match {
          case nir.Comp.Slt => nir.Comp.Sge
          case nir.Comp.Sle => nir.Comp.Sgt
          case nir.Comp.Sgt => nir.Comp.Sle
          case nir.Comp.Sge => nir.Comp.Slt
          case nir.Comp.Ieq => nir.Comp.Ine
          case nir.Comp.Ine => nir.Comp.Ieq
          case other        => other
        }

    val hParamIndexById = header.params.map(_.id).zipWithIndex.toMap
    val candidates = mutable.ArrayBuffer.empty[(nir.Local, nir.Val, CountedCmpKind)]

    def tryAddCand(iVal: nir.Val, bVal: nir.Val, kind: CountedCmpKind): Unit =
      iVal match {
        case nir.Val.Local(id, nir.Type.Int) if hParamIndexById.contains(id) =>
          candidates += ((id, bVal, kind))
        case _ => ()
      }

    effComp match {
      case nir.Comp.Slt =>
        tryAddCand(normLhs, normRhs, CountedCmpKind.AscLt)
        tryAddCand(normRhs, normLhs, CountedCmpKind.DescGt)
      case nir.Comp.Sle =>
        tryAddCand(normLhs, normRhs, CountedCmpKind.AscLe)
        tryAddCand(normRhs, normLhs, CountedCmpKind.DescGe)
      case nir.Comp.Sgt =>
        tryAddCand(normLhs, normRhs, CountedCmpKind.DescGt)
        tryAddCand(normRhs, normLhs, CountedCmpKind.AscLt)
      case nir.Comp.Sge =>
        tryAddCand(normLhs, normRhs, CountedCmpKind.DescGe)
        tryAddCand(normRhs, normLhs, CountedCmpKind.AscLe)
      case nir.Comp.Ine =>
        tryAddCand(normLhs, normRhs, CountedCmpKind.Ine)
        tryAddCand(normRhs, normLhs, CountedCmpKind.Ine)
      case _ => ()
    }
    if (candidates.isEmpty) return None

    val allBodyTerminatorsValid = bodyBlocks.tail.forall { b =>
      b.insts.lastOption.exists {
        case nir.Inst.Jump(_: nir.Next.Label)                     => true
        case nir.Inst.If(_, _: nir.Next.Label, _: nir.Next.Label) => true
        case _                                                    => false
      }
    }
    if (!allBodyTerminatorsValid) return None

    def detectUniformBackedgeStep(idxId: nir.Local, idxPos: Int): Option[Int] = {
      val stepByLocal = mutable.Map.empty[nir.Local, Int]
      bodyBlocks.foreach { b =>
        b.insts.foreach {
          case nir.Inst.Let(
                incId,
                nir.Op.Bin(binOp @ (nir.Bin.Iadd | nir.Bin.Isub), nir.Type.Int, l, r),
                nir.Next.None
              ) =>
            val stepOpt: Option[Int] =
              if (binOp == nir.Bin.Iadd) {
                (l, r) match {
                  case (nir.Val.Local(lid, _), nir.Val.Int(k)) if copyRoot(lid) == idxId && (k == -1 || (k >= 1 && k <= MaxCountedPositiveStride)) =>
                    Some(k)
                  case (nir.Val.Int(k), nir.Val.Local(rid, _)) if copyRoot(rid) == idxId && (k == -1 || (k >= 1 && k <= MaxCountedPositiveStride)) =>
                    Some(k)
                  case _ => None
                }
              } else {
                (l, r) match {
                  case (nir.Val.Local(lid, _), nir.Val.Int(1)) if copyRoot(lid) == idxId =>
                    Some(-1)
                  case (nir.Val.Local(lid, _), nir.Val.Int(k)) if copyRoot(lid) == idxId && k <= -1 && k >= -MaxCountedPositiveStride =>
                    Some(-k)
                  case _ => None
                }
              }
            stepOpt.foreach(st => stepByLocal(incId) = st)
          case _ => ()
        }
      }
      if (stepByLocal.isEmpty) return None

      var uniformStepOpt: Option[Int] = None
      val allOk = backPreds.forall { bp =>
        def checkEdgeNext(n: nir.Next): Boolean = n match {
          case nir.Next.Label(target, args) if target == header.id =>
            idxPos < args.size && (args(idxPos) match {
              case nir.Val.Local(aid, nir.Type.Int) =>
                stepByLocal.get(copyRoot(aid)) match {
                  case Some(st) =>
                    uniformStepOpt match {
                      case None =>
                        uniformStepOpt = Some(st)
                        true
                      case Some(prev) =>
                        prev == st
                    }
                  case None => false
                }
              case _ => false
            })
          case _ => true
        }
        bp.insts.lastOption.exists {
          case nir.Inst.Jump(n)       => checkEdgeNext(n)
          case nir.Inst.If(_, tN, eN) => checkEdgeNext(tN) && checkEdgeNext(eN)
          case _                      => false
        }
      }
      if (allOk) uniformStepOpt else None
    }

    val matchedOpt: Option[(nir.Local, Int, nir.Val, Int, Boolean, Boolean)] =
      candidates.iterator
        .flatMap {
          case (candIdxId, candBound, kind) =>
            val boundIsInvariant = candBound match {
              case _: nir.Val.Int                   => true
              case nir.Val.Local(bId, nir.Type.Int) => !loopDefinedIds.contains(bId)
              case _                                => false
            }
            if (!boundIsInvariant) None
            else {
              val idxPos = hParamIndexById(candIdxId)
              detectUniformBackedgeStep(candIdxId, idxPos).flatMap { step =>
                if (step >= 1) {
                  kind match {
                    case CountedCmpKind.AscLt =>
                      Some((candIdxId, idxPos, candBound, step, false, false))
                    case CountedCmpKind.AscLe =>
                      Some((candIdxId, idxPos, candBound, step, true, false))
                    case CountedCmpKind.Ine if step == 1 =>
                      Some((candIdxId, idxPos, candBound, step, false, true))
                    case _ => None
                  }
                } else if (step == -1) {
                  kind match {
                    case CountedCmpKind.DescGt =>
                      Some((candIdxId, idxPos, candBound, step, false, false))
                    case CountedCmpKind.DescGe =>
                      Some((candIdxId, idxPos, candBound, step, true, false))
                    case CountedCmpKind.Ine =>
                      Some((candIdxId, idxPos, candBound, step, false, true))
                    case _ => None
                  }
                } else None
              }
            }
        }
        .find(_ => true)

    if (matchedOpt.isEmpty) return None
    val (idxId, idxPos, boundVal, step, isInclusive, isIneExit) = matchedOpt.get
    val idxParam = header.params(idxPos)

    // Collect loop-invariant arrays indexed by `idxParam + c` or `invBase + idxParam + c`
    // (`-1024 <= c <= 1024`, where `invBase` is a loop-invariant or hoisted `Int` local)
    // across `Arrayload` and `Arraystore` for pre-strip non-throwing 64-bit widened interval RCE.
    // Keyed by `(arr.id, invBaseOpt.map(_.id))` so slice copies (`dst(dstOff + i) = src(srcOff + i)`)
    // and same-array two-base shifts (`buf(dstOff + i) = buf(srcOff + i)`) eliminate BOTH bounds checks.
    // To preserve LLVM `LoopVectorize` dual-`movdqu` SIMD on read-read stencils (`arr(i) eq arr(i + 1)`)
    // without triggering LLVM `LoopLoadElimination` `FirstOrderRecurrence` `shufps` chains:
    //   - Single uniform offset `{c}` (`-1024 <= c <= 1024`): RCE `[c, c]`.
    //   - Load+store shift (`< 2` `Arrayload`s on key, e.g. `arr(i) = arr(i - 1)`): RCE `[min, max]`.
    //   - Multi-load read-read stencil (`>= 2` `Arrayload`s at distinct offsets containing `0`): RCE `[0, 0]`.
    val affineExprOf =
      buildAffineIndexExprMap(
        bodyBlocks.flatMap(_.insts),
        copyRoot,
        idxId,
        loopDefinedIds.toSet,
        hoistedByLoadId
      )
    val rceOrder = mutable.ArrayBuffer.empty[(nir.Val.Local, Option[nir.Val.Local])]
    val rceOffsetsByKey = mutable.Map.empty[(nir.Local, Option[nir.Local]), mutable.Set[Int]]
    val rceLoadCountByKey = mutable.Map.empty[(nir.Local, Option[nir.Local]), Int]

    def recordRceAccess(arrVal: nir.Val, idxVal: nir.Val, isLoad: Boolean): Unit =
      arrVal match {
        case arrLocal @ nir.Val.Local(arrId, _) =>
          val canonArrId = copyRoot(arrId)
          val rceLocalOpt: Option[nir.Val.Local] =
            if (!loopDefinedIds.contains(canonArrId)) {
              Some(
                if (canonArrId == arrId) arrLocal
                else nir.Val.Local(canonArrId, arrLocal.ty)
              )
            } else {
              hoistedByLoadId.get(canonArrId)
            }
          rceLocalOpt.foreach { canonLocal =>
            affineExprOf(idxVal).foreach { expr =>
              val key = (canonLocal.id, expr.invBaseOpt.map(_.id))
              rceOffsetsByKey.get(key) match {
                case Some(offs) =>
                  offs += expr.constOffset
                  if (isLoad) {
                    rceLoadCountByKey(key) = rceLoadCountByKey.getOrElse(key, 0) + 1
                  }
                case None =>
                  if (rceOrder.size < MaxRceArraysPerLoop) {
                    rceOrder += ((canonLocal, expr.invBaseOpt))
                    rceOffsetsByKey(key) = mutable.Set(expr.constOffset)
                    if (isLoad) rceLoadCountByKey(key) = 1
                  }
              }
            }
          }
        case _ => ()
      }

    bodyBlocks.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(_, nir.Op.Arrayload(_, arrV, idxV), nir.Next.None) =>
          recordRceAccess(arrV, idxV, isLoad = true)
        case nir.Inst.Let(_, nir.Op.Arraystore(_, arrV, idxV, _), nir.Next.None) =>
          recordRceAccess(arrV, idxV, isLoad = false)
        case _ => ()
      }
    }

    val rceSpecs = rceOrder.flatMap {
      case (a, invBaseOpt) =>
        val key = (a.id, invBaseOpt.map(_.id))
        val offs = rceOffsetsByKey(key)
        val loadCnt = rceLoadCountByKey.getOrElse(key, 0)
        if (offs.size == 1) Some(AffineRceArraySpec(a, invBaseOpt, offs.head, offs.head))
        else if (loadCnt < 2) Some(AffineRceArraySpec(a, invBaseOpt, offs.min, offs.max))
        else if (offs.contains(0)) Some(AffineRceArraySpec(a, invBaseOpt, 0, 0))
        else None
    }.toSeq

    Some(
      CountedLoopSpec(
        idxParamPos = idxPos,
        idxParam = idxParam,
        boundVal = boundVal,
        step = step,
        isInclusive = isInclusive,
        isIneExit = isIneExit,
        headerCopyPrefix = prefixCopies.toSeq,
        condLetId = condLetId,
        bodyNext = bodyNext,
        exitNext = exitNext,
        rceArrays = rceSpecs
      )
    )
  }

  /** Self-contained fail-closed MAY-be-stackalloc provenance pass over `allInsts` (since `HelixLoopVersioning.rewrite` executes before
   *  `HelixLowering.initMethodAnalysis`).
   */
  private def computeMayBeStackallocLocals(allInsts: Seq[nir.Inst]): Set[nir.Local] = {
    val mayStack = mutable.Set.empty[nir.Local]
    val labelParams = mutable.Map.empty[nir.Local, Seq[nir.Val.Local]]
    allInsts.foreach {
      case nir.Inst.Label(id, params) =>
        labelParams(id) = params
        params.foreach { p =>
          if (p.ty == nir.Type.Ptr) mayStack += p.id
        }
      case nir.Inst.Let(id, op, _) =>
        op match {
          case _: nir.Op.Stackalloc =>
            mayStack += id
          case nir.Op.Conv(conv, _, _) if conv != nir.Conv.Bitcast =>
            mayStack += id
          case _ if op.resty == nir.Type.Ptr =>
            op match {
              case _: nir.Op.Load | _: nir.Op.AtomicLoad | _: nir.Op.AtomicUpdate | _: nir.Op.Varload | _: nir.Op.Call =>
                mayStack += id
              case _ => ()
            }
          case _ => ()
        }
      case _ => ()
    }
    if (mayStack.isEmpty) return Set.empty

    var changed = true
    var rounds = 0
    while (changed && rounds < 16) {
      changed = false
      rounds += 1
      def propEdge(next: nir.Next): Unit = next match {
        case nir.Next.Label(target, args) =>
          labelParams.get(target).foreach { params =>
            var i = 0
            val lim = math.min(args.size, params.size)
            while (i < lim) {
              args(i) match {
                case nir.Val.Local(aid, _) if mayStack.contains(aid) =>
                  if (mayStack.add(params(i).id)) changed = true
                case _ => ()
              }
              i += 1
            }
          }
        case _ => ()
      }
      allInsts.foreach {
        case nir.Inst.Let(id, op, _) if !mayStack.contains(id) =>
          val srcOpt: Option[nir.Val] = op match {
            case nir.Op.Copy(v)                      => Some(v)
            case nir.Op.Conv(nir.Conv.Bitcast, _, v) => Some(v)
            case nir.Op.As(_, v)                     => Some(v)
            case nir.Op.Field(obj, _)                => Some(obj)
            case nir.Op.Elem(_, ptr, _)              => Some(ptr)
            case _                                   => None
          }
          srcOpt.foreach {
            case nir.Val.Local(sid, _) if mayStack.contains(sid) =>
              mayStack += id
              changed = true
            case _ => ()
          }
        case nir.Inst.Jump(n) =>
          propEdge(n)
        case nir.Inst.If(_, tN, eN) =>
          propEdge(tN)
          propEdge(eN)
        case nir.Inst.Switch(_, dN, cases) =>
          propEdge(dN)
          cases.foreach {
            case nir.Next.Case(_, cN) => propEdge(cN)
            case _                    => ()
          }
        case _ => ()
      }
    }
    mayStack.toSet
  }

  private final case class FastRefLoadMeta(
      defBlockId: nir.Local,
      ty: nir.Type,
      canRawCompressed: Boolean,
      recordSafeHeapLoad: Boolean,
      knownNonNullAtLoad: Boolean
  )

  private def analyzeFastBlocks(
      defn: nir.Defn.Define,
      allInsts: Seq[nir.Inst],
      fastClusters: Seq[FastClusterRecord],
      existingMustNotMarkingBlocks: Set[nir.Local],
      fresh: nir.Fresh,
      helixLowering: HelixLowering
  ): (
      Seq[nir.Inst],
      Set[nir.Local],
      Set[nir.Local],
      Set[(nir.Local, nir.Local)],
      Set[nir.Local],
      Set[nir.Local],
      Set[nir.Local],
      Set[nir.Local],
      Map[nir.Local, nir.Local],
      Map[nir.Local, nir.Local],
      Map[nir.Local, Seq[PreEncodeSpec]],
      Map[nir.Local, PreEncodedCompSpec],
      Set[nir.Local],
      Map[nir.Local, Seq[SunkDecodeSpec]]
  ) = {
    if (fastClusters.isEmpty) {
      return (
        allInsts,
        Set.empty,
        Set.empty,
        Set.empty,
        Set.empty,
        Set.empty,
        Set.empty,
        Set.empty,
        Map.empty,
        Map.empty,
        Map.empty,
        Map.empty,
        Set.empty,
        Map.empty
      )
    }

    val defnName = defn.name
    val mayStackLocals = computeMayBeStackallocLocals(allInsts)
    def isMayStackVal(v: nir.Val): Boolean =
      v.ty == nir.Type.Ptr || (v match {
        case nir.Val.Local(id, _) => mayStackLocals.contains(id)
        case _                    => false
      })

    val labelParamsMap = mutable.Map.empty[nir.Local, Seq[nir.Val.Local]]
    val blockInstsMap = mutable.Map.empty[nir.Local, mutable.ArrayBuffer[nir.Inst]]
    val blockSuccsMap = mutable.Map.empty[nir.Local, mutable.Set[nir.Local]]

    locally {
      var curBlk: Option[nir.Local] = None
      def addSucc(from: nir.Local, n: nir.Next): Unit = n match {
        case nir.Next.Label(t, _)  => blockSuccsMap.getOrElseUpdate(from, mutable.Set.empty) += t
        case nir.Next.Unwind(_, i) => addSucc(from, i)
        case nir.Next.Case(_, i)   => addSucc(from, i)
        case _                     => ()
      }
      allInsts.foreach {
        case lbl @ nir.Inst.Label(id, params) =>
          curBlk = Some(id)
          labelParamsMap(id) = params
          blockInstsMap(id) = mutable.ArrayBuffer[nir.Inst](lbl)
          blockSuccsMap.getOrElseUpdate(id, mutable.Set.empty)
        case inst =>
          curBlk.foreach { bid =>
            blockInstsMap(bid) += inst
            inst match {
              case nir.Inst.Let(_, _, unw)       => if (unw != nir.Next.None) addSucc(bid, unw)
              case nir.Inst.Jump(n)              => addSucc(bid, n)
              case nir.Inst.If(_, tN, eN)        => addSucc(bid, tN); addSucc(bid, eN)
              case nir.Inst.Switch(_, dN, cases) =>
                addSucc(bid, dN)
                cases.foreach(addSucc(bid, _))
              case nir.Inst.Throw(_, unw) => addSucc(bid, unw)
              case _                      => ()
            }
          }
      }
    }

    def reachWithoutEntering(startTarget: nir.Local, stopBlk: nir.Local): Set[nir.Local] = {
      if (startTarget == stopBlk) return Set.empty
      val visited = mutable.Set[nir.Local](startTarget)
      val queue = mutable.Queue[nir.Local](startTarget)
      while (queue.nonEmpty) {
        val cur = queue.dequeue()
        blockSuccsMap.get(cur).foreach { succs =>
          succs.foreach { s =>
            if (s != stopBlk && visited.add(s)) {
              queue.enqueue(s)
            }
          }
        }
      }
      visited.toSet
    }

    val totalValUses = mutable.Map.empty[nir.Local, Int]
    val useBlocks = mutable.Map.empty[nir.Local, mutable.Set[nir.Local]]

    var curBlkIdOpt: Option[nir.Local] = None
    val counter = new nir.Traverse {
      override def onVal(v: nir.Val): Unit = v match {
        case nir.Val.Local(id, _) =>
          totalValUses(id) = totalValUses.getOrElse(id, 0) + 1
          curBlkIdOpt.foreach { bid =>
            useBlocks.getOrElseUpdate(id, mutable.Set.empty) += bid
          }
        case _ => super.onVal(v)
      }
      override def onInst(inst: nir.Inst): Unit = inst match {
        case nir.Inst.Label(id, _) =>
          curBlkIdOpt = Some(id)
        case other =>
          super.onInst(other)
      }
    }
    allInsts.foreach(counter.onInst)

    val rceLoads = mutable.Set.empty[nir.Local]
    val rceStores = mutable.Set.empty[nir.Local]
    val iterConfined = mutable.Set.empty[nir.Local]
    val eqOnly = mutable.Set.empty[nir.Local]
    val rawEncLoadMap = mutable.Map.empty[nir.Local, nir.Local]
    val rawStoreMap = mutable.Map.empty[nir.Local, nir.Local]
    val preEncodes =
      mutable.Map.empty[nir.Local, mutable.ArrayBuffer[PreEncodeSpec]]
    val preEncDedup =
      mutable.Map.empty[(nir.Local, nir.Val, nir.Type), nir.Local]
    val preEncComps = mutable.Map.empty[nir.Local, PreEncodedCompSpec]
    val preloadCardBiasBlocks = mutable.Set.empty[nir.Local]
    val sunkDecodesByEdge =
      mutable.Map.empty[(nir.Local, Boolean), mutable.ArrayBuffer[SunkDecodeSpec]]
    val edgeClusterHeader = mutable.Map.empty[(nir.Local, Boolean), nir.Local]

    def getOrCreatePreEncode(
        setupL: nir.Local,
        targetVal: nir.Val,
        slotTy: nir.Type
    ): nir.Local =
      preEncDedup.getOrElseUpdate(
        (setupL, targetVal, slotTy), {
          val encId = fresh()
          preEncodes.getOrElseUpdate(setupL, mutable.ArrayBuffer.empty) +=
            PreEncodeSpec(encId, targetVal, slotTy)
          encId
        }
      )

    def getOrCreateRawLoadEncId(loadId: nir.Local): nir.Local =
      rawEncLoadMap.getOrElseUpdate(loadId, fresh())

    fastClusters.foreach { rec =>
      val clusterCopyRoot = buildCopyAliasResolver(rec.insts)
      val clusterDefinedIds = mutable.Set.empty[nir.Local]
      rec.insts.foreach {
        case nir.Inst.Label(_, params) => params.foreach(p => clusterDefinedIds += p.id)
        case nir.Inst.Let(id, _, _)    => clusterDefinedIds += id
        case _                         => ()
      }
      val clusterDefinedSet = clusterDefinedIds.toSet
      val affineExprOpt: Option[nir.Val => Option[AffineIndexExpr]] =
        rec.fastIdxParamOpt.map(fIdx =>
          buildAffineIndexExprMap(
            rec.insts,
            clusterCopyRoot,
            fIdx,
            clusterDefinedSet,
            Map.empty
          )
        )
      val loadMeta = mutable.Map.empty[nir.Local, FastRefLoadMeta]
      var hasNonConstHeapRefStore = false
      var hasNonIntrinsicCall = false

      def isRceVerifiedAccess(arrVal: nir.Val, idxVal: nir.Val): Boolean =
        if (rec.rceArrayOffsetRanges.isEmpty || affineExprOpt.isEmpty) false
        else
          arrVal match {
            case nir.Val.Local(arrId, _) =>
              val canonArrId = clusterCopyRoot(arrId)
              affineExprOpt.get(idxVal).exists { expr =>
                val key = (canonArrId, expr.invBaseOpt.map(_.id))
                rec.rceArrayOffsetRanges.get(key).exists {
                  case (minOff, maxOff) => expr.constOffset >= minOff && expr.constOffset <= maxOff
                }
              }
            case _ => false
          }

      var scanBlkId: nir.Local = rec.fastHeaderId
      rec.insts.foreach {
        case nir.Inst.Label(bid, _) =>
          scanBlkId = bid
        case nir.Inst.Let(id, op, _) =>
          op match {
            case nir.Op.Arrayload(ty, arrVal, idxVal) =>
              if (isRceVerifiedAccess(arrVal, idxVal)) {
                rceLoads += id
              }
              if (HelixBarriers.isHelixReferenceType(ty)) {
                val notStack = !isMayStackVal(arrVal)
                val canRaw =
                  notStack &&
                    !helixLowering.hasDebugLocalName(defn, id) &&
                    helixLowering.canDirectCompareCompressedSlot(ty)
                loadMeta(id) = FastRefLoadMeta(
                  defBlockId = scanBlkId,
                  ty = ty,
                  canRawCompressed = canRaw,
                  recordSafeHeapLoad = notStack,
                  knownNonNullAtLoad = helixLowering.isNonNullableRefType(ty)
                )
              }
            case nir.Op.Arraystore(sTy, arrVal, idxVal, storeVal) =>
              if (isRceVerifiedAccess(arrVal, idxVal)) {
                rceStores += id
              }
              if ((HelixBarriers.isHelixReferenceType(sTy) || sTy == nir.Type.Ptr) &&
                  !isMayStackVal(arrVal) &&
                  storeVal != nir.Val.Null &&
                  !storeVal.isInstanceOf[nir.Val.Zero]) {
                hasNonConstHeapRefStore = true
              }
            case nir.Op.Fieldload(ty, objVal, fieldName) if HelixBarriers.isHelixReferenceType(ty) =>
              val notStack = !isMayStackVal(objVal)
              val canRaw =
                notStack &&
                  !helixLowering.hasDebugLocalName(defn, id) &&
                  helixLowering.isDirectCompressedFieldSlot(defnName, objVal, fieldName, ty)
              loadMeta(id) = FastRefLoadMeta(
                defBlockId = scanBlkId,
                ty = ty,
                canRawCompressed = canRaw,
                recordSafeHeapLoad = notStack,
                knownNonNullAtLoad = helixLowering.isDefinitelyNonNullField(fieldName) ||
                  helixLowering.isNonNullableRefType(ty)
              )
            case nir.Op.Fieldstore(sTy, objVal, _, storeVal) =>
              if ((HelixBarriers.isHelixReferenceType(sTy) || sTy == nir.Type.Ptr) &&
                  !isMayStackVal(objVal) &&
                  storeVal != nir.Val.Null &&
                  !storeVal.isInstanceOf[nir.Val.Zero]) {
                hasNonConstHeapRefStore = true
              }
            case nir.Op.Call(_, ptr, _) =>
              val isRoIntrinsic = ptr match {
                case nir.Val.Global(callee: nir.Global.Member, _) =>
                  helixLowering.isReadOnlyIntrinsicForPinElision(callee)
                case _ => false
              }
              if (!isRoIntrinsic) hasNonIntrinsicCall = true
            case _ => ()
          }
        case _ => ()
      }

      // Wave-2 Pillar 2: Preload `cardTableBias` once in `fastSetupL` across safepoint-free,
      // call-free mutating fast clusters (Lean 4 `strip_hoisted_card_table_bias_sound` & `Inv6`).
      if (rec.hasMustNotMarking && rec.fastSetupLOpt.isDefined &&
          hasNonConstHeapRefStore && !hasNonIntrinsicCall) {
        preloadCardBiasBlocks += rec.fastSetupLOpt.get
      }

      if (rec.hasMustNotEvac && rec.fastSetupLOpt.isDefined &&
          (loadMeta.nonEmpty || rec.hasMustNotMarking)) {
        val setupL = rec.fastSetupLOpt.get

        // Pillar 3: Intra-cluster multi-block control-flow confined `GCHelixPinRefReg` elision.
        if (loadMeta.nonEmpty) {
          val forwardDeps =
            mutable.Map.empty[nir.Local, mutable.Set[nir.Local]]
          val escaped = mutable.Set.empty[nir.Local]

          useBlocks.foreach {
            case (id, blks) =>
              if (clusterDefinedIds.contains(id) &&
                  blks.exists(b => !rec.blockIds.contains(b))) {
                escaped += id
              }
          }

          def checkJumpTarget(next: nir.Next): Unit = next match {
            case nir.Next.Label(target, args) =>
              val staysSingleIterInCluster =
                rec.blockIds.contains(target) && target != rec.fastHeaderId
              if (staysSingleIterInCluster) {
                labelParamsMap.get(target).foreach { params =>
                  var i = 0
                  val lim = math.min(args.size, params.size)
                  while (i < lim) {
                    args(i) match {
                      case nir.Val.Local(aid, _) =>
                        forwardDeps
                          .getOrElseUpdate(aid, mutable.Set.empty) += params(i).id
                      case _ => ()
                    }
                    i += 1
                  }
                }
              } else {
                args.foreach {
                  case nir.Val.Local(aid, _) => escaped += aid
                  case _                     => ()
                }
              }
            case other =>
              val escTrav = new nir.Traverse {
                override def onVal(v: nir.Val): Unit = v match {
                  case nir.Val.Local(aid, _) => escaped += aid
                  case _                     => super.onVal(v)
                }
              }
              escTrav.onNext(other)
          }

          rec.insts.foreach {
            case _: nir.Inst.Label            => ()
            case nir.Inst.Let(dstId, op, unw) =>
              if (unw != nir.Next.None) checkJumpTarget(unw)
              op match {
                case nir.Op.Copy(nir.Val.Local(sid, _)) =>
                  forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                case nir.Op.Conv(_, _, nir.Val.Local(sid, _)) =>
                  forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                case nir.Op.As(_, nir.Val.Local(sid, _)) =>
                  forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                case nir.Op.Insert(aggr, value, _) =>
                  aggr match {
                    case nir.Val.Local(sid, _) =>
                      forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                    case _ => ()
                  }
                  value match {
                    case nir.Val.Local(sid, _) =>
                      forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                    case _ => ()
                  }
                case nir.Op.Extract(nir.Val.Local(sid, _), _) =>
                  forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                case nir.Op.Field(nir.Val.Local(sid, _), _) =>
                  forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                case nir.Op.Elem(_, nir.Val.Local(sid, _), _) =>
                  forwardDeps.getOrElseUpdate(sid, mutable.Set.empty) += dstId
                case nir.Op.Varstore(_, nir.Val.Local(sid, _)) =>
                  escaped += sid
                case nir.Op.Store(_, _, nir.Val.Local(sid, _), _, _, _) =>
                  escaped += sid
                case nir.Op.Call(_, ptr, args) =>
                  val isRoIntrinsic = ptr match {
                    case nir.Val.Global(callee: nir.Global.Member, _) =>
                      helixLowering.isReadOnlyIntrinsicForPinElision(callee)
                    case _ => false
                  }
                  if (!isRoIntrinsic) {
                    args.foreach {
                      case nir.Val.Local(aid, _) => escaped += aid
                      case _                     => ()
                    }
                  }
                case _ => ()
              }
            case nir.Inst.Jump(n) =>
              checkJumpTarget(n)
            case nir.Inst.If(_, tN, eN) =>
              checkJumpTarget(tN)
              checkJumpTarget(eN)
            case nir.Inst.Switch(_, dN, cases) =>
              checkJumpTarget(dN)
              cases.foreach {
                case nir.Next.Case(_, cN) => checkJumpTarget(cN)
                case _                    => ()
              }
            case nir.Inst.Ret(v) =>
              v match {
                case nir.Val.Local(aid, _) => escaped += aid
                case _                     => ()
              }
            case nir.Inst.Throw(v, unw) =>
              v match {
                case nir.Val.Local(aid, _) => escaped += aid
                case _                     => ()
              }
              checkJumpTarget(unw)
            case _ => ()
          }

          var prop = true
          while (prop) {
            prop = false
            forwardDeps.foreach {
              case (src, dsts) =>
                if (!escaped.contains(src) && dsts.exists(escaped.contains)) {
                  escaped += src
                  prop = true
                }
            }
          }

          loadMeta.keysIterator.foreach { loadId =>
            if (totalValUses.getOrElse(loadId, 0) > 0 && !escaped.contains(loadId)) {
              iterConfined += loadId
            }
          }
        }

        // Pillar 2 + Wave-2 Pillar 1: Unified Raw 32-Bit Compressed Reference Comparisons,
        // Slot-to-Slot Transfers, and Dominated Cold/Hit-Branch Sunk Compressed Decodes.
        val candCompUses = mutable.Map.empty[nir.Local, Int]
        val candStoreUses = mutable.Map.empty[nir.Local, Int]

        sealed trait PendingRawComp {
          def cmpId: nir.Local
          def comp: nir.Comp
          def blkId: nir.Local
        }
        final case class PendingLoadVsLoad(
            cmpId: nir.Local,
            comp: nir.Comp,
            blkId: nir.Local,
            lid: nir.Local,
            rid: nir.Local
        ) extends PendingRawComp
        final case class PendingLoadVsZero(
            cmpId: nir.Local,
            comp: nir.Comp,
            blkId: nir.Local,
            lid: nir.Local
        ) extends PendingRawComp
        final case class PendingLoadVsInvariant(
            cmpId: nir.Local,
            comp: nir.Comp,
            blkId: nir.Local,
            lid: nir.Local,
            invVal: nir.Val,
            slotTy: nir.Type
        ) extends PendingRawComp

        final case class PendingLoadToSlotStore(
            storeLetId: nir.Local,
            srcLoadId: nir.Local
        )

        val pendingComps = mutable.ArrayBuffer.empty[PendingRawComp]
        val pendingLoadStores = mutable.ArrayBuffer.empty[PendingLoadToSlotStore]

        def normalizeLoopInvariantRef(v: nir.Val): Option[nir.Val] = {
          val norm = v match {
            case nir.Val.Local(oid, oty) =>
              val rOid = clusterCopyRoot(oid)
              if (!clusterDefinedIds.contains(rOid)) nir.Val.Local(rOid, oty)
              else v
            case other => other
          }
          norm match {
            case nir.Val.Null | _: nir.Val.Zero => None
            case nir.Val.Local(oid, _)          =>
              if (!clusterDefinedIds.contains(oid)) Some(norm) else None
            case _: nir.Val.Global | _: nir.Val.String => Some(norm)
            case _                                     => None
          }
        }

        var curCompBlkId: nir.Local = rec.fastHeaderId
        rec.insts.foreach {
          case nir.Inst.Label(bid, _) =>
            curCompBlkId = bid

          case nir.Inst.Let(
                cmpId,
                nir.Op.Comp(comp @ (nir.Comp.Ieq | nir.Comp.Ine), _, lhs, rhs),
                nir.Next.None
              ) if lhs != rhs =>
            (lhs, rhs) match {
              case (nir.Val.Local(lid, _), nir.Val.Local(rid, _))
                  if lid != rid &&
                    loadMeta.contains(lid) &&
                    loadMeta.contains(rid) =>
                if (iterConfined.contains(lid))
                  candCompUses(lid) = candCompUses.getOrElse(lid, 0) + 1
                if (iterConfined.contains(rid))
                  candCompUses(rid) = candCompUses.getOrElse(rid, 0) + 1
                if (loadMeta(lid).canRawCompressed && loadMeta(rid).canRawCompressed) {
                  pendingComps += PendingLoadVsLoad(cmpId, comp, curCompBlkId, lid, rid)
                }
              case _ =>
                val matchOpt: Option[(nir.Local, nir.Val)] = (lhs, rhs) match {
                  case (nir.Val.Local(lid, _), other) if loadMeta.contains(lid) =>
                    Some((lid, other))
                  case (other, nir.Val.Local(rid, _)) if loadMeta.contains(rid) =>
                    Some((rid, other))
                  case _ =>
                    None
                }
                matchOpt.foreach {
                  case (loadId, otherVal) =>
                    if (iterConfined.contains(loadId)) {
                      candCompUses(loadId) = candCompUses.getOrElse(loadId, 0) + 1
                    }
                    val meta = loadMeta(loadId)
                    if (meta.canRawCompressed) {
                      otherVal match {
                        case nir.Val.Null | _: nir.Val.Zero =>
                          pendingComps += PendingLoadVsZero(cmpId, comp, curCompBlkId, loadId)
                        case _ =>
                          normalizeLoopInvariantRef(otherVal)
                            .filter(v => HelixBarriers.isHelixReferenceType(v.ty))
                            .foreach { invVal =>
                              pendingComps +=
                                PendingLoadVsInvariant(cmpId, comp, curCompBlkId, loadId, invVal, meta.ty)
                            }
                      }
                    }
                }
            }

          case nir.Inst.Let(storeLetId, storeOp, nir.Next.None) if rec.hasMustNotMarking =>
            val eligibleStoreOpt: Option[(nir.Type, nir.Val, Seq[nir.Val])] = storeOp match {
              case nir.Op.Arraystore(sTy, dstArr, idxV, storeVal)
                  if !isMayStackVal(dstArr) &&
                    helixLowering.canDirectCompareCompressedSlot(sTy) =>
                Some((sTy, storeVal, Seq(dstArr, idxV)))
              case nir.Op.Fieldstore(sTy, dstObj, fieldName, storeVal)
                  if !isMayStackVal(dstObj) &&
                    helixLowering.isDirectCompressedFieldSlot(defnName, dstObj, fieldName, sTy) =>
                Some((sTy, storeVal, Seq(dstObj)))
              case _ =>
                None
            }
            eligibleStoreOpt.foreach {
              case (storeTy, storeVal, nonValueOperands) =>
                storeVal match {
                  case nir.Val.Local(srcId, _)
                      if iterConfined.contains(srcId) &&
                        loadMeta(srcId).canRawCompressed &&
                        !nonValueOperands.exists {
                          case nir.Val.Local(oid, _) => oid == srcId
                          case _                     => false
                        } =>
                    candStoreUses(srcId) = candStoreUses.getOrElse(srcId, 0) + 1
                    pendingLoadStores += PendingLoadToSlotStore(storeLetId, srcId)
                  case _ =>
                    normalizeLoopInvariantRef(storeVal).foreach { invVal =>
                      val encId = getOrCreatePreEncode(setupL, invVal, storeTy)
                      rawStoreMap(storeLetId) = encId
                    }
                }
            }

          case _ => ()
        }

        // Mark `eqOnly` for loads whose EVERY syntactic use in `allInsts` is an `Ieq`/`Ine` comparison.
        candCompUses.foreach {
          case (lid, cUses) =>
            if (cUses > 0 && cUses == totalValUses.getOrElse(lid, 0)) {
              eqOnly += lid
            }
        }

        // Precompute per-load syntactic occurrences inside `defBlockId`'s `Let` instructions
        // and check that zero `Op.Call` instructions occur after `Let(lid, ...)` in `defBlockId`.
        val letUsesInDefBlkMap = mutable.Map.empty[nir.Local, Int]
        val noCallAfterDefMap = mutable.Map.empty[nir.Local, Boolean]
        loadMeta.foreach {
          case (lid, meta) if meta.canRawCompressed =>
            blockInstsMap.get(meta.defBlockId).foreach { bInsts =>
              var seenDef = false
              var hasCallAfter = false
              var letUses = 0
              val letCounter = new nir.Traverse {
                override def onVal(v: nir.Val): Unit = v match {
                  case nir.Val.Local(uid, _) if uid == lid => letUses += 1
                  case _                                   => super.onVal(v)
                }
              }
              bInsts.foreach {
                case letI @ nir.Inst.Let(id, op, _) =>
                  if (id == lid) seenDef = true
                  else {
                    letCounter.onInst(letI)
                    if (seenDef && op.isInstanceOf[nir.Op.Call]) {
                      hasCallAfter = true
                    }
                  }
                case _ => ()
              }
              letUsesInDefBlkMap(lid) = letUses
              noCallAfterDefMap(lid) = seenDef && !hasCallAfter
            }
          case _ => ()
        }

        // Determine whether `lid` qualifies for Wave-2 Pillar 1 Sunk Hit-Branch Decode
        // given the current active comparison set (`Lean 4 lazy_sunk_compressed_decode_sound`
        // and `sunk_nonnull_decode_on_nonzero_or_nonnull_target_sound`).
        def computeSunkDecodeEdge(
            lid: nir.Local,
            curComps: IndexedSeq[PendingRawComp],
            curStores: IndexedSeq[PendingLoadToSlotStore]
        ): Option[(nir.Local, Boolean, Boolean)] = {
          val metaOpt = loadMeta.get(lid)
          if (metaOpt.isEmpty || !metaOpt.get.canRawCompressed) return None
          val meta = metaOpt.get
          val defBlkId = meta.defBlockId
          if (!rec.blockIds.contains(defBlkId)) return None
          if (!noCallAfterDefMap.getOrElse(lid, false)) return None
          if (curStores.exists(_.srcLoadId == lid)) return None

          var activeCompInDefBlk = 0
          var activeCompElsewhere = false
          curComps.foreach { c =>
            val mentions = c match {
              case PendingLoadVsLoad(_, _, _, l, r)         => (if (l == lid) 1 else 0) + (if (r == lid) 1 else 0)
              case PendingLoadVsZero(_, _, _, l)            => if (l == lid) 1 else 0
              case PendingLoadVsInvariant(_, _, _, l, _, _) => if (l == lid) 1 else 0
            }
            if (mentions > 0) {
              if (c.blkId == defBlkId) activeCompInDefBlk += mentions
              else activeCompElsewhere = true
            }
          }
          if (activeCompElsewhere || activeCompInDefBlk <= 0) return None
          if (activeCompInDefBlk != letUsesInDefBlkMap.getOrElse(lid, -1)) return None

          val bInstsOpt = blockInstsMap.get(defBlkId)
          if (bInstsOpt.isEmpty || bInstsOpt.get.isEmpty) return None
          val (ifCondId, thenNext, elseNext) = bInstsOpt.get.last match {
            case nir.Inst.If(
                  nir.Val.Local(cid, _),
                  tN: nir.Next.Label,
                  eN: nir.Next.Label
                ) if cid != lid =>
              (cid, tN, eN)
            case _ =>
              return None
          }
          if (thenNext.id == defBlkId || elseNext.id == defBlkId || thenNext.id == elseNext.id) {
            return None
          }

          def mentionsLid(args: Seq[nir.Val]): Boolean =
            args.exists {
              case nir.Val.Local(aid, _) => aid == lid
              case _                     => false
            }

          val inThenArgs = mentionsLid(thenNext.args)
          val inElseArgs = mentionsLid(elseNext.args)
          val otherUseBlocks =
            useBlocks.getOrElse(lid, mutable.Set.empty).toSet - defBlkId
          val reachThen = reachWithoutEntering(thenNext.id, stopBlk = defBlkId)
          val reachElse = reachWithoutEntering(elseNext.id, stopBlk = defBlkId)

          if (!otherUseBlocks.forall(ub => reachThen.contains(ub) || reachElse.contains(ub))) {
            return None
          }

          val deadOnThen = !inThenArgs && otherUseBlocks.forall(ub => !reachThen.contains(ub))
          val deadOnElse = !inElseArgs && otherUseBlocks.forall(ub => !reachElse.contains(ub))

          val hitIsThenOpt: Option[Boolean] =
            if (!deadOnThen && deadOnElse) Some(true)
            else if (deadOnThen && !deadOnElse) Some(false)
            else None

          val localLetOpsInDefBlk = mutable.Map.empty[nir.Local, nir.Op]
          bInstsOpt.get.foreach {
            case nir.Inst.Let(id, op, _) => localLetOpsInDefBlk(id) = op
            case _                       => ()
          }
          var rootCondId = ifCondId
          var condInverted = false
          val maxUnwrapSteps = localLetOpsInDefBlk.size
          var unwrapSteps = 0
          var unwrapping = true
          while (unwrapping && unwrapSteps <= maxUnwrapSteps) {
            unwrapSteps += 1
            localLetOpsInDefBlk.get(rootCondId) match {
              case Some(nir.Op.Copy(nir.Val.Local(inner, _))) =>
                rootCondId = inner
              case Some(
                    nir.Op.Bin(
                      nir.Bin.Xor,
                      nir.Type.Bool,
                      nir.Val.Local(inner, _),
                      nir.Val.Bool(b)
                    )
                  ) =>
                rootCondId = inner
                if (b) condInverted = !condInverted
              case Some(
                    nir.Op.Bin(
                      nir.Bin.Xor,
                      nir.Type.Bool,
                      nir.Val.Bool(b),
                      nir.Val.Local(inner, _)
                    )
                  ) =>
                rootCondId = inner
                if (b) condInverted = !condInverted
              case Some(
                    nir.Op.Comp(
                      nir.Comp.Ieq,
                      nir.Type.Bool,
                      nir.Val.Local(inner, _),
                      nir.Val.Bool(b)
                    )
                  ) =>
                rootCondId = inner
                if (!b) condInverted = !condInverted
              case Some(
                    nir.Op.Comp(
                      nir.Comp.Ine,
                      nir.Type.Bool,
                      nir.Val.Local(inner, _),
                      nir.Val.Bool(b)
                    )
                  ) =>
                rootCondId = inner
                if (b) condInverted = !condInverted
              case _ =>
                unwrapping = false
            }
          }

          hitIsThenOpt.map { hitIsThen =>
            val effectiveHitIsThen = if (condInverted) !hitIsThen else hitIsThen
            // Lean 4 `sunk_nonnull_decode_on_nonzero_or_nonnull_target_sound` & Counterexample 8a:
            // `knownNonNull = true` holds on the non-zero edge of `PendingLoadVsZero`, OR on the
            // equal edge of `PendingLoadVsInvariant` ONLY when `invVal` is statically non-null!
            val provenNonNullByBranch = curComps.exists {
              case PendingLoadVsZero(cid, comp, _, l) if cid == rootCondId && l == lid =>
                (comp == nir.Comp.Ine && effectiveHitIsThen) ||
                  (comp == nir.Comp.Ieq && !effectiveHitIsThen)
              case PendingLoadVsInvariant(cid, comp, _, l, invVal, _) if cid == rootCondId && l == lid =>
                val isEqEdge =
                  (comp == nir.Comp.Ieq && effectiveHitIsThen) ||
                    (comp == nir.Comp.Ine && !effectiveHitIsThen)
                val invStaticallyNonNull = invVal match {
                  case _: nir.Val.String | _: nir.Val.Global => true
                  case _                                     => helixLowering.isNonNullableRefType(invVal.ty)
                }
                isEqEdge && invStaticallyNonNull
              case _ => false
            }
            (defBlkId, hitIsThen, meta.knownNonNullAtLoad || provenNonNullByBranch)
          }
        }

        val accountedRawUses = mutable.Map.empty[nir.Local, Int]
        def rebuildAccounted(
            comps: IndexedSeq[PendingRawComp],
            stores: IndexedSeq[PendingLoadToSlotStore]
        ): Unit = {
          accountedRawUses.clear()
          comps.foreach {
            case PendingLoadVsLoad(_, _, _, l, r) =>
              accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
              accountedRawUses(r) = accountedRawUses.getOrElse(r, 0) + 1
            case PendingLoadVsZero(_, _, _, l) =>
              accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
            case PendingLoadVsInvariant(_, _, _, l, _, _) =>
              accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
          }
          stores.foreach { ps =>
            accountedRawUses(ps.srcLoadId) = accountedRawUses.getOrElse(ps.srcLoadId, 0) + 1
          }
        }

        def canEmitPureRaw32(lid: nir.Local): Boolean = {
          val acc = accountedRawUses.getOrElse(lid, 0)
          acc > 0 && iterConfined.contains(lid) && acc == totalValUses.getOrElse(lid, 0)
        }

        var activeComps = pendingComps.toIndexedSeq
        var activeStores = pendingLoadStores.toIndexedSeq
        rebuildAccounted(activeComps, activeStores)

        val sunkChoiceByLoad = mutable.Map.empty[nir.Local, (nir.Local, Boolean, Boolean)]
        var pruning = true
        while (pruning) {
          pruning = false
          sunkChoiceByLoad.clear()
          val validRawSet = mutable.Set.empty[nir.Local]
          accountedRawUses.keysIterator.foreach { lid =>
            if (canEmitPureRaw32(lid)) {
              validRawSet += lid
            } else {
              computeSunkDecodeEdge(lid, activeComps, activeStores).foreach { choice =>
                validRawSet += lid
                sunkChoiceByLoad(lid) = choice
              }
            }
          }
          val nextComps = activeComps.filter {
            case PendingLoadVsLoad(_, _, _, l, r) =>
              validRawSet.contains(l) && validRawSet.contains(r)
            case PendingLoadVsZero(_, _, _, l) =>
              validRawSet.contains(l)
            case PendingLoadVsInvariant(_, _, _, l, _, _) =>
              validRawSet.contains(l)
          }
          val nextStores = activeStores.filter { ps =>
            validRawSet.contains(ps.srcLoadId) && !sunkChoiceByLoad.contains(ps.srcLoadId)
          }
          if (nextComps.size != activeComps.size || nextStores.size != activeStores.size) {
            pruning = true
            activeComps = nextComps
            activeStores = nextStores
            rebuildAccounted(activeComps, activeStores)
          }
        }

        activeComps.foreach {
          case PendingLoadVsLoad(cmpId, comp, _, l, r) =>
            getOrCreateRawLoadEncId(l)
            getOrCreateRawLoadEncId(r)
            preEncComps(cmpId) = PreEncodedCompSpec(comp, l, r, rhsIsFastLoad = true)
          case PendingLoadVsZero(cmpId, comp, _, l) =>
            getOrCreateRawLoadEncId(l)
            preEncComps(cmpId) = PreEncodedCompSpec(comp, l, nir.Local(0), rhsIsZeroConst = true)
          case PendingLoadVsInvariant(cmpId, comp, _, l, invVal, slotTy) =>
            getOrCreateRawLoadEncId(l)
            val encId = getOrCreatePreEncode(setupL, invVal, slotTy)
            preEncComps(cmpId) = PreEncodedCompSpec(comp, l, encId)
        }
        activeStores.foreach { ps =>
          val rawEncId = getOrCreateRawLoadEncId(ps.srcLoadId)
          rawStoreMap(ps.storeLetId) = rawEncId
        }
        sunkChoiceByLoad.foreach {
          case (lid, (defBlkId, hitIsThen, knownNonNull)) =>
            val meta = loadMeta(lid)
            val rawEncId = getOrCreateRawLoadEncId(lid)
            val edgeKey = (defBlkId, hitIsThen)
            edgeClusterHeader(edgeKey) = rec.fastHeaderId
            sunkDecodesByEdge.getOrElseUpdate(edgeKey, mutable.ArrayBuffer.empty) +=
              SunkDecodeSpec(
                loadId = lid,
                rawEncId = rawEncId,
                slotTy = meta.ty,
                knownNonNull = knownNonNull,
                needsPin = !iterConfined.contains(lid),
                recordSafeHeapLoad = meta.recordSafeHeapLoad
              )
        }
      }
    }

    val extraEvacFastBlocks = mutable.Set.empty[nir.Local]
    val extraMarkingFastBlocks = mutable.Set.empty[nir.Local]
    val extraSuppressBackedges = mutable.Set.empty[(nir.Local, nir.Local)]
    val sunkDecodesByTrampoline = mutable.Map.empty[nir.Local, Seq[SunkDecodeSpec]]

    val finalInsts: Seq[nir.Inst] =
      if (sunkDecodesByEdge.isEmpty) {
        allInsts
      } else {
        val patched = mutable.ArrayBuffer.empty[nir.Inst]
        var curBidOpt: Option[nir.Local] = None
        allInsts.foreach {
          case lbl @ nir.Inst.Label(bid, _) =>
            curBidOpt = Some(bid)
            patched += lbl
          case ifInst @ nir.Inst.If(cond, thenN: nir.Next.Label, elseN: nir.Next.Label)
              if curBidOpt.exists(bid =>
                sunkDecodesByEdge.contains((bid, true)) ||
                  sunkDecodesByEdge.contains((bid, false))
              ) =>
            val bid = curBidOpt.get
            val isMarkingBlk = existingMustNotMarkingBlocks.contains(bid)
            var newThen: nir.Next.Label = thenN
            var newElse: nir.Next.Label = elseN
            val trampolinesToAppend = mutable.ArrayBuffer.empty[(nir.Local, nir.Next.Label)]

            sunkDecodesByEdge.get((bid, true)).foreach { specs =>
              val trampL = fresh()
              extraEvacFastBlocks += trampL
              if (isMarkingBlk) extraMarkingFastBlocks += trampL
              if (edgeClusterHeader.get((bid, true)).contains(thenN.id)) {
                extraSuppressBackedges += ((trampL, thenN.id))
              }
              sunkDecodesByTrampoline(trampL) = specs.toSeq
              newThen = nir.Next.Label(trampL, Nil)
              trampolinesToAppend += ((trampL, thenN))
            }
            sunkDecodesByEdge.get((bid, false)).foreach { specs =>
              val trampL = fresh()
              extraEvacFastBlocks += trampL
              if (isMarkingBlk) extraMarkingFastBlocks += trampL
              if (edgeClusterHeader.get((bid, false)).contains(elseN.id)) {
                extraSuppressBackedges += ((trampL, elseN.id))
              }
              sunkDecodesByTrampoline(trampL) = specs.toSeq
              newElse = nir.Next.Label(trampL, Nil)
              trampolinesToAppend += ((trampL, elseN))
            }

            patched += nir.Inst.If(cond, newThen, newElse)(ifInst.pos)
            trampolinesToAppend.foreach {
              case (trampL, origTargetNext) =>
                patched += nir.Inst.Label(trampL, Nil)(ifInst.pos)
                patched += nir.Inst.Jump(origTargetNext)(ifInst.pos)
            }
          case other =>
            patched += other
        }
        patched.toSeq
      }

    (
      finalInsts,
      extraEvacFastBlocks.toSet,
      extraMarkingFastBlocks.toSet,
      extraSuppressBackedges.toSet,
      rceLoads.toSet,
      rceStores.toSet,
      iterConfined.toSet,
      eqOnly.toSet,
      rawEncLoadMap.toMap,
      rawStoreMap.toMap,
      preEncodes.iterator.map { case (k, v) => k -> v.toSeq }.toMap,
      preEncComps.toMap,
      preloadCardBiasBlocks.toSet,
      sunkDecodesByTrampoline.toMap
    )
  }
}
