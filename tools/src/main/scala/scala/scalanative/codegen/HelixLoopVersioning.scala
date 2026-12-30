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
  private final val MaxLoopBlocks = 8
  private final val MaxLoopInsts = 96
  private final val MaxLoopsPerMethod = 8
  private final val MaxRceArraysPerLoop = 6
  private final val MaxAffineIndexOffset = 1024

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
      fastPreEncodedComparisons: Map[nir.Local, PreEncodedCompSpec]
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
        fastPreEncodedComparisons = Map.empty
      )
  }

  private final case class AffineRceArraySpec(
      arr: nir.Val.Local,
      maxOffset: Int
  )

  private final case class CountedLoopSpec(
      idxParamPos: Int,
      idxParam: nir.Val.Local,
      boundVal: nir.Val,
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
      singleExitParams: Seq[nir.Val.Local],
      liveOutVars: IndexedSeq[nir.Val.Local],
      hasLvbLoad: Boolean,
      needsMarkingZeroGate: Boolean,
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
      rceArrayMaxOffsets: Map[nir.Local, Int],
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
                      if (!isAllowedLoopOp(op, helixLowering)) {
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
                if (liveOutBuf.nonEmpty) {
                  val allExitPredsInLoop = exitBlks.forall { eb =>
                    eb.inEdges.forall { e =>
                      !e.next.isInstanceOf[nir.Next.Unwind] &&
                      bodyIds.contains(e.from.id)
                    }
                  }
                  val exitParamsCompatible =
                    exitBlks.size == 1 || exitBlks.forall(_.params.isEmpty)
                  if (!allExitPredsInLoop ||
                      !exitParamsCompatible ||
                      !liveOutBuf.forall(v => hParamIdSet.contains(v.id))) {
                    valid = false
                  }
                }

                if (valid) {
                  val countedOpt = detectCountedIntPlusOne(
                    header,
                    bodyBlocks,
                    bodyIds,
                    backPreds.toSet,
                    exitIdSet
                  )
                  // Note on mutating uncounted loops: uncounted loops have no pre-strip RCE
                  // fallback (`slowHeader` is only entered from `preheaderL` / `outerHeaderL`
                  // BEFORE a strip begins), so both counted and uncounted mutating loops
                  // satisfy the non-duplication invariant (`Inv5_WriteNonDuplicationExactness`).
                  val _ = hasAnyHeapWriteOrCall
                  val shouldRewrite =
                    if (hasLvbLoad || needsMarkingZeroGate) true
                    else
                      countedOpt.exists(spec => hasYieldPoints || spec.rceArrays.nonEmpty)

                  if (shouldRewrite) {
                    claimedBlocks ++= bodyIds
                    if (liveOutBuf.nonEmpty) claimedBlocks ++= exitIds
                    plans += LoopPlan(
                      header = header,
                      bodyBlocks = bodyBlocks,
                      bodyIds = bodyIds,
                      forwardPreds = forwardPreds.map(_.id).toSet,
                      backPreds = backPreds.map(_.id).toSet,
                      exitIds = exitIds,
                      exitIdSet = exitIdSet,
                      singleExitParams = if (exitBlks.size == 1) exitBlks.head.params else Nil,
                      liveOutVars = liveOutBuf.toIndexedSeq,
                      hasLvbLoad = hasLvbLoad,
                      needsMarkingZeroGate = needsMarkingZeroGate,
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
      val isMultiExitMerge = hasExitMerge && plan.exitIds.size > 1
      val exitMergeLOpt = if (hasExitMerge) Some(fresh()) else None
      val exitTagParamOpt =
        if (isMultiExitMerge) Some(nir.Val.Local(fresh(), nir.Type.Int))
        else None
      val exitIndexById =
        if (isMultiExitMerge) plan.exitIds.zipWithIndex.toMap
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

      def routeToExit(
          targetExitId: nir.Local,
          origExitArgs: Seq[nir.Val],
          paramLookup: nir.Local => nir.Val
      ): nir.Next.Label = exitMergeLOpt match {
        case None =>
          nir.Next.Label(targetExitId, origExitArgs)
        case Some(mergeL) if !isMultiExitMerge =>
          val liveArgs = plan.liveOutVars.map(lv => paramLookup(lv.id))
          nir.Next.Label(mergeL, origExitArgs ++ liveArgs)
        case Some(mergeL) =>
          val tagVal = nir.Val.Int(exitIndexById(targetExitId))
          val liveArgs = plan.liveOutVars.map(lv => paramLookup(lv.id))
          nir.Next.Label(mergeL, tagVal +: liveArgs)
      }

      def emitExitMergeBlock(buf: nir.InstructionBuilder): Unit =
        exitMergeLOpt.foreach { mergeL =>
          if (!isMultiExitMerge) {
            buf.label(mergeL, mergeFreshExitParams ++ plan.liveOutVars)
            buf.jump(nir.Next.Label(plan.exitIds.head, mergeFreshExitParams))
          } else {
            val tagP = exitTagParamOpt.get
            buf.label(mergeL, (tagP +: plan.liveOutVars).toSeq)
            var k = 0
            while (k < plan.exitIds.size - 1) {
              val isK = buf.comp(
                nir.Comp.Ieq,
                nir.Type.Int,
                tagP,
                nir.Val.Int(k),
                nir.Next.None
              )
              val hasNextDispatch = k + 1 < plan.exitIds.size - 1
              val elseTarget =
                if (hasNextDispatch) fresh() else plan.exitIds.last
              buf.branch(
                isK,
                nir.Next.Label(plan.exitIds(k), Nil),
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
          onExitEdge: (nir.Local, Seq[nir.Val], nir.Local => nir.Val) => nir.Next.Label,
          onBackedgeToHeader: Seq[nir.Val] => nir.Next.Label,
          overrideHeaderBody: Option[
            (nir.Transform, nir.Local => nir.Val, nir.Val => nir.Val) => Seq[nir.Inst]
          ] = None
      ): Seq[nir.Inst] = {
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
          val newBlkId = blockIdMap(blk.id)
          val newParams = blk.params.map(p => localMap(p.id))
          out += nir.Inst.Label(newBlkId, newParams)(blk.pos)
          if (blk.id == plan.header.id && overrideHeaderBody.isDefined) {
            out ++= overrideHeaderBody.get(xform, id => localMap(id), mapVal)
          } else {
            rawBlockInsts(blk.id).tail.foreach {
              case letInst @ nir.Inst.Let(id, op, unw) =>
                val newId = localMap.get(id).map(_.id).getOrElse(id)
                out += nir.Inst.Let(newId, xform.onOp(op), xform.onNext(unw))(
                  letInst.pos,
                  letInst.scopeId
                )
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

      def emitStripEndLongSafe(
          buf: nir.InstructionBuilder,
          curIdx: nir.Val,
          boundVal: nir.Val
      ): nir.Val = {
        val idx64 = buf.conv(nir.Conv.Sext, nir.Type.Long, curIdx, nir.Next.None)
        val bound64 =
          buf.conv(nir.Conv.Sext, nir.Type.Long, boundVal, nir.Next.None)
        val diff64 =
          buf.bin(nir.Bin.Isub, nir.Type.Long, bound64, idx64, nir.Next.None)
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
        val end64 =
          buf.bin(nir.Bin.Iadd, nir.Type.Long, idx64, clamped, nir.Next.None)
        buf.conv(nir.Conv.Trunc, nir.Type.Int, end64, nir.Next.None)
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

      // Emits non-throwing RCE guards (`0 <=s curIdx`, `curIdx <s endBound`, and for each array
      // `arr != null && (endBound64 + maxOffset64 <=s arr.length64)`) strictly BEFORE entering
      // `fastHeaderId`, branching to `slowFallbackNext` if any guard fails (zero duplicate writes;
      // 1:1 with Lean 4 `counted_ine_and_affine_strip_rce_bitvec_sound`).
      def emitRceGuardsAndLaunch(
          buf: nir.InstructionBuilder,
          rceArrays: Seq[AffineRceArraySpec],
          curIdx: nir.Val,
          endBound: nir.Val,
          slowFallbackNext: nir.Next.Label,
          fastEntryNext: nir.Next.Label
      ): nir.Local = {
        val fastLaunchL = fresh()
        markFastBlock(fastLaunchL)

        if (rceArrays.nonEmpty) {
          val okLo = buf.comp(
            nir.Comp.Sge,
            nir.Type.Int,
            curIdx,
            nir.Val.Int(0),
            nir.Next.None
          )
          val okNonEmpty = buf.comp(
            nir.Comp.Slt,
            nir.Type.Int,
            curIdx,
            endBound,
            nir.Next.None
          )
          val okStart =
            buf.bin(nir.Bin.And, nir.Type.Bool, okLo, okNonEmpty, nir.Next.None)
          val firstArrL = fresh()
          markFastBlock(firstArrL)
          buf.branch(okStart, nir.Next.Label(firstArrL, Nil), slowFallbackNext)
          buf.label(firstArrL, Nil)

          var aIdx = 0
          while (aIdx < rceArrays.size) {
            val rceSpec = rceArrays(aIdx)
            val arrLocal = rceSpec.arr
            val lenCheckL = fresh()
            val passNextL =
              if (aIdx + 1 < rceArrays.size) fresh() else fastLaunchL
            markFastBlock(lenCheckL)
            markFastBlock(passNextL)
            val nonNull = buf.comp(
              nir.Comp.Ine,
              arrLocal.ty,
              arrLocal,
              nir.Val.Null,
              nir.Next.None
            )
            buf.branch(nonNull, nir.Next.Label(lenCheckL, Nil), slowFallbackNext)

            buf.label(lenCheckL, Nil)
            val arrLen = buf.let(nir.Op.Arraylength(arrLocal), nir.Next.None)
            val okHi =
              if (rceSpec.maxOffset == 0) {
                buf.comp(
                  nir.Comp.Sle,
                  nir.Type.Int,
                  endBound,
                  arrLen,
                  nir.Next.None
                )
              } else {
                // Widened 64-bit signed check prevents `Int.MaxValue + maxOffset` wraparound
                // (Lean 4 `counted_ine_and_affine_strip_rce_bitvec_sound` & Counterexample 7).
                val end64 =
                  buf.conv(nir.Conv.Sext, nir.Type.Long, endBound, nir.Next.None)
                val reqEnd64 = buf.bin(
                  nir.Bin.Iadd,
                  nir.Type.Long,
                  end64,
                  nir.Val.Long(rceSpec.maxOffset.toLong),
                  nir.Next.None
                )
                val len64 =
                  buf.conv(nir.Conv.Sext, nir.Type.Long, arrLen, nir.Next.None)
                buf.comp(
                  nir.Comp.Sle,
                  nir.Type.Long,
                  reqEnd64,
                  len64,
                  nir.Next.None
                )
              }
            buf.branch(okHi, nir.Next.Label(passNextL, Nil), slowFallbackNext)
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

      // Emits outer/preheader index check preserving exact `!=` (`isIneExit`) semantics even if
      // `curIdx > boundVal` on entry (`curIdx == boundVal -> exit`, `curIdx < boundVal -> gateL`,
      // `curIdx > boundVal -> slowFallbackNext`).
      def emitCountedEntryCheck(
          buf: nir.InstructionBuilder,
          spec: CountedLoopSpec,
          curIdx: nir.Val,
          gateNext: nir.Next.Label,
          exitNext: nir.Next.Label,
          slowFallbackNext: nir.Next.Label
      ): Unit = {
        if (!spec.isIneExit) {
          val hasMore =
            buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
          buf.branch(hasMore, gateNext, exitNext)
        } else {
          val ascendCheckL = fresh()
          val isAtBound =
            buf.comp(nir.Comp.Ieq, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
          buf.branch(isAtBound, exitNext, nir.Next.Label(ascendCheckL, Nil))
          buf.label(ascendCheckL, Nil)
          val canAscend =
            buf.comp(nir.Comp.Slt, nir.Type.Int, curIdx, spec.boundVal, nir.Next.None)
          buf.branch(canAscend, gateNext, slowFallbackNext)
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

      if (plan.countedOpt.isDefined &&
          (hasYieldPoints || plan.needsAnyBarrierGate || plan.countedOpt.get.rceArrays.nonEmpty)) {
        val spec = plan.countedOpt.get
        val rceOffsetMap =
          spec.rceArrays.map(a => a.arr.id -> a.maxOffset).toMap
        if (hasYieldPoints) {
          // -------------------------------------------------------------------
          // Modes 1 & 3a: Multithreaded Counted Strip-Mined Loop (1024 elems/strip)
          // With 64-bit Affine Strip RCE + optional `EvacZero` / `EvacAndMarkingZero` gate
          // -------------------------------------------------------------------
          val outerHeaderL = fresh()
          val gateL = fresh()
          val fastCalcL = fresh()
          val stripRefillL = fresh()

          plan.forwardPreds.foreach { fp =>
            forwardRedirect((fp, plan.header.id)) = outerHeaderL
          }

          val outerParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
          val outerByOrig =
            hParams.zip(outerParams).map { case (origP, outP) => origP.id -> outP }.toMap

          val needSlowClone =
            plan.needsAnyBarrierGate || spec.rceArrays.nonEmpty || spec.isIneExit

          if (!needSlowClone) {
            // Pure Mode 1 (`Slt` only, zero RCE arrays, zero barrier gate): in-place strip-mining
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
              routeToExit(spec.exitNext.id, outerExitArgs, id => outerByOrig(id))
            )

            buf.label(fastCalcL, Nil)
            val stripEnd = emitStripEndLongSafe(buf, outerIdx, spec.boundVal)
            buf.jump(nir.Next.Label(plan.header.id, outerParams))

            val bodyInsts = emitClonedLoopBlocks(
              blockIdMap = bMap,
              localMap = lMap,
              onExitEdge = routeToExit,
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
              rceArrayMaxOffsets = Map.empty,
              insts = bodyInsts
            )

            val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
            buf.label(stripRefillL, refillParams)
            buf.jump(nir.Next.Label(outerHeaderL, refillParams))

            emitExitMergeBlock(buf)
          } else {
            // Mode 1+RCE or Mode 3a (Barrier Gate + RCE): 2-way fast/slow with 1024-elem strips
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
              exitNext = routeToExit(spec.exitNext.id, outerExitArgs, id => outerByOrig(id)),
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
            val stripEnd = emitStripEndLongSafe(buf, outerIdx, spec.boundVal)
            val fastLaunchL = emitRceGuardsAndLaunch(
              buf = buf,
              rceArrays = spec.rceArrays,
              curIdx = outerIdx,
              endBound = stripEnd,
              slowFallbackNext = nir.Next.Label(plan.header.id, outerParams),
              fastEntryNext = nir.Next.Label(fastHeaderId, outerParams)
            )

            val fastInsts = emitClonedLoopBlocks(
              blockIdMap = fastBMap,
              localMap = fastLMap,
              onExitEdge = routeToExit,
              onBackedgeToHeader = args => nir.Next.Label(fastHeaderId, args),
              overrideHeaderBody = Some { (xform, lookupParam, mapVal) =>
                val sub = new nir.InstructionBuilder()
                emitHeaderPrefixCopies(sub, spec, xform, fastLMap)
                val curIdx = lookupParam(spec.idxParam.id)
                val stripComp =
                  if (spec.rceArrays.nonEmpty) nir.Comp.Ult else nir.Comp.Slt
                val inStrip =
                  sub.comp(stripComp, nir.Type.Int, curIdx, stripEnd, nir.Next.None)
                val mappedBodyNext = nir.Next.Label(
                  fastBMap.getOrElse(spec.bodyNext.id, spec.bodyNext.id),
                  spec.bodyNext.args.map(mapVal)
                )
                val curFastHArgs =
                  hParams.map(p => lookupParam(p.id)).updated(spec.idxParamPos, stripEnd)
                sub.branch(
                  inStrip,
                  mappedBodyNext,
                  nir.Next.Label(stripRefillL, curFastHArgs)
                )
                sub.toSeq
              }
            )
            fastInsts.foreach(buf += _)
            fastClusters += FastClusterRecord(
              fastHeaderId = fastHeaderId,
              blockIds = fastBMap.values.toSet,
              fastSetupLOpt = if (plan.needsAnyBarrierGate) Some(fastLaunchL) else None,
              hasMustNotEvac = markEvac,
              hasMustNotMarking = markMarking,
              fastIdxParamOpt = Some(fastLMap(spec.idxParam.id).id),
              rceArrayMaxOffsets = rceOffsetMap,
              insts = fastInsts
            )

            val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
            buf.label(stripRefillL, refillParams)
            buf.jump(nir.Next.Label(outerHeaderL, refillParams))

            val slowInsts = emitClonedLoopBlocks(
              blockIdMap = slowBMap,
              localMap = slowLMap,
              onExitEdge = routeToExit,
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
          plan.forwardPreds.foreach { fp =>
            forwardRedirect((fp, plan.header.id)) = preheaderL
          }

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
            exitNext = routeToExit(spec.exitNext.id, initExitArgs, id => entryByOrig(id)),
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
          val fastLaunchL = emitRceGuardsAndLaunch(
            buf = buf,
            rceArrays = spec.rceArrays,
            curIdx = initIdx,
            endBound = spec.boundVal,
            slowFallbackNext = nir.Next.Label(plan.header.id, entryParams),
            fastEntryNext = nir.Next.Label(fastHeaderId, entryParams)
          )

          val fastInsts = emitClonedLoopBlocks(
            blockIdMap = fastBMap,
            localMap = fastLMap,
            onExitEdge = routeToExit,
            onBackedgeToHeader = args => nir.Next.Label(fastHeaderId, args)
          )
          fastInsts.foreach(buf += _)
          fastClusters += FastClusterRecord(
            fastHeaderId = fastHeaderId,
            blockIds = fastBMap.values.toSet,
            fastSetupLOpt = if (plan.needsAnyBarrierGate) Some(fastLaunchL) else None,
            hasMustNotEvac = markEvac,
            hasMustNotMarking = markMarking,
            fastIdxParamOpt = Some(fastLMap(spec.idxParam.id).id),
            rceArrayMaxOffsets = rceOffsetMap,
            insts = fastInsts
          )

          val slowInsts = emitClonedLoopBlocks(
            blockIdMap = slowBMap,
            localMap = slowLMap,
            onExitEdge = routeToExit,
            onBackedgeToHeader = args => nir.Next.Label(plan.header.id, args)
          )
          slowInsts.foreach(buf += _)

          emitExitMergeBlock(buf)
        }
      } else if (plan.needsAnyBarrierGate && !hasYieldPoints) {
        // ---------------------------------------------------------------------
        // Mode 2 (Uncounted ST): Single-Threaded 2-Way Barriers-Free Versioning
        // ---------------------------------------------------------------------
        val preheaderL = fresh()
        val fastSetupL = fresh()
        plan.forwardPreds.foreach { fp =>
          forwardRedirect((fp, plan.header.id)) = preheaderL
        }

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
        emitBarrierGateBranch(
          buf,
          preheaderL,
          nir.Next.Label(plan.header.id, entryParams),
          nir.Next.Label(fastSetupL, Nil)
        )

        buf.label(fastSetupL, Nil)
        buf.jump(nir.Next.Label(fastHeaderId, entryParams))

        val fastInsts = emitClonedLoopBlocks(
          blockIdMap = fastBMap,
          localMap = fastLMap,
          onExitEdge = routeToExit,
          onBackedgeToHeader = args => nir.Next.Label(fastHeaderId, args)
        )
        fastInsts.foreach(buf += _)
        fastClusters += FastClusterRecord(
          fastHeaderId = fastHeaderId,
          blockIds = fastBMap.values.toSet,
          fastSetupLOpt = Some(fastSetupL),
          hasMustNotEvac = markEvac,
          hasMustNotMarking = markMarking,
          fastIdxParamOpt = None,
          rceArrayMaxOffsets = Map.empty,
          insts = fastInsts
        )

        val slowInsts = emitClonedLoopBlocks(
          blockIdMap = slowBMap,
          localMap = slowLMap,
          onExitEdge = routeToExit,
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

        plan.forwardPreds.foreach { fp =>
          forwardRedirect((fp, plan.header.id)) = outerHeaderL
        }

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
        emitBarrierGateBranch(
          buf,
          outerHeaderL,
          nir.Next.Label(plan.header.id, outerParams),
          nir.Next.Label(fastSetupL, Nil)
        )

        buf.label(fastSetupL, Nil)
        buf.jump(
          nir.Next.Label(
            fastHeaderId,
            outerParams :+ nir.Val.Int(UncountedStripIters)
          )
        )

        val rawFastInsts = emitClonedLoopBlocks(
          blockIdMap = fastBMap,
          localMap = fastLMap,
          onExitEdge = routeToExit,
          onBackedgeToHeader = args => nir.Next.Label(fastLatchL, args)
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
          blockIds = fastBMap.values.toSet + fastLatchL,
          fastSetupLOpt = Some(fastSetupL),
          hasMustNotEvac = markEvac,
          hasMustNotMarking = markMarking,
          fastIdxParamOpt = None,
          rceArrayMaxOffsets = Map.empty,
          insts = patchedFastInsts
        )

        val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
        buf.label(stripRefillL, refillParams)
        buf.jump(nir.Next.Label(outerHeaderL, refillParams))

        val slowInsts = emitClonedLoopBlocks(
          blockIdMap = slowBMap,
          localMap = slowLMap,
          onExitEdge = routeToExit,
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
      rceArrayLoads,
      rceArrayStores,
      iterConfinedLoads,
      fastEqOnlyLoads,
      fastRawEncLoads,
      fastRawStores,
      preEncodeMap,
      preEncodedCompMap
    ) = analyzeFastBlocks(
      defn.name,
      rewrittenInsts,
      fastClusters.toSeq,
      fresh,
      helixLowering
    )

    Result(
      insts = rewrittenInsts,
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
      fastPreEncodedComparisons = preEncodedCompMap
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
      helixLowering: HelixLowering
  ): Boolean =
    op match {
      case _: nir.Op.Arrayload | _: nir.Op.Fieldload | _: nir.Op.Arraystore | _: nir.Op.Fieldstore | _: nir.Op.Arraylength | _: nir.Op.Comp | _: nir.Op.Copy |
          _: nir.Op.Elem | _: nir.Op.Field | _: nir.Op.Extract | _: nir.Op.Insert | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf =>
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
        helixLowering.isConstantModule(name)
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

  private def buildAffineIndexOffsetMap(
      insts: Iterable[nir.Inst],
      copyRoot: nir.Local => nir.Local,
      targetIdxRoot: nir.Local
  ): nir.Val => Option[Int] = {
    val offsetByLocal = mutable.Map.empty[nir.Local, Int]
    insts.foreach {
      case nir.Inst.Let(
            id,
            nir.Op.Bin(nir.Bin.Iadd, nir.Type.Int, l, r),
            nir.Next.None
          ) =>
        val offOpt = (l, r) match {
          case (nir.Val.Local(lid, nir.Type.Int), nir.Val.Int(c)) if c >= 0 && c <= MaxAffineIndexOffset && copyRoot(lid) == targetIdxRoot =>
            Some(c)
          case (nir.Val.Int(c), nir.Val.Local(rid, nir.Type.Int)) if c >= 0 && c <= MaxAffineIndexOffset && copyRoot(rid) == targetIdxRoot =>
            Some(c)
          case _ =>
            None
        }
        offOpt.foreach(c => offsetByLocal(id) = c)
      case _ => ()
    }
    (v: nir.Val) =>
      v match {
        case nir.Val.Local(iId, nir.Type.Int) =>
          val r = copyRoot(iId)
          if (r == targetIdxRoot) Some(0)
          else offsetByLocal.get(r).orElse(offsetByLocal.get(iId))
        case _ =>
          None
      }
  }

  private def detectCountedIntPlusOne(
      header: Block,
      bodyBlocks: IndexedSeq[Block],
      bodyIds: Set[nir.Local],
      backPreds: Set[Block],
      exitIdSet: Set[nir.Local]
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

    val copyRoot = buildCopyAliasResolver(bodyBlocks.flatMap(_.insts))
    def resolveVal(v: nir.Val): nir.Val = v match {
      case nir.Val.Local(id, ty) => nir.Val.Local(copyRoot(id), ty)
      case other                 => other
    }

    val normLhs = resolveVal(lhs)
    val normRhs = resolveVal(rhs)

    val extractedOpt: Option[(nir.Local, nir.Val, Boolean, nir.Next.Label, nir.Next.Label)] =
      (comp, normLhs, normRhs) match {
        case (nir.Comp.Slt, nir.Val.Local(idxId, nir.Type.Int), bVal)
            if bodyIds.contains(thenNext.id) && thenNext.id != header.id && exitIdSet.contains(elseNext.id) =>
          Some((idxId, bVal, false, thenNext, elseNext))
        case (nir.Comp.Sge, nir.Val.Local(idxId, nir.Type.Int), bVal)
            if exitIdSet.contains(thenNext.id) && bodyIds.contains(elseNext.id) && elseNext.id != header.id =>
          Some((idxId, bVal, false, elseNext, thenNext))
        case (nir.Comp.Sgt, bVal, nir.Val.Local(idxId, nir.Type.Int))
            if bodyIds.contains(thenNext.id) && thenNext.id != header.id && exitIdSet.contains(elseNext.id) =>
          Some((idxId, bVal, false, thenNext, elseNext))
        case (nir.Comp.Sle, bVal, nir.Val.Local(idxId, nir.Type.Int))
            if exitIdSet.contains(thenNext.id) && bodyIds.contains(elseNext.id) && elseNext.id != header.id =>
          Some((idxId, bVal, false, elseNext, thenNext))
        case (nir.Comp.Ine, nir.Val.Local(idxId, nir.Type.Int), bVal)
            if bodyIds.contains(thenNext.id) && thenNext.id != header.id && exitIdSet.contains(elseNext.id) =>
          Some((idxId, bVal, true, thenNext, elseNext))
        case (nir.Comp.Ine, bVal, nir.Val.Local(idxId, nir.Type.Int))
            if bodyIds.contains(thenNext.id) && thenNext.id != header.id && exitIdSet.contains(elseNext.id) =>
          Some((idxId, bVal, true, thenNext, elseNext))
        case (nir.Comp.Ieq, nir.Val.Local(idxId, nir.Type.Int), bVal)
            if exitIdSet.contains(thenNext.id) && bodyIds.contains(elseNext.id) && elseNext.id != header.id =>
          Some((idxId, bVal, true, elseNext, thenNext))
        case (nir.Comp.Ieq, bVal, nir.Val.Local(idxId, nir.Type.Int))
            if exitIdSet.contains(thenNext.id) && bodyIds.contains(elseNext.id) && elseNext.id != header.id =>
          Some((idxId, bVal, true, elseNext, thenNext))
        case _ =>
          None
      }
    if (extractedOpt.isEmpty) return None
    val (idxId, boundVal, isIneExit, bodyNext, exitNext) = extractedOpt.get

    val idxPos = header.params.indexWhere(_.id == idxId)
    if (idxPos < 0) return None
    val idxParam = header.params(idxPos)

    val loopDefinedIds = mutable.Set.empty[nir.Local]
    bodyBlocks.foreach { b =>
      b.params.foreach(p => loopDefinedIds += p.id)
      b.insts.foreach {
        case nir.Inst.Let(id, _, _) => loopDefinedIds += id
        case _                      => ()
      }
    }
    val boundIsInvariant = boundVal match {
      case _: nir.Val.Int                   => true
      case nir.Val.Local(bId, nir.Type.Int) => !loopDefinedIds.contains(bId)
      case _                                => false
    }
    if (!boundIsInvariant) return None

    val allBodyTerminatorsValid = bodyBlocks.tail.forall { b =>
      b.insts.lastOption.exists {
        case nir.Inst.Jump(_: nir.Next.Label)                     => true
        case nir.Inst.If(_, _: nir.Next.Label, _: nir.Next.Label) => true
        case _                                                    => false
      }
    }
    if (!allBodyTerminatorsValid) return None

    val plusOneRootIds = mutable.Set.empty[nir.Local]
    bodyBlocks.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(
              incId,
              nir.Op.Bin(nir.Bin.Iadd, nir.Type.Int, l, r),
              nir.Next.None
            ) =>
          val isIdxPlusOne = (l, r) match {
            case (nir.Val.Local(lid, _), nir.Val.Int(1)) if copyRoot(lid) == idxId =>
              true
            case (nir.Val.Int(1), nir.Val.Local(rid, _)) if copyRoot(rid) == idxId =>
              true
            case _ =>
              false
          }
          if (isIdxPlusOne) plusOneRootIds += incId
        case _ => ()
      }
    }
    if (plusOneRootIds.isEmpty) return None

    val allBackedgesPlusOne = backPreds.forall { bp =>
      def checkEdgeNext(n: nir.Next): Boolean = n match {
        case nir.Next.Label(target, args) if target == header.id =>
          idxPos < args.size && (args(idxPos) match {
            case nir.Val.Local(aid, nir.Type.Int) =>
              plusOneRootIds.contains(copyRoot(aid))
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
    if (!allBackedgesPlusOne) return None

    // Collect loop-invariant arrays indexed by `idxParam + c` (`0 <= c <= 1024`) across BOTH
    // `Arrayload` and `Arraystore` for pre-strip non-throwing 64-bit widened RCE.
    // When the same array is accessed at multiple distinct offsets in the same loop (e.g.,
    // sliding-window stencil `arr(i) eq arr(i + 1)` with `{0, 1}`), RCE-ing both offsets into
    // one unconditional block triggers LLVM `LoopLoadElimination` to forward `arr(i + 1)` into a
    // loop-carried `FirstOrderRecurrence` scalar phi (`2x shufps` cross-lane vector dependency),
    // regressing LLVM `IndVarSimplify` + `LoopVectorize`'s zero-recurrence dual-`movdqu` SIMD loop.
    // Therefore:
    //   - Single uniform offset `{c}` (`0 <= c <= 1024`): RCE with `maxOffset = c`.
    //   - Multi-offset `{0, c, ...}` containing `0`: RCE only offset `0` (`maxOffset = 0`).
    //   - Multi-offset `{c1, c2, ...}` without `0`: omit straight-line multi-offset RCE.
    val affineOffsetOf =
      buildAffineIndexOffsetMap(bodyBlocks.flatMap(_.insts), copyRoot, idxId)
    val rceOrder = mutable.ArrayBuffer.empty[nir.Val.Local]
    val rceOffsetsById = mutable.Map.empty[nir.Local, mutable.Set[Int]]

    def recordRceAccess(arrVal: nir.Val, idxVal: nir.Val): Unit =
      arrVal match {
        case arrLocal @ nir.Val.Local(arrId, _) if !loopDefinedIds.contains(arrId) =>
          val canonArrId = copyRoot(arrId)
          if (!loopDefinedIds.contains(canonArrId)) {
            affineOffsetOf(idxVal).foreach { off =>
              val canonLocal =
                if (canonArrId == arrId) arrLocal
                else nir.Val.Local(canonArrId, arrLocal.ty)
              rceOffsetsById.get(canonArrId) match {
                case Some(offs) =>
                  offs += off
                case None =>
                  if (rceOrder.size < MaxRceArraysPerLoop) {
                    rceOrder += canonLocal
                    rceOffsetsById(canonArrId) = mutable.Set(off)
                  }
              }
            }
          }
        case _ => ()
      }

    bodyBlocks.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(_, nir.Op.Arrayload(_, arrV, idxV), nir.Next.None) =>
          recordRceAccess(arrV, idxV)
        case nir.Inst.Let(_, nir.Op.Arraystore(_, arrV, idxV, _), nir.Next.None) =>
          recordRceAccess(arrV, idxV)
        case _ => ()
      }
    }

    val rceSpecs = rceOrder.flatMap { a =>
      val offs = rceOffsetsById(a.id)
      if (offs.size == 1) Some(AffineRceArraySpec(a, offs.head))
      else if (offs.contains(0)) Some(AffineRceArraySpec(a, 0))
      else None
    }.toSeq

    Some(
      CountedLoopSpec(
        idxParamPos = idxPos,
        idxParam = idxParam,
        boundVal = boundVal,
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
      ty: nir.Type,
      canRawCompressed: Boolean
  )

  private def analyzeFastBlocks(
      defnName: nir.Global,
      allInsts: Seq[nir.Inst],
      fastClusters: Seq[FastClusterRecord],
      fresh: nir.Fresh,
      helixLowering: HelixLowering
  ): (
      Set[nir.Local],
      Set[nir.Local],
      Set[nir.Local],
      Set[nir.Local],
      Map[nir.Local, nir.Local],
      Map[nir.Local, nir.Local],
      Map[nir.Local, Seq[PreEncodeSpec]],
      Map[nir.Local, PreEncodedCompSpec]
  ) = {
    if (fastClusters.isEmpty) {
      return (
        Set.empty,
        Set.empty,
        Set.empty,
        Set.empty,
        Map.empty,
        Map.empty,
        Map.empty,
        Map.empty
      )
    }

    val mayStackLocals = computeMayBeStackallocLocals(allInsts)
    def isMayStackVal(v: nir.Val): Boolean =
      v.ty == nir.Type.Ptr || (v match {
        case nir.Val.Local(id, _) => mayStackLocals.contains(id)
        case _                    => false
      })

    val labelParamsMap = mutable.Map.empty[nir.Local, Seq[nir.Val.Local]]
    allInsts.foreach {
      case nir.Inst.Label(id, params) => labelParamsMap(id) = params
      case _                          => ()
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
      val affineOffsetOpt: Option[nir.Val => Option[Int]] =
        rec.fastIdxParamOpt.map(fIdx => buildAffineIndexOffsetMap(rec.insts, clusterCopyRoot, fIdx))
      val clusterDefinedIds = mutable.Set.empty[nir.Local]
      val loadMeta = mutable.Map.empty[nir.Local, FastRefLoadMeta]

      def isRceVerifiedAccess(arrVal: nir.Val, idxVal: nir.Val): Boolean =
        if (rec.rceArrayMaxOffsets.isEmpty || affineOffsetOpt.isEmpty) false
        else
          arrVal match {
            case nir.Val.Local(arrId, _) =>
              rec.rceArrayMaxOffsets.get(clusterCopyRoot(arrId)) match {
                case Some(maxOff) =>
                  affineOffsetOpt.get(idxVal).exists(off => off >= 0 && off <= maxOff)
                case None => false
              }
            case _ => false
          }

      rec.insts.foreach {
        case nir.Inst.Label(_, params) =>
          params.foreach(p => clusterDefinedIds += p.id)
        case nir.Inst.Let(id, op, _) =>
          clusterDefinedIds += id
          op match {
            case nir.Op.Arrayload(ty, arrVal, idxVal) =>
              if (isRceVerifiedAccess(arrVal, idxVal)) {
                rceLoads += id
              }
              if (HelixBarriers.isHelixReferenceType(ty)) {
                val canRaw =
                  !isMayStackVal(arrVal) &&
                    helixLowering.canDirectCompareCompressedSlot(ty)
                loadMeta(id) = FastRefLoadMeta(ty, canRaw)
              }
            case nir.Op.Arraystore(_, arrVal, idxVal, _) =>
              if (isRceVerifiedAccess(arrVal, idxVal)) {
                rceStores += id
              }
            case nir.Op.Fieldload(ty, objVal, fieldName) if HelixBarriers.isHelixReferenceType(ty) =>
              val canRaw =
                !isMayStackVal(objVal) &&
                  helixLowering.isDirectCompressedFieldSlot(defnName, objVal, fieldName, ty)
              loadMeta(id) = FastRefLoadMeta(ty, canRaw)
            case _ => ()
          }
        case _ => ()
      }

      if (rec.hasMustNotEvac && rec.fastSetupLOpt.isDefined &&
          (loadMeta.nonEmpty || rec.hasMustNotMarking)) {
        val setupL = rec.fastSetupLOpt.get

        // Pillar 3: Intra-cluster multi-block control-flow confined `GCHelixPinRefReg` elision.
        // A compressed reference load in `rec.blockIds` safely elides `GCHelixPinRefReg` iff
        // its forward SSA + intra-cluster diamond block-parameter closure never escapes
        // `rec.blockIds`, never loops back into `rec.fastHeaderId` (so it cannot reach
        // `stripRefillL -> outerHeaderL` safepoints via loop-carried state), and never enters
        // `Varstore`, raw `Op.Store`, or non-read-only-intrinsic `Op.Call` arguments
        // (Lean 4 `cluster_confined_pin_elision_sound` & Counterexample 6).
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
                case nir.Op.Varstore(_, nir.Val.Local(sid, _)) =>
                  escaped += sid
                case nir.Op.Store(_, _, nir.Val.Local(sid, _), _, _) =>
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

        // Pillar 2: Unified Raw 32-Bit Compressed Reference Comparisons (`Fieldload` & `Arrayload`
        // & `null`) + Raw 32-Bit Compressed Slot-to-Slot Transfers & Loop-Invariant Pre-Encoded Stores.
        val candCompUses = mutable.Map.empty[nir.Local, Int]
        val candStoreUses = mutable.Map.empty[nir.Local, Int]

        sealed trait PendingRawComp
        final case class PendingLoadVsLoad(
            cmpId: nir.Local,
            comp: nir.Comp,
            lid: nir.Local,
            rid: nir.Local
        ) extends PendingRawComp
        final case class PendingLoadVsZero(
            cmpId: nir.Local,
            comp: nir.Comp,
            lid: nir.Local
        ) extends PendingRawComp
        final case class PendingLoadVsInvariant(
            cmpId: nir.Local,
            comp: nir.Comp,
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

        rec.insts.foreach {
          case nir.Inst.Let(
                cmpId,
                nir.Op.Comp(comp @ (nir.Comp.Ieq | nir.Comp.Ine), _, lhs, rhs),
                nir.Next.None
              ) if lhs != rhs =>
            (lhs, rhs) match {
              case (nir.Val.Local(lid, _), nir.Val.Local(rid, _))
                  if lid != rid &&
                    iterConfined.contains(lid) &&
                    iterConfined.contains(rid) =>
                candCompUses(lid) = candCompUses.getOrElse(lid, 0) + 1
                candCompUses(rid) = candCompUses.getOrElse(rid, 0) + 1
                if (loadMeta(lid).canRawCompressed && loadMeta(rid).canRawCompressed) {
                  pendingComps += PendingLoadVsLoad(cmpId, comp, lid, rid)
                }
              case _ =>
                val matchOpt: Option[(nir.Local, nir.Val, Boolean)] = (lhs, rhs) match {
                  case (nir.Val.Local(lid, _), other) if iterConfined.contains(lid) =>
                    Some((lid, other, false))
                  case (other, nir.Val.Local(rid, _)) if iterConfined.contains(rid) =>
                    Some((rid, other, true))
                  case _ =>
                    None
                }
                matchOpt.foreach {
                  case (loadId, otherVal, _) =>
                    candCompUses(loadId) = candCompUses.getOrElse(loadId, 0) + 1
                    val meta = loadMeta(loadId)
                    if (meta.canRawCompressed) {
                      otherVal match {
                        case nir.Val.Null | _: nir.Val.Zero =>
                          pendingComps += PendingLoadVsZero(cmpId, comp, loadId)
                        case _ =>
                          normalizeLoopInvariantRef(otherVal)
                            .filter(v => HelixBarriers.isHelixReferenceType(v.ty))
                            .foreach { invVal =>
                              pendingComps +=
                                PendingLoadVsInvariant(cmpId, comp, loadId, invVal, meta.ty)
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

        // A compressed load `lid` is eligible for zero-decode raw 32-bit `i32` lowering iff
        // 100% of its syntactic occurrences in `allInsts` are rewritten by `pendingComps`
        // and/or `pendingLoadStores`!
        val accountedRawUses = mutable.Map.empty[nir.Local, Int]
        pendingComps.foreach {
          case PendingLoadVsLoad(_, _, l, r) =>
            accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
            accountedRawUses(r) = accountedRawUses.getOrElse(r, 0) + 1
          case PendingLoadVsZero(_, _, l) =>
            accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
          case PendingLoadVsInvariant(_, _, l, _, _) =>
            accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
        }
        pendingLoadStores.foreach { ps =>
          accountedRawUses(ps.srcLoadId) = accountedRawUses.getOrElse(ps.srcLoadId, 0) + 1
        }

        def canEmitPureRaw32(lid: nir.Local): Boolean = {
          val acc = accountedRawUses.getOrElse(lid, 0)
          acc > 0 && acc == totalValUses.getOrElse(lid, 0)
        }

        // Fixed-point pruning: if one side of `PendingLoadVsLoad(l, r)` has another non-raw
        // decoded use, drop `PendingLoadVsLoad(l, r)` so the other side's `accountedRawUses`
        // stays exact too!
        var activeComps = pendingComps.toIndexedSeq
        var activeStores = pendingLoadStores.toIndexedSeq
        var pruning = true
        while (pruning) {
          pruning = false
          val validRawSet = accountedRawUses.keysIterator.filter(canEmitPureRaw32).toSet
          val nextComps = activeComps.filter {
            case PendingLoadVsLoad(_, _, l, r) =>
              validRawSet.contains(l) && validRawSet.contains(r)
            case PendingLoadVsZero(_, _, l) =>
              validRawSet.contains(l)
            case PendingLoadVsInvariant(_, _, l, _, _) =>
              validRawSet.contains(l)
          }
          val nextStores = activeStores.filter(ps => validRawSet.contains(ps.srcLoadId))
          if (nextComps.size != activeComps.size || nextStores.size != activeStores.size) {
            pruning = true
            activeComps = nextComps
            activeStores = nextStores
            accountedRawUses.clear()
            activeComps.foreach {
              case PendingLoadVsLoad(_, _, l, r) =>
                accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
                accountedRawUses(r) = accountedRawUses.getOrElse(r, 0) + 1
              case PendingLoadVsZero(_, _, l) =>
                accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
              case PendingLoadVsInvariant(_, _, l, _, _) =>
                accountedRawUses(l) = accountedRawUses.getOrElse(l, 0) + 1
            }
            activeStores.foreach { ps =>
              accountedRawUses(ps.srcLoadId) = accountedRawUses.getOrElse(ps.srcLoadId, 0) + 1
            }
          }
        }

        activeComps.foreach {
          case PendingLoadVsLoad(cmpId, comp, l, r) =>
            getOrCreateRawLoadEncId(l)
            getOrCreateRawLoadEncId(r)
            preEncComps(cmpId) = PreEncodedCompSpec(comp, l, r, rhsIsFastLoad = true)
          case PendingLoadVsZero(cmpId, comp, l) =>
            getOrCreateRawLoadEncId(l)
            preEncComps(cmpId) = PreEncodedCompSpec(comp, l, nir.Local(0), rhsIsZeroConst = true)
          case PendingLoadVsInvariant(cmpId, comp, l, invVal, slotTy) =>
            getOrCreateRawLoadEncId(l)
            val encId = getOrCreatePreEncode(setupL, invVal, slotTy)
            preEncComps(cmpId) = PreEncodedCompSpec(comp, l, encId)
        }
        activeStores.foreach { ps =>
          val rawEncId = getOrCreateRawLoadEncId(ps.srcLoadId)
          rawStoreMap(ps.storeLetId) = rawEncId
        }
      }
    }

    (
      rceLoads.toSet,
      rceStores.toSet,
      iterConfined.toSet,
      eqOnly.toSet,
      rawEncLoadMap.toMap,
      rawStoreMap.toMap,
      preEncodes.iterator.map { case (k, v) => k -> v.toSeq }.toMap,
      preEncComps.toMap
    )
  }
}
