// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.nir.ControlFlow.{Block, Graph}

/** Pre-lowering NIR innermost leaf-loop strip-mining, strip range-check elimination (RCE), and `evacActive == 0` barriers-free loop versioning for Helix GC.
 *
 *  Eliminates per-element Loaded Value Barrier (LVB) branches/calls, inline safepoint memory fences, loop-invariant array bounds checks, and redundant 64-bit
 *  compressed-reference decodes inside hot leaf loops so LLVM can auto-vectorize (`LoopVectorize` SIMD) and unroll reference-array and object-graph scans while
 *  preserving exact Java/Scala exception semantics, bounded Time-To-Safepoint (TTSP), and full `HelixBarrierVerifier` (`V1`..`V6`) invariants.
 */
private[scalanative] object HelixLoopVersioning {

  final val CountedStripElements = 1024L
  final val UncountedStripIters = 256
  private final val MaxMethodInsts = 4096
  private final val MaxLoopBlocks = 8
  private final val MaxLoopInsts = 80
  private final val MaxLoopsPerMethod = 8
  private final val MaxRceArraysPerLoop = 4

  final case class PreEncodeSpec(
      encodedId: nir.Local,
      targetVal: nir.Val,
      slotTy: nir.Type
  )

  final case class PreEncodedCompSpec(
      comp: nir.Comp,
      fastLoadId: nir.Local,
      encodedId: nir.Local,
      rhsIsFastLoad: Boolean = false
  )

  final case class Result(
      insts: Seq[nir.Inst],
      rewrote: Boolean,
      evacGateBlocks: Set[nir.Local],
      mustNotEvacFastBlocks: Set[nir.Local],
      suppressYieldBackedges: Set[(nir.Local, nir.Local)],
      fastRceArrayLoads: Set[nir.Local],
      iterationConfinedFastRefLoads: Set[nir.Local],
      fastEqOnlyRefLoads: Set[nir.Local],
      fastCompressedRawEncLoads: Set[nir.Local],
      fastSetupPreEncodes: Map[nir.Local, Seq[PreEncodeSpec]],
      fastPreEncodedComparisons: Map[nir.Local, PreEncodedCompSpec]
  )

  object Result {
    def unchanged(insts: Seq[nir.Inst]): Result =
      Result(
        insts = insts,
        rewrote = false,
        evacGateBlocks = Set.empty,
        mustNotEvacFastBlocks = Set.empty,
        suppressYieldBackedges = Set.empty,
        fastRceArrayLoads = Set.empty,
        iterationConfinedFastRefLoads = Set.empty,
        fastEqOnlyRefLoads = Set.empty,
        fastCompressedRawEncLoads = Set.empty,
        fastSetupPreEncodes = Map.empty,
        fastPreEncodedComparisons = Map.empty
      )
  }

  private final case class CountedLoopSpec(
      idxParamPos: Int,
      idxParam: nir.Val.Local,
      boundVal: nir.Val,
      headerCopyPrefix: Seq[nir.Inst.Let],
      condLetId: nir.Local,
      bodyNext: nir.Next.Label,
      exitNext: nir.Next.Label,
      rceArrays: Seq[nir.Val.Local]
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
      countedOpt: Option[CountedLoopSpec]
  )

  private final case class FastClusterRecord(
      blockIds: Set[nir.Local],
      fastSetupLOpt: Option[nir.Local],
      hasMustNotEvac: Boolean,
      fastIdxParamOpt: Option[nir.Local],
      rceArrayIds: Set[nir.Local],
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
                      if (!isAllowedPureLoopOp(op, helixLowering)) {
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
                  val shouldRewrite =
                    if (hasLvbLoad) true
                    else hasYieldPoints && countedOpt.isDefined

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
    val mustNotEvacFastBlocks = mutable.Set.empty[nir.Local]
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

      def emitEvacGateBranch(
          buf: nir.InstructionBuilder,
          blockId: nir.Local,
          slowNext: nir.Next.Label,
          fastNext: nir.Next.Label
      ): Unit = {
        evacGateBlocks += blockId
        buf.branch(nir.Val.True, slowNext, fastNext)
      }

      // Emits non-throwing RCE guards (`0 <= curIdx` and `arr != null && endBound <= arr.length`)
      // branching to `slowFallbackNext` if any check fails, and ending in a clean `fastLaunchL`
      // block (used for `fastSetupPreEncodes`) that jumps to `fastEntryNext`.
      def emitRceGuardsAndLaunch(
          buf: nir.InstructionBuilder,
          rceArrays: Seq[nir.Val.Local],
          curIdx: nir.Val,
          endBound: nir.Val,
          markMustNotEvac: Boolean,
          slowFallbackNext: nir.Next.Label,
          fastEntryNext: nir.Next.Label
      ): nir.Local = {
        val fastLaunchL = fresh()
        if (markMustNotEvac) mustNotEvacFastBlocks += fastLaunchL

        if (rceArrays.nonEmpty) {
          val okLo = buf.comp(
            nir.Comp.Sge,
            nir.Type.Int,
            curIdx,
            nir.Val.Int(0),
            nir.Next.None
          )
          val okNonEmpty = buf.comp(
            nir.Comp.Ult,
            nir.Type.Int,
            curIdx,
            endBound,
            nir.Next.None
          )
          val okStart =
            buf.bin(nir.Bin.And, nir.Type.Bool, okLo, okNonEmpty, nir.Next.None)
          val firstArrL = fresh()
          if (markMustNotEvac) mustNotEvacFastBlocks += firstArrL
          buf.branch(okStart, nir.Next.Label(firstArrL, Nil), slowFallbackNext)
          buf.label(firstArrL, Nil)

          var aIdx = 0
          while (aIdx < rceArrays.size) {
            val arrLocal = rceArrays(aIdx)
            val lenCheckL = fresh()
            val passNextL =
              if (aIdx + 1 < rceArrays.size) fresh() else fastLaunchL
            if (markMustNotEvac) {
              mustNotEvacFastBlocks += lenCheckL
              mustNotEvacFastBlocks += passNextL
            }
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
            val okHi = buf.comp(
              nir.Comp.Sle,
              nir.Type.Int,
              endBound,
              arrLen,
              nir.Next.None
            )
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

      if (plan.countedOpt.isDefined && (hasYieldPoints || plan.hasLvbLoad || plan.countedOpt.get.rceArrays.nonEmpty)) {
        val spec = plan.countedOpt.get
        if (hasYieldPoints) {
          // -------------------------------------------------------------------
          // Modes 1 & 3a: Multithreaded Counted Strip-Mined Loop (1024 elems/strip)
          // With non-throwing Strip RCE + optional `evacActive == 0` versioning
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

          val needSlowClone = plan.hasLvbLoad || spec.rceArrays.nonEmpty

          if (!needSlowClone) {
            // Pure Mode 1 with no RCE arrays: in-place strip-mining without slow clone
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
              blockIds = plan.bodyIds,
              fastSetupLOpt = None,
              hasMustNotEvac = false,
              fastIdxParamOpt = Some(lMap(spec.idxParam.id).id),
              rceArrayIds = Set.empty,
              insts = bodyInsts
            )

            val refillParams = hParams.map(p => nir.Val.Local(fresh(), p.ty))
            buf.label(stripRefillL, refillParams)
            buf.jump(nir.Next.Label(outerHeaderL, refillParams))

            emitExitMergeBlock(buf)
          } else {
            // Mode 1+RCE or Mode 3a (LVB + RCE): 2-way fast/slow with 1024-elem strips
            val (fastBMap, fastLMap) =
              freshSubstForLoop(keepOrigBlockIds = false, keepNonLiveOutLets = false)
            val (slowBMap, slowLMap) = freshSubstForLoop(
              keepOrigBlockIds = true,
              keepNonLiveOutLets = !hasExitMerge
            )
            val fastHeaderId = fastBMap(plan.header.id)
            if (plan.hasLvbLoad) {
              mustNotEvacFastBlocks += fastCalcL
              fastBMap.values.foreach(mustNotEvacFastBlocks += _)
            }
            plan.backPreds.foreach { bp =>
              suppressYieldBackedges += ((fastBMap(bp), fastHeaderId))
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
              nir.Next.Label(gateL, Nil),
              routeToExit(spec.exitNext.id, outerExitArgs, id => outerByOrig(id))
            )

            buf.label(gateL, Nil)
            if (plan.hasLvbLoad) {
              emitEvacGateBranch(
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
              markMustNotEvac = plan.hasLvbLoad,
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
              blockIds = fastBMap.values.toSet,
              fastSetupLOpt = if (plan.hasLvbLoad) Some(fastLaunchL) else None,
              hasMustNotEvac = plan.hasLvbLoad,
              fastIdxParamOpt = Some(fastLMap(spec.idxParam.id).id),
              rceArrayIds = spec.rceArrays.map(_.id).toSet,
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
          // Mode 2 (Counted ST): Single-Threaded 2-Way Barriers-Free + RCE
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

          if (plan.hasLvbLoad) {
            fastBMap.values.foreach(mustNotEvacFastBlocks += _)
          }

          buf.label(preheaderL, entryParams)
          val initIdx = entryParams(spec.idxParamPos)
          val hasMore =
            buf.comp(nir.Comp.Slt, nir.Type.Int, initIdx, spec.boundVal, nir.Next.None)
          val initExitArgs = spec.exitNext.args.map {
            case nir.Val.Local(id, _) if entryByOrig.contains(id) => entryByOrig(id)
            case other                                            => other
          }
          buf.branch(
            hasMore,
            nir.Next.Label(gateL, Nil),
            routeToExit(spec.exitNext.id, initExitArgs, id => entryByOrig(id))
          )

          buf.label(gateL, Nil)
          val rceStartL = fresh()
          if (plan.hasLvbLoad) {
            mustNotEvacFastBlocks += rceStartL
            emitEvacGateBranch(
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
            markMustNotEvac = plan.hasLvbLoad,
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
            blockIds = fastBMap.values.toSet,
            fastSetupLOpt = if (plan.hasLvbLoad) Some(fastLaunchL) else None,
            hasMustNotEvac = plan.hasLvbLoad,
            fastIdxParamOpt = Some(fastLMap(spec.idxParam.id).id),
            rceArrayIds = spec.rceArrays.map(_.id).toSet,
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
      } else if (plan.hasLvbLoad && !hasYieldPoints) {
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

        mustNotEvacFastBlocks += fastSetupL
        fastBMap.values.foreach(mustNotEvacFastBlocks += _)

        buf.label(preheaderL, entryParams)
        emitEvacGateBranch(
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
          blockIds = fastBMap.values.toSet,
          fastSetupLOpt = Some(fastSetupL),
          hasMustNotEvac = true,
          fastIdxParamOpt = None,
          rceArrayIds = Set.empty,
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

        mustNotEvacFastBlocks += fastSetupL
        mustNotEvacFastBlocks += fastLatchL
        fastBMap.values.foreach(mustNotEvacFastBlocks += _)
        suppressYieldBackedges += ((fastLatchL, fastHeaderId))

        buf.label(outerHeaderL, outerParams)
        emitEvacGateBranch(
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
          blockIds = fastBMap.values.toSet + fastLatchL,
          fastSetupLOpt = Some(fastSetupL),
          hasMustNotEvac = true,
          fastIdxParamOpt = None,
          rceArrayIds = Set.empty,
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
      iterConfinedLoads,
      fastEqOnlyLoads,
      fastRawEncLoads,
      preEncodeMap,
      preEncodedCompMap
    ) = analyzeFastBlocks(rewrittenInsts, fastClusters.toSeq, fresh, helixLowering)

    Result(
      insts = rewrittenInsts,
      rewrote = true,
      evacGateBlocks = evacGateBlocks.toSet,
      mustNotEvacFastBlocks = mustNotEvacFastBlocks.toSet,
      suppressYieldBackedges = suppressYieldBackedges.toSet,
      fastRceArrayLoads = rceArrayLoads,
      iterationConfinedFastRefLoads = iterConfinedLoads,
      fastEqOnlyRefLoads = fastEqOnlyLoads,
      fastCompressedRawEncLoads = fastRawEncLoads,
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

  private def isAllowedPureLoopOp(
      op: nir.Op,
      helixLowering: HelixLowering
  ): Boolean =
    op match {
      case _: nir.Op.Arrayload | _: nir.Op.Fieldload | _: nir.Op.Arraylength | _: nir.Op.Comp | _: nir.Op.Copy | _: nir.Op.Elem | _: nir.Op.Field |
          _: nir.Op.Extract | _: nir.Op.Insert | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf =>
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

  private def detectCountedIntPlusOne(
      header: Block,
      bodyBlocks: IndexedSeq[Block],
      bodyIds: Set[nir.Local],
      backPreds: Set[Block],
      exitIdSet: Set[nir.Local]
  ): Option[CountedLoopSpec] = {
    // Allow 0 or more leading `Let(_, Op.Copy(_), Next.None)` debug/SSA copies
    // before `[Let(cid, Comp(..., Int, ...)), If(cid, ...)]`.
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

    val extractedOpt: Option[(nir.Local, nir.Val, nir.Next.Label, nir.Next.Label)] =
      (comp, normLhs, normRhs) match {
        case (nir.Comp.Slt, nir.Val.Local(idxId, nir.Type.Int), bVal)
            if bodyIds.contains(thenNext.id) && thenNext.id != header.id && exitIdSet.contains(elseNext.id) =>
          Some((idxId, bVal, thenNext, elseNext))
        case (nir.Comp.Sge, nir.Val.Local(idxId, nir.Type.Int), bVal)
            if exitIdSet.contains(thenNext.id) && bodyIds.contains(elseNext.id) && elseNext.id != header.id =>
          Some((idxId, bVal, elseNext, thenNext))
        case (nir.Comp.Sgt, bVal, nir.Val.Local(idxId, nir.Type.Int))
            if bodyIds.contains(thenNext.id) && thenNext.id != header.id && exitIdSet.contains(elseNext.id) =>
          Some((idxId, bVal, thenNext, elseNext))
        case (nir.Comp.Sle, bVal, nir.Val.Local(idxId, nir.Type.Int))
            if exitIdSet.contains(thenNext.id) && bodyIds.contains(elseNext.id) && elseNext.id != header.id =>
          Some((idxId, bVal, elseNext, thenNext))
        case _ =>
          None
      }
    if (extractedOpt.isEmpty) return None
    val (idxId, boundVal, bodyNext, exitNext) = extractedOpt.get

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

    // Early exits from `bodyBlocks.tail` (such as `indexOf`, `contains`, `exists`,
    // and `Arrays.equals`) jump directly to their external exit target via
    // `onExitEdge`, while `fastHeaderId`'s `inStrip == false` branch routes only
    // completed 1024-element strips (`curIdx == stripEnd`, preserved by
    // `allBackedgesPlusOne` below) to `stripRefillL -> outerHeaderL`.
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

    // Collect loop-invariant arrays indexed by `idxParam` for non-throwing strip RCE.
    val rceArrBuf = mutable.ArrayBuffer.empty[nir.Val.Local]
    val seenArrIds = mutable.Set.empty[nir.Local]
    bodyBlocks.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(
              _,
              nir.Op.Arrayload(_, arrLocal @ nir.Val.Local(arrId, _), nir.Val.Local(iId, nir.Type.Int)),
              nir.Next.None
            )
            if rceArrBuf.size < MaxRceArraysPerLoop &&
              !loopDefinedIds.contains(arrId) &&
              copyRoot(iId) == idxId &&
              seenArrIds.add(arrId) =>
          rceArrBuf += arrLocal
        case _ => ()
      }
    }

    Some(
      CountedLoopSpec(
        idxParamPos = idxPos,
        idxParam = idxParam,
        boundVal = boundVal,
        headerCopyPrefix = prefixCopies.toSeq,
        condLetId = condLetId,
        bodyNext = bodyNext,
        exitNext = exitNext,
        rceArrays = rceArrBuf.toSeq
      )
    )
  }

  private def analyzeFastBlocks(
      allInsts: Seq[nir.Inst],
      fastClusters: Seq[FastClusterRecord],
      fresh: nir.Fresh,
      helixLowering: HelixLowering
  ): (
      Set[nir.Local],
      Set[nir.Local],
      Set[nir.Local],
      Set[nir.Local],
      Map[nir.Local, Seq[PreEncodeSpec]],
      Map[nir.Local, PreEncodedCompSpec]
  ) = {
    if (fastClusters.isEmpty) {
      return (Set.empty, Set.empty, Set.empty, Set.empty, Map.empty, Map.empty)
    }

    val totalValUses = mutable.Map.empty[nir.Local, Int]
    val usedInCfOrOutsideCluster = mutable.Set.empty[nir.Local]
    val useBlocks = mutable.Map.empty[nir.Local, mutable.Set[nir.Local]]

    var curBlkIdOpt: Option[nir.Local] = None
    var inLetOp = false
    val counter = new nir.Traverse {
      override def onVal(v: nir.Val): Unit = v match {
        case nir.Val.Local(id, _) =>
          totalValUses(id) = totalValUses.getOrElse(id, 0) + 1
          if (!inLetOp) {
            usedInCfOrOutsideCluster += id
          } else {
            curBlkIdOpt.foreach { bid =>
              useBlocks.getOrElseUpdate(id, mutable.Set.empty) += bid
            }
          }
        case _ => super.onVal(v)
      }
      override def onInst(inst: nir.Inst): Unit = inst match {
        case nir.Inst.Label(id, _) =>
          curBlkIdOpt = Some(id)
        case nir.Inst.Let(_, op, unw) =>
          inLetOp = true
          onOp(op)
          inLetOp = false
          onNext(unw)
        case other =>
          inLetOp = false
          super.onInst(other)
      }
    }
    allInsts.foreach(counter.onInst)

    val rceLoads = mutable.Set.empty[nir.Local]
    val iterConfined = mutable.Set.empty[nir.Local]
    val eqOnly = mutable.Set.empty[nir.Local]
    val rawEncLoads = mutable.Set.empty[nir.Local]
    val preEncodes =
      mutable.Map.empty[nir.Local, mutable.ArrayBuffer[PreEncodeSpec]]
    val preEncComps = mutable.Map.empty[nir.Local, PreEncodedCompSpec]

    fastClusters.foreach { rec =>
      val clusterCopyRoot = buildCopyAliasResolver(rec.insts)
      val clusterDefinedIds = mutable.Set.empty[nir.Local]
      val loadTypes = mutable.Map.empty[nir.Local, (nir.Type, Boolean)]

      rec.insts.foreach {
        case nir.Inst.Label(_, params) =>
          params.foreach(p => clusterDefinedIds += p.id)
        case nir.Inst.Let(id, op, _) =>
          clusterDefinedIds += id
          op match {
            case nir.Op.Arrayload(ty, arrVal, idxVal) =>
              if (rec.fastIdxParamOpt.isDefined && rec.rceArrayIds.nonEmpty) {
                (arrVal, idxVal) match {
                  case (
                        nir.Val.Local(arrId, _),
                        nir.Val.Local(iId, nir.Type.Int)
                      )
                      if rec.rceArrayIds.contains(clusterCopyRoot(arrId)) &&
                        clusterCopyRoot(iId) == rec.fastIdxParamOpt.get =>
                    rceLoads += id
                  case _ => ()
                }
              }
              if (HelixBarriers.isHelixReferenceType(ty)) {
                loadTypes(id) = (ty, true)
              }
            case nir.Op.Fieldload(ty, _, _) if HelixBarriers.isHelixReferenceType(ty) =>
              loadTypes(id) = (ty, false)
            case _ => ()
          }
        case _ => ()
      }

      if (rec.hasMustNotEvac && rec.fastSetupLOpt.isDefined && loadTypes.nonEmpty) {
        val setupL = rec.fastSetupLOpt.get
        loadTypes.foreach {
          case (loadId, _) =>
            val uBlks = useBlocks.getOrElse(loadId, Set.empty)
            if (uBlks.nonEmpty &&
                !usedInCfOrOutsideCluster.contains(loadId) &&
                uBlks.forall(rec.blockIds.contains)) {
              iterConfined += loadId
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
                    iterConfined.contains(rid) &&
                    totalValUses.getOrElse(lid, 0) == 1 &&
                    totalValUses.getOrElse(rid, 0) == 1 =>
                val (tyL, isArrL) = loadTypes(lid)
                val (tyR, isArrR) = loadTypes(rid)
                eqOnly += lid
                eqOnly += rid
                if (isArrL && isArrR &&
                    helixLowering.canDirectCompareCompressedArrayLoad(tyL) &&
                    helixLowering.canDirectCompareCompressedArrayLoad(tyR)) {
                  rawEncLoads += lid
                  rawEncLoads += rid
                  preEncComps(cmpId) = PreEncodedCompSpec(comp, lid, rid, rhsIsFastLoad = true)
                }
              case _ =>
                val matchOpt: Option[(nir.Local, nir.Val)] = (lhs, rhs) match {
                  case (nir.Val.Local(lid, _), other)
                      if iterConfined.contains(lid) &&
                        totalValUses.getOrElse(lid, 0) == 1 =>
                    Some((lid, other))
                  case (other, nir.Val.Local(rid, _))
                      if iterConfined.contains(rid) &&
                        totalValUses.getOrElse(rid, 0) == 1 =>
                    Some((rid, other))
                  case _ =>
                    None
                }
                matchOpt.foreach {
                  case (loadId, otherVal) =>
                    val (loadTy, isArrLoad) = loadTypes(loadId)
                    eqOnly += loadId
                    val normOther = otherVal match {
                      case nir.Val.Local(oid, oty) =>
                        val rOid = clusterCopyRoot(oid)
                        if (!clusterDefinedIds.contains(rOid))
                          nir.Val.Local(rOid, oty)
                        else otherVal
                      case other => other
                    }
                    val isNonNullLoopInvariant = normOther match {
                      case nir.Val.Null | _: nir.Val.Zero        => false
                      case nir.Val.Local(oid, _)                 => !clusterDefinedIds.contains(oid)
                      case _: nir.Val.Global | _: nir.Val.String => true
                      case _                                     => false
                    }
                    if (isArrLoad &&
                        isNonNullLoopInvariant &&
                        helixLowering.canDirectCompareCompressedArrayLoad(loadTy)) {
                      val encId = fresh()
                      rawEncLoads += loadId
                      preEncodes
                        .getOrElseUpdate(setupL, mutable.ArrayBuffer.empty) +=
                        PreEncodeSpec(encId, normOther, loadTy)
                      preEncComps(cmpId) = PreEncodedCompSpec(comp, loadId, encId)
                    }
                }
            }
          case _ => ()
        }
      }
    }

    (
      rceLoads.toSet,
      iterConfined.toSet,
      eqOnly.toSet,
      rawEncLoads.toSet,
      preEncodes.iterator.map { case (k, v) => k -> v.toSeq }.toMap,
      preEncComps.toMap
    )
  }
}
