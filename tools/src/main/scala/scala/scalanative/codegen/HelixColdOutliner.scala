// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scala.scalanative.nir.ControlFlow.{Block, Graph}

/** Pre-lowering single-entry cold-slow-path outliner for Helix GC builds.
 *
 *  Compact guard methods (such as buffer capacity checks and copy-on-write aliasing guards) frequently pair a short straight-line fast path with a large cold
 *  slow path (exception formatting, array growth, or list copying). Under Helix GC lowering, barrier and allocation expansion on the cold tail inflates total
 *  function cost enough to block LLVM from inlining the fast path into callers.
 *
 *  This pass splits qualifying methods into:
 *    - the original method keeping only the acyclic fast path plus a single stub block calling the cold sibling (and eliding its entry yieldpoint, since every
 *      path either returns in O(1) without calls/loops or enters the cold sibling which carries a yieldpoint), and
 *    - a private `NoInline` / `Cold` sibling in the same compilation unit holding the outlined slow path.
 */
private[codegen] object HelixColdOutliner {
  private[codegen] final val ColdNamePrefix = "$helix_cold$"

  private final val MinMethodInsts = 12
  private final val MaxMethodInsts = 320
  private final val MaxFastPathInsts = 32
  private final val MaxFastBlocks = 24
  private final val MinColdInsts = 5
  private final val MinColdWeightedCost = 30
  private final val MaxColdParams = 6

  def isColdOutlinedName(name: nir.Global): Boolean = name match {
    case nir.Global.Member(_, sig) =>
      sig.unmangled match {
        case nir.Sig.Method(id, _, _) => id.startsWith(ColdNamePrefix)
        case _                        => false
      }
    case _ => false
  }

  private def resolveLeafFastMethodTarget(
      recvTy: nir.Type,
      sig: nir.Sig,
      analysis: HelixLoweringAnalysis
  )(implicit meta: Metadata): Option[nir.Global] = recvTy match {
    case nir.Type.Ref(name, exact, _) =>
      meta.analysis.infos.get(name) match {
        case Some(cls: linker.Class) if exact =>
          cls.resolve(sig).filter(analysis.isLeafFastCallee)
        case Some(scope: linker.ScopeInfo) =>
          val ts = scope.targets(sig)
          if (ts.size == 1 && analysis.isLeafFastCallee(ts.head)) Some(ts.head)
          else None
        case _ => None
      }
    case _ => None
  }

  /** True when `defn` is the shrunk fast-path wrapper produced by this pass: an acyclic method whose only calls are to leaf fast helpers (zero-call, zero-loop
   *  O(1) predicates/accessors) and a single call to its own `$helix_cold$` sibling (which unconditionally carries an entry yieldpoint whenever it can loop or
   *  call). Safe to omit the wrapper's own entry yieldpoint without weakening bounded TTSP.
   */
  def isOutlinedFastWrapper(
      defn: nir.Defn.Define,
      analysis: HelixLoweringAnalysis
  )(implicit meta: Metadata): Boolean = {
    if (defn.insts.isEmpty || defn.insts.length > MaxFastPathInsts + 8 ||
        isColdOutlinedName(defn.name) || ExternalThreadEntry.shouldGuard(defn)) {
      return false
    }
    var sawColdCall = false
    val seenLabels = mutable.LongMap.empty[Unit]
    val leafMethodPtrs = mutable.LongMap.empty[Unit]
    val it = defn.insts.iterator
    while (it.hasNext) {
      it.next() match {
        case nir.Inst.Label(id, _) =>
          seenLabels(id.id) = ()
        case nir.Inst.Let(id, op, unwind) =>
          if (unwind ne nir.Next.None) return false
          op match {
            case nir.Op.Method(recv, sig) =>
              if (resolveLeafFastMethodTarget(recv.ty, sig, analysis).isDefined) {
                leafMethodPtrs(id.id) = ()
              } else {
                return false
              }
            case nir.Op.Copy(nir.Val.Local(src, _)) if leafMethodPtrs.contains(src.id) =>
              leafMethodPtrs(id.id) = ()
            case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(src, _)) if leafMethodPtrs.contains(src.id) =>
              leafMethodPtrs(id.id) = ()
            case nir.Op.Call(_, nir.Val.Global(callee, _), _) if isColdOutlinedName(callee) =>
              sawColdCall = true
            case nir.Op.Call(_, nir.Val.Global(callee, _), _) if analysis.isLeafFastCallee(callee) =>
              ()
            case nir.Op.Call(_, nir.Val.Local(fnId, _), _) if leafMethodPtrs.contains(fnId.id) =>
              ()
            case _: nir.Op.Call | _: nir.Op.Classalloc | _: nir.Op.Arrayalloc | _: nir.Op.Box | _: nir.Op.Unbox | _: nir.Op.Module | _: nir.Op.Dynmethod |
                _: nir.Op.Var | _: nir.Op.Stackalloc | _: nir.Op.Lambda =>
              return false
            case _ => ()
          }
        case nir.Inst.Jump(nir.Next.Label(lbl, _)) =>
          if (seenLabels.contains(lbl.id)) return false
        case nir.Inst.If(_, nir.Next.Label(t, _), nir.Next.Label(e, _)) =>
          if (seenLabels.contains(t.id) || seenLabels.contains(e.id)) return false
        case nir.Inst.Switch(_, nir.Next.Label(d, _), cases) =>
          if (seenLabels.contains(d.id)) return false
          val cit = cases.iterator
          while (cit.hasNext) {
            cit.next() match {
              case nir.Next.Case(_, nir.Next.Label(c, _)) if seenLabels.contains(c.id) =>
                return false
              case _ => ()
            }
          }
        case _: nir.Inst.Ret | _: nir.Inst.Unreachable => ()
        case _                                         => return false
      }
    }
    sawColdCall
  }

  def apply(
      defns: Seq[nir.Defn]
  )(implicit meta: Metadata): Seq[nir.Defn] = {
    val analysis = meta.helixLoweringAnalysis
    val existingNames = mutable.HashSet.empty[nir.Global]
    defns.foreach(existingNames += _.name)

    val out = mutable.ArrayBuffer.empty[nir.Defn]
    out.sizeHint(defns.size + (defns.size >> 5))

    defns.foreach {
      case d: nir.Defn.Define =>
        tryOutline(d, analysis, existingNames) match {
          case Some((fastDefn, coldDefn)) =>
            existingNames += coldDefn.name
            out += fastDefn
            out += coldDefn
          case None =>
            out += d
        }
      case other =>
        out += other
    }
    out.toSeq
  }

  private def isSimpleParamType(ty: nir.Type): Boolean = ty match {
    case nir.Type.Bool | nir.Type.Char | nir.Type.Size | nir.Type.Float | nir.Type.Double | nir.Type.Ptr =>
      true
    case _: nir.Type.FixedSizeI => true
    case _: nir.Type.RefKind    =>
      ty != nir.Type.Unit && ty != nir.Type.Nothing && ty != nir.Type.Null
    case _ => false
  }

  private def isFastEligibleOp(op: nir.Op): Boolean = op match {
    case _: nir.Op.Call | _: nir.Op.Classalloc | _: nir.Op.Arrayalloc | _: nir.Op.Box | _: nir.Op.Unbox | _: nir.Op.Module | _: nir.Op.Method |
        _: nir.Op.Dynmethod | _: nir.Op.As | _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Stackalloc | _: nir.Op.Lambda |
        _: nir.Op.Fence | _: nir.Op.Atomic =>
      false
    case _ => true
  }

  private def isFastEligibleBlock(
      b: Block,
      analysis: HelixLoweringAnalysis,
      leafMethodPtrs: mutable.LongMap[Unit]
  )(implicit meta: Metadata): Boolean = {
    if (b.insts.isEmpty) return false
    val it = b.insts.iterator
    while (it.hasNext) {
      it.next() match {
        case nir.Inst.Let(id, op, unwind) =>
          if (unwind ne nir.Next.None) return false
          op match {
            case nir.Op.Method(recv, sig) =>
              if (resolveLeafFastMethodTarget(recv.ty, sig, analysis).isDefined) {
                leafMethodPtrs(id.id) = ()
              } else {
                return false
              }
            case nir.Op.Copy(nir.Val.Local(src, _)) if leafMethodPtrs.contains(src.id) =>
              leafMethodPtrs(id.id) = ()
            case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(src, _)) if leafMethodPtrs.contains(src.id) =>
              leafMethodPtrs(id.id) = ()
            case nir.Op.Call(_, nir.Val.Global(callee, _), _) if analysis.isLeafFastCallee(callee) =>
              ()
            case nir.Op.Call(_, nir.Val.Local(fnId, _), _) if leafMethodPtrs.contains(fnId.id) =>
              ()
            case _ =>
              if (!isFastEligibleOp(op)) return false
          }
        case _: nir.Inst.Ret | _: nir.Inst.Jump | _: nir.Inst.If | _: nir.Inst.Switch => ()
        case _                                                                        => return false
      }
    }
    true
  }

  private def isTrivialRetBlock(b: Block): Boolean =
    !b.isEntry && b.insts.length == 1 && b.insts.head.isInstanceOf[nir.Inst.Ret]

  private def hasForbiddenDefnInst(insts: Seq[nir.Inst]): Boolean = {
    val it = insts.iterator
    while (it.hasNext) {
      it.next() match {
        case nir.Inst.Let(_, op, _) =>
          op match {
            case _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Stackalloc | _: nir.Op.Lambda =>
              return true
            case _ => ()
          }
        case _: nir.Inst.LinktimeCf => return true
        case _                      => ()
      }
    }
    false
  }

  private def coldWeightedCost(blocks: Seq[Block], coldSet: Set[Block]): (Boolean, Boolean, Int) = {
    val seen = mutable.HashSet.empty[Block]
    var heavy = false
    var hasAlloc = false
    var cost = 0
    val bit = blocks.iterator
    while (bit.hasNext) {
      val b = bit.next()
      seen += b
      val iit = b.insts.iterator
      while (iit.hasNext) {
        iit.next() match {
          case nir.Inst.Let(_, op, _) =>
            op match {
              case _: nir.Op.Classalloc | _: nir.Op.Arrayalloc =>
                heavy = true
                hasAlloc = true
                cost += 16
              case _: nir.Op.Box =>
                heavy = true
                cost += 16
              case _: nir.Op.Call | _: nir.Op.Method | _: nir.Op.Dynmethod | _: nir.Op.Module =>
                heavy = true
                cost += 10
              case nir.Op.Fieldload(ty, _, _) =>
                cost += (if (HelixBarriers.isHelixReferenceType(ty)) 6 else 2)
              case nir.Op.Fieldstore(ty, _, _, _) =>
                cost += (if (HelixBarriers.isHelixReferenceType(ty)) 6 else 2)
              case nir.Op.Arrayload(ty, _, _) =>
                cost += (if (HelixBarriers.isHelixReferenceType(ty)) 6 else 2)
              case nir.Op.Arraystore(ty, _, _, _) =>
                cost += (if (HelixBarriers.isHelixReferenceType(ty)) 6 else 2)
              case _ =>
                cost += 1
            }
          case _: nir.Inst.Throw =>
            heavy = true
            cost += 10
          case _: nir.Inst.Unreachable =>
            heavy = true
            cost += 2
          case _ =>
            cost += 1
        }
      }
      val oit = b.outEdges.iterator
      while (oit.hasNext) {
        val dst = oit.next().to
        if (coldSet.contains(dst) && seen.contains(dst)) {
          heavy = true
          cost += 16
        }
      }
    }
    (heavy, hasAlloc, cost)
  }

  private def isAcyclicSubset(entry: Block, subset: Set[Block]): Boolean = {
    // 0 = unvisited, 1 = active on stack, 2 = finished
    val state = mutable.HashMap.empty[Block, Int]
    def dfs(b: Block): Boolean = {
      state(b) = 1
      val it = b.outEdges.iterator
      while (it.hasNext) {
        val dst = it.next().to
        if (subset.contains(dst)) {
          state.getOrElse(dst, 0) match {
            case 1 => return false
            case 0 => if (!dfs(dst)) return false
            case _ => ()
          }
        }
      }
      state(b) = 2
      true
    }
    dfs(entry)
  }

  private def tryOutline(
      d: nir.Defn.Define,
      analysis: HelixLoweringAnalysis,
      existingNames: mutable.HashSet[nir.Global]
  )(implicit meta: Metadata): Option[(nir.Defn.Define, nir.Defn.Define)] = {
    val instLen = d.insts.length
    if (instLen < MinMethodInsts || instLen > MaxMethodInsts ||
        d.attrs.isExtern || d.attrs.isStub || d.attrs.isDyn || d.attrs.isAbstract ||
        d.attrs.opt == nir.Attr.NoOpt ||
        d.attrs.inlineHint == nir.Attr.NoInline ||
        d.attrs.targetFeatures.nonEmpty ||
        d.hasUnwind || d.hasStackalloc ||
        d.ty.ret == nir.Type.Nothing ||
        !(d.name.sig.isMethod || d.name.sig.isDuplicate) ||
        isColdOutlinedName(d.name) ||
        ExternalThreadEntry.shouldGuard(d) ||
        meta.stackAllocatedLambdas.contains(d.name) ||
        analysis.safepointFreeMethods.contains(d.name) ||
        analysis.freshSatbFreeReturnMethods.contains(d.name) ||
        analysis.freshYoungReturnMethods.contains(d.name) ||
        analysis.nonEscapingBoxedPtrRetMethods.contains(d.name) ||
        // It may store to fields that others read once: known by its name
        meta.frozenFields.exists(_.isInitializer(d.name)) ||
        hasForbiddenDefnInst(d.insts) ||
        !d.insts.exists(_.isInstanceOf[nir.Inst.Ret])) {
      return None
    }

    val cfg = Graph(d.insts)
    val leafMethodPtrs = mutable.LongMap.empty[Unit]
    if (cfg.all.size < 3 || !isFastEligibleBlock(cfg.entry, analysis, leafMethodPtrs)) return None

    // Step 1: Forward BFS from entry across fast-eligible blocks.
    val rawFast = mutable.HashSet.empty[Block]
    val queue = mutable.ArrayBuffer.empty[Block]
    rawFast += cfg.entry
    queue += cfg.entry
    var qi = 0
    while (qi < queue.length) {
      val b = queue(qi)
      qi += 1
      b.outEdges.foreach { e =>
        val dst = e.to
        if (!rawFast.contains(dst) && isFastEligibleBlock(dst, analysis, leafMethodPtrs)) {
          rawFast += dst
          queue += dst
        }
      }
    }

    // Step 2: Backwards BFS from fast Ret blocks inside `rawFast` so any
    // fast-eligible pre-cold preparation block (whose every path leads to
    // cold code) is pushed out of F and outlined with the cold tail.
    val canReachFastRet = mutable.HashSet.empty[Block]
    val revQueue = mutable.ArrayBuffer.empty[Block]
    rawFast.foreach { b =>
      if (b.insts.lastOption.exists(_.isInstanceOf[nir.Inst.Ret])) {
        canReachFastRet += b
        revQueue += b
      }
    }
    if (canReachFastRet.isEmpty) return None
    var rqi = 0
    while (rqi < revQueue.length) {
      val b = revQueue(rqi)
      rqi += 1
      b.inEdges.foreach { e =>
        val pred = e.from
        if (rawFast.contains(pred) && !canReachFastRet.contains(pred)) {
          canReachFastRet += pred
          revQueue += pred
        }
      }
    }

    val fastSet: Set[Block] = canReachFastRet.toSet
    if (!fastSet.contains(cfg.entry) || fastSet.size > MaxFastBlocks) return None
    if (!isAcyclicSubset(cfg.entry, fastSet)) return None

    var fastInstCount = 0
    fastSet.foreach(b => fastInstCount += b.insts.size)
    if (fastInstCount > MaxFastPathInsts) return None

    // Step 3: Require a single cold entry target `cEntry` across all edges leaving F.
    val boundaryTargets = mutable.HashSet.empty[Block]
    val boundaryPreds = mutable.HashSet.empty[Block]
    fastSet.foreach { b =>
      b.outEdges.foreach { e =>
        if (!fastSet.contains(e.to)) {
          boundaryTargets += e.to
          boundaryPreds += b
        }
      }
    }
    if (boundaryTargets.size != 1) return None
    val cEntry = boundaryTargets.head

    // Step 4: Collect all blocks reachable from `cEntry` (allowing shared
    // trivial `Ret` merge blocks to be duplicated into the cold sibling).
    val trivialRetBlocks = cfg.all.filter(isTrivialRetBlock).toSet
    val coldReach = mutable.HashSet.empty[Block]
    val sharedTrivialRets = mutable.HashSet.empty[Block]
    val cQueue = mutable.ArrayBuffer.empty[Block]
    coldReach += cEntry
    cQueue += cEntry
    var cqi = 0
    while (cqi < cQueue.length) {
      val b = cQueue(cqi)
      cqi += 1
      val oit = b.outEdges.iterator
      while (oit.hasNext) {
        val dst = oit.next().to
        if (fastSet.contains(dst)) {
          if (trivialRetBlocks.contains(dst)) {
            sharedTrivialRets += dst
          } else {
            // Cold tail re-enters non-trivial fast code: abort outlining.
            return None
          }
        } else if (!coldReach.contains(dst)) {
          coldReach += dst
          cQueue += dst
        }
      }
    }

    val coldAllSet: Set[Block] = coldReach.toSet ++ sharedTrivialRets
    val coldExclusiveOrdered = cfg.all.filter(coldReach.contains)
    var coldExclusiveInsts = 0
    coldExclusiveOrdered.foreach(b => coldExclusiveInsts += b.insts.size)
    if (coldExclusiveInsts < MinColdInsts) return None
    val (heavy, hasColdAlloc, weightedCost) = coldWeightedCost(coldExclusiveOrdered, coldReach.toSet)
    if (!heavy || weightedCost < MinColdWeightedCost) return None

    // Step 5: Compute bitmask dominators within F to verify that every SSA
    // value live into C strictly dominates `cEntry`.
    val fastOrdered = cfg.all.filter(fastSet.contains)
    val fastIdx = mutable.HashMap.empty[Block, Int]
    var fi = 0
    while (fi < fastOrdered.length) {
      fastIdx(fastOrdered(fi)) = fi
      fi += 1
    }
    val entryIdx = fastIdx(cfg.entry)
    val allFastMask = (1L << fastOrdered.length) - 1L
    val dom = Array.fill[Long](fastOrdered.length)(allFastMask)
    dom(entryIdx) = 1L << entryIdx
    var changed = true
    while (changed) {
      changed = false
      var i = 0
      while (i < fastOrdered.length) {
        if (i != entryIdx) {
          val b = fastOrdered(i)
          var predDom = allFastMask
          var hasFastPred = false
          b.inEdges.foreach { e =>
            fastIdx.get(e.from).foreach { pi =>
              predDom &= dom(pi)
              hasFastPred = true
            }
          }
          val nextDom = (1L << i) | (if (hasFastPred) predDom else 0L)
          if (nextDom != dom(i)) {
            dom(i) = nextDom
            changed = true
          }
        }
        i += 1
      }
    }
    var cEntryDomMask = allFastMask
    boundaryPreds.foreach { p =>
      cEntryDomMask &= dom(fastIdx(p))
    }

    // Record defining block index and canonical local Val for every local defined in F.
    val fastDefBlock = mutable.LongMap.empty[Int]
    val fastDefVal = mutable.LongMap.empty[nir.Val.Local]
    fi = 0
    while (fi < fastOrdered.length) {
      val b = fastOrdered(fi)
      b.params.foreach { p =>
        fastDefBlock(p.id.id) = fi
        fastDefVal(p.id.id) = p
      }
      b.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          fastDefBlock(id.id) = fi
          fastDefVal(id.id) = nir.Val.Local(id, op.resty)
        case _ => ()
      }
      fi += 1
    }

    // Record every local defined inside C (cold blocks + shared trivial rets).
    val coldOrdered = cfg.all.filter(coldAllSet.contains)
    val coldDefined = mutable.LongMap.empty[Unit]
    coldOrdered.foreach { b =>
      b.params.foreach(p => coldDefined(p.id.id) = ())
      b.insts.foreach {
        case nir.Inst.Let(id, _, _) => coldDefined(id.id) = ()
        case _                      => ()
      }
    }

    // Collect every local used in C that is not defined in C (ordered by first use).
    val liveInBuf = mutable.ArrayBuffer.empty[nir.Val.Local]
    val liveInSeen = mutable.LongMap.empty[Unit]
    var liveInInvalid = false
    val useCollector = new nir.Traverse {
      override def onVal(value: nir.Val): Unit = value match {
        case nir.Val.Local(id, _) =>
          if (!coldDefined.contains(id.id) && !liveInSeen.contains(id.id)) {
            liveInSeen(id.id) = ()
            fastDefBlock.get(id.id) match {
              case Some(defBi) if (cEntryDomMask & (1L << defBi)) != 0L =>
                val defVal = fastDefVal(id.id)
                if (isSimpleParamType(defVal.ty)) {
                  liveInBuf += defVal
                } else {
                  liveInInvalid = true
                }
              case _ =>
                liveInInvalid = true
            }
          }
        case other =>
          super.onVal(other)
      }
    }
    coldOrdered.foreach { b =>
      useCollector.onInsts(b.insts)
    }
    if (liveInInvalid) return None

    if (!cEntry.params.forall(p => isSimpleParamType(p.ty))) return None
    val coldParams: Seq[nir.Val.Local] = liveInBuf.toSeq ++ cEntry.params
    if (coldParams.size > MaxColdParams) return None

    val coldReturns = coldOrdered.exists(_.insts.lastOption.exists(_.isInstanceOf[nir.Inst.Ret]))
    // Always-throwing tails (`!coldReturns`) are guaranteed cold regardless of
    // return type. Returning tails are only outlined for side-effecting `Unit`
    // allocating guards (such as buffer growth or copy-on-write unaliasing),
    // never for value-returning methods (`String.equals`, `stageAscii`) or
    // non-allocating `Unit` workers (`CRC32.update`, `insertionSort`, `foreach`)
    // that merely begin with an empty-input early return.
    if (coldReturns && (d.ty.ret != nir.Type.Unit || !hasColdAlloc)) return None
    val coldRetTy = if (coldReturns) d.ty.ret else nir.Type.Nothing
    val coldParamTys = coldParams.map(_.ty)
    val coldTy = nir.Type.Function(coldParamTys, coldRetTy)

    // Build deterministic collision-free sibling name under the same owner.
    val baseColdId = s"$ColdNamePrefix${d.name.sig.mangle}"
    var coldName = nir.Global.Member(
      d.name.owner,
      nir.Sig.Method(baseColdId, coldParamTys :+ coldRetTy, nir.Sig.Scope.Private(d.name.owner))
    )
    if (existingNames.contains(coldName)) {
      var suffix = 1
      while (existingNames.contains(coldName)) {
        coldName = nir.Global.Member(
          d.name.owner,
          nir.Sig.Method(s"${baseColdId}_$suffix", coldParamTys :+ coldRetTy, nir.Sig.Scope.Private(d.name.owner))
        )
        suffix += 1
      }
    }

    val fresh = nir.Fresh(d.insts)
    val coldEntryId = fresh()
    val stubRetId = fresh()
    val cEntryTrampolineParams =
      cEntry.params.map(p => nir.Val.Local(fresh(), p.ty))
    val coldEntryParams = liveInBuf.toSeq ++ cEntryTrampolineParams

    // Construct cold sibling body: trampoline entry label allocates fresh param
    // IDs for `cEntry.params` so SSA definitions never collide with
    // `cEntry.label` even when `cEntry` carries block parameters or is a loop
    // header inside C.
    val coldInsts = mutable.ArrayBuffer.empty[nir.Inst]
    coldInsts.sizeHint(coldExclusiveInsts + 8)
    coldInsts += nir.Inst.Label(coldEntryId, coldEntryParams)(cEntry.pos)
    coldInsts += nir.Inst.Jump(nir.Next.Label(cEntry.id, cEntryTrampolineParams))(cEntry.pos)
    coldOrdered.foreach { b =>
      coldInsts += b.label
      coldInsts ++= b.insts
    }

    val coldDefn = nir.Defn.Define(
      attrs = d.attrs.withInlineHint(nir.Attr.NoInline),
      name = coldName,
      ty = coldTy,
      insts = coldInsts.toSeq,
      debugInfo = d.debugInfo
    )(d.pos)

    // Construct shrunk fast wrapper: all blocks in F + one stub block at `cEntry.id`.
    val fastInsts = mutable.ArrayBuffer.empty[nir.Inst]
    fastInsts.sizeHint(fastInstCount + fastOrdered.size + 4)
    fastOrdered.foreach { b =>
      fastInsts += b.label
      fastInsts ++= b.insts
    }
    fastInsts += nir.Inst.Label(cEntry.id, cEntry.params)(cEntry.pos)
    fastInsts += nir.Inst.Let(
      stubRetId,
      nir.Op.Call(coldTy, nir.Val.Global(coldName, nir.Type.Ptr), coldParams),
      nir.Next.None
    )(cEntry.pos, nir.ScopeId.TopLevel)
    if (coldReturns) {
      val retVal =
        if (d.ty.ret == nir.Type.Unit) nir.Val.Unit
        else nir.Val.Local(stubRetId, d.ty.ret)
      fastInsts += nir.Inst.Ret(retVal)(cEntry.pos)
    } else {
      fastInsts += nir.Inst.Unreachable(nir.Next.None)(cEntry.pos)
    }

    val fastAttrs =
      if (d.attrs.inlineHint == nir.Attr.MayInline) d.attrs.withInlineHint(nir.Attr.InlineHint)
      else d.attrs

    val fastDefn = nir.Defn.Define(
      attrs = fastAttrs,
      name = d.name,
      ty = d.ty,
      insts = fastInsts.toSeq,
      debugInfo = d.debugInfo
    )(d.pos)

    Some((fastDefn, coldDefn))
  }
}
