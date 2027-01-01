// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

/** Dedicated NIR lowering for Helix GC 32-bit compressed object references (adaptive Shift=3 / Shift=4 decode/encode and compressed managed-reference atomic
 *  intrinsics), extracted from [[HelixLowering]] for modularity.
 */
private[scalanative] final class HelixCompressedLowering(
    meta: Metadata,
    programAnalysis: () => HelixLoweringAnalysis
) {
  import HelixBarriers._

  /** Lowers managed-reference atomic intrinsics (`atomic_{load,store,exchange,compare_exchange}_*_ref`) directly to the compressed-slot runtime entrypoints
   *  when compressed references are enabled. Returns `true` if handled.
   */
  def tryGenAtomicRefCall(
      buf: nir.InstructionBuilder,
      n: nir.Local,
      extName: String,
      ty: nir.Type.Function,
      args: Seq[nir.Val],
      genVal: (nir.InstructionBuilder, nir.Val) => nir.Val,
      copyOrNamedValue: (nir.Local, nir.Type, nir.Val) => nir.Op,
      resolveOrder: nir.Val => Option[nir.MemoryOrder],
      genLoadBarrierFn: (
          nir.InstructionBuilder,
          nir.Val,
          nir.Val,
          nir.Type
      ) => nir.Val,
      genSatbPreWriteFn: (nir.InstructionBuilder, nir.Val) => Unit,
      genCardPostWriteFn: (nir.InstructionBuilder, nir.Val, nir.Val) => Unit,
      unwind: => nir.Next
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Boolean = {
    if (!meta.usesCompressedRefs) return false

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

    if (HelixAtomicRefLoadNames.contains(extName)) {
      val isExplicit = extName.contains("_explicit_")
      val knownOrder =
        if (!isExplicit) Some(nir.MemoryOrder.SeqCst)
        else
          resolveOrder(args(1)).map {
            case nir.MemoryOrder.Release | nir.MemoryOrder.AcqRel =>
              nir.MemoryOrder.Acquire
            case other => other
          }
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = toPtrArg(loweredArgs(0))
      knownOrder match {
        case Some(loadOrder) if buf.size <= HelixInlineBarrierMaxInsts =>
          val enc = buf.let(
            nir.Op.Load(nir.Type.Int, slotPtr, Some(loadOrder)),
            unwind
          )
          val isZero =
            buf.comp(nir.Comp.Ieq, nir.Type.Int, enc, nir.Val.Int(0), unwind)
          val nonNullL = fresh()
          val doneL = fresh()
          val merged = nir.Val.Local(fresh(), nir.Type.Ptr)
          buf.branch(
            isZero,
            nir.Next.Label(doneL, Seq(nir.Val.Null)),
            nir.Next(nonNullL)
          )

          buf.label(nonNullL)
          val decoded = genDecodeCompressedRef(
            buf,
            enc,
            nir.Type.Ptr,
            unwind,
            knownNonNull = true,
            needsPin = true
          )
          val resolved = genLoadBarrierFn(buf, decoded, slotPtr, nir.Type.Ptr)
          buf.jump(nir.Next.Label(doneL, Seq(resolved)))

          buf.label(doneL, Seq(merged))
          fromPtrRet(merged, ty.ret)
        case _ =>
          val order = if (isExplicit) loweredArgs(1) else nir.Val.Int(-1)
          val resPtr = buf.call(
            GCHelixAtomicLoadRefSig,
            GCHelixAtomicLoadRef,
            Seq(slotPtr, order),
            unwind
          )
          fromPtrRet(resPtr, ty.ret)
      }
      true
    } else if (HelixAtomicRefStoreNames.contains(extName)) {
      val isExplicit = extName.contains("_explicit_")
      val knownOrder =
        if (!isExplicit) Some(nir.MemoryOrder.SeqCst)
        else
          resolveOrder(args(2)).map {
            case nir.MemoryOrder.Acquire | nir.MemoryOrder.AcqRel =>
              nir.MemoryOrder.Release
            case other => other
          }
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = toPtrArg(loweredArgs(0))
      val valPtr = toPtrArg(loweredArgs(1))
      knownOrder match {
        case Some(storeOrder) if buf.size <= HelixInlineBarrierMaxInsts =>
          genSatbPreWriteFn(buf, slotPtr)
          val encoded = genEncodeCompressedRef(
            buf,
            args(1),
            valPtr,
            nir.Type.Ptr,
            unwind,
            needsPin = true,
            knownNonNull = false
          )
          buf.let(
            n,
            nir.Op.Store(nir.Type.Int, slotPtr, encoded, Some(storeOrder)),
            unwind
          )
          genCardPostWriteFn(buf, slotPtr, valPtr)
        case _ =>
          val order = if (isExplicit) loweredArgs(2) else nir.Val.Int(-1)
          buf.let(
            n,
            nir.Op.Call(
              GCHelixAtomicStoreRefSig,
              GCHelixAtomicStoreRef,
              Seq(slotPtr, valPtr, order)
            ),
            unwind
          )
      }
      true
    } else if (HelixAtomicRefExchangeNames.contains(extName)) {
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = toPtrArg(loweredArgs(0))
      val valPtr = toPtrArg(loweredArgs(1))
      val order =
        if (extName.contains("_explicit_")) loweredArgs(2) else nir.Val.Int(-1)
      val resPtr = buf.call(
        GCHelixAtomicExchangeRefSig,
        GCHelixAtomicExchangeRef,
        Seq(slotPtr, valPtr, order),
        unwind
      )
      fromPtrRet(resPtr, ty.ret)
      true
    } else if (HelixAtomicRefCasNames.contains(extName)) {
      val loweredArgs = args.map(genVal(buf, _))
      val slotPtr = toPtrArg(loweredArgs(0))
      val expPtr = toPtrArg(loweredArgs(1))
      val desiredPtr = toPtrArg(loweredArgs(2))
      val isExplicit = extName.contains("_explicit_")
      val isWeak = extName.contains("_weak_")
      val succOrder = if (isExplicit) loweredArgs(3) else nir.Val.Int(-1)
      val failOrder = if (isExplicit) loweredArgs(4) else nir.Val.Int(-1)
      val weakFlag = if (isWeak) nir.Val.True else nir.Val.False
      buf.let(
        n,
        nir.Op.Call(
          GCHelixAtomicCasRefSig,
          GCHelixAtomicCasRef,
          Seq(slotPtr, expPtr, desiredPtr, succOrder, failOrder, weakFlag)
        ),
        unwind
      )
      true
    } else {
      false
    }
  }

  /** Branchless 32-bit compressed reference decode (`uint32_t -> Ptr/Ref`). Uses closed-world `isGuaranteedHeapOnlyType` to emit a 3-instruction zero-branch
   *  heap decode for ~90%+ of managed pointer loads, and falls back to cold `scalanative_GC_helix_decompress_offheap` only when the program uses dynamic
   *  off-heap objects (`SafeZone` / `scalanative_object_set_rtti`).
   */
  def genDecodeCompressedRef(
      buf: nir.InstructionBuilder,
      enc: nir.Val,
      resultTy: nir.Type,
      unwind: => nir.Next,
      knownNonNull: Boolean = false,
      needsPin: Boolean = true,
      knownHeapOnly: Boolean = false
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val = {
    import buf._
    val analysis = programAnalysis()
    val sizeTy = nir.Type.Size
    val shiftVal = nir.Val.Size(meta.compressedRefShift)

    // Reload heapDecodeBase / staticDecodeBase directly from the L1-hot 64B
    // `scalanative_GC_helix_state` cache line (co-located with evacActive)
    // instead of caching them across blocks/calls, which otherwise pins
    // callee-saved registers and nearly doubles stack spills in large methods.
    def loadHeapDecBase(): nir.Val =
      load(
        sizeTy,
        genHelixStateFieldPtr(buf, GCHelixStateHeapDecodeBaseIdx, unwind),
        unwind
      )

    def loadStaticDecBase(): nir.Val =
      load(
        sizeTy,
        genHelixStateFieldPtr(buf, GCHelixStateStaticDecodeBaseIdx, unwind),
        unwind
      )

    def decodeHeapOnly(): nir.Val = {
      val enc64 = conv(nir.Conv.Zext, sizeTy, enc, unwind)
      val shifted = bin(nir.Bin.Shl, sizeTy, enc64, shiftVal, unwind)
      val heapDecBase = loadHeapDecBase()
      val decodedAddr = bin(nir.Bin.Iadd, sizeTy, heapDecBase, shifted, unwind)
      val finalAddr =
        if (knownNonNull) decodedAddr
        else {
          val nonZero =
            comp(nir.Comp.Ine, nir.Type.Int, enc, nir.Val.Int(0), unwind)
          val nullMask = conv(nir.Conv.Sext, sizeTy, nonZero, unwind)
          bin(nir.Bin.And, sizeTy, decodedAddr, nullMask, unwind)
        }
      conv(nir.Conv.Inttoptr, nir.Type.Ptr, finalAddr, unwind)
    }

    def decodeHeapOrStatic(): nir.Val = {
      val enc64 = conv(nir.Conv.Zext, sizeTy, enc, unwind)
      val shifted = bin(nir.Bin.Shl, sizeTy, enc64, shiftVal, unwind)
      val heapDecBase = loadHeapDecBase()
      val staticDecBase = loadStaticDecBase()
      // Add `shifted` to both startup-immutable bases BEFORE selecting so LLVM
      // InstCombine never folds `select(isStatic, *pStatic, *pHeap)` into a
      // serialized dependent load `*(select(isStatic, pStatic, pHeap))` on the
      // critical path, and `add` runs in parallel with `enc >= StaticTag`.
      val heapAddr = bin(nir.Bin.Iadd, sizeTy, heapDecBase, shifted, unwind)
      val staticAddr = bin(nir.Bin.Iadd, sizeTy, staticDecBase, shifted, unwind)
      val isStatic = comp(
        nir.Comp.Uge,
        nir.Type.Int,
        enc,
        nir.Val.Int(CompressedReferences.StaticTag),
        unwind
      )
      val staticMask = conv(nir.Conv.Sext, sizeTy, isStatic, unwind)
      val addrDiff = bin(nir.Bin.Xor, sizeTy, heapAddr, staticAddr, unwind)
      val maskedDiff = bin(nir.Bin.And, sizeTy, addrDiff, staticMask, unwind)
      val decodedAddr = bin(nir.Bin.Xor, sizeTy, heapAddr, maskedDiff, unwind)
      val finalAddr =
        if (knownNonNull) decodedAddr
        else {
          val nonZero =
            comp(nir.Comp.Ine, nir.Type.Int, enc, nir.Val.Int(0), unwind)
          val nullMask = conv(nir.Conv.Sext, sizeTy, nonZero, unwind)
          bin(nir.Bin.And, sizeTy, decodedAddr, nullMask, unwind)
        }
      conv(nir.Conv.Inttoptr, nir.Type.Ptr, finalAddr, unwind)
    }

    def decodeStaticOnly(): nir.Val = {
      val enc64 = conv(nir.Conv.Zext, sizeTy, enc, unwind)
      val shifted = bin(nir.Bin.Shl, sizeTy, enc64, shiftVal, unwind)
      val staticDecBase = loadStaticDecBase()
      val decodedAddr = bin(nir.Bin.Iadd, sizeTy, staticDecBase, shifted, unwind)
      val finalAddr =
        if (knownNonNull) decodedAddr
        else {
          val nonZero =
            comp(nir.Comp.Ine, nir.Type.Int, enc, nir.Val.Int(0), unwind)
          val nullMask = conv(nir.Conv.Sext, sizeTy, nonZero, unwind)
          bin(nir.Bin.And, sizeTy, decodedAddr, nullMask, unwind)
        }
      conv(nir.Conv.Inttoptr, nir.Type.Ptr, finalAddr, unwind)
    }

    val staticOnly =
      !analysis.hasCustomOffHeapObjects &&
        isHelixReferenceType(resultTy) &&
        analysis.isOffHeapOnlyType(resultTy)(meta)

    val rawPtr =
      if (staticOnly) {
        decodeStaticOnly()
      } else if (knownHeapOnly || analysis.isGuaranteedHeapOnlyType(resultTy)) {
        decodeHeapOnly()
      } else if (!analysis.hasOffHeapDynamicObjects) {
        decodeHeapOrStatic()
      } else {
        val isOffheap = comp(
          nir.Comp.Uge,
          nir.Type.Int,
          enc,
          nir.Val.Int(CompressedReferences.OffheapTag),
          unwind
        )
        val slowL = fresh()
        val fastL = fresh()
        val doneL = fresh()
        val merged = nir.Val.Local(fresh(), nir.Type.Ptr)
        branch(isOffheap, nir.Next(slowL), nir.Next(fastL))

        label(fastL)
        val fastPtr = decodeHeapOrStatic()
        jump(nir.Next.Label(doneL, Seq(fastPtr)))

        label(slowL)
        val slowPtr = call(
          GCHelixDecompressOffheapSig,
          GCHelixDecompressOffheap,
          Seq(enc),
          nir.Next.None
        )
        jump(nir.Next.Label(doneL, Seq(slowPtr)))

        label(doneL, Seq(merged))
        merged
      }

    // Pin the decoded 64-bit pointer at the decode boundary whenever its
    // lifetime may cross a block edge, return, call, or safepoint so LLVM
    // cannot sink decode past a subsequent safepoint (leaving only an
    // unscannable 32-bit compressed index in a callee-saved register/spill).
    val pinnedPtr =
      if (needsPin)
        call(
          GCHelixPinRefRegSig,
          if (knownNonNull) GCHelixPinRefRegNonNull else GCHelixPinRefReg,
          Seq(rawPtr),
          nir.Next.None
        )
      else {
        if (knownNonNull) {
          val isNonNull =
            comp(nir.Comp.Ine, nir.Type.Ptr, rawPtr, nir.Val.Null, unwind)
          call(
            GCHelixLlvmAssumeSig,
            GCHelixLlvmAssume,
            Seq(isNonNull),
            nir.Next.None
          )
        }
        rawPtr
      }

    if (resultTy == nir.Type.Ptr) pinnedPtr
    else conv(nir.Conv.Bitcast, resultTy, pinnedPtr, unwind)
  }

  /** Branchless 32-bit compressed reference encode (`Ptr/Ref -> uint32_t`). */
  def genEncodeCompressedRef(
      buf: nir.InstructionBuilder,
      origVal: nir.Val,
      storeVal: nir.Val,
      slotTy: nir.Type,
      unwind: => nir.Next,
      needsPin: Boolean = true,
      knownNonNull: Boolean = false,
      knownHeapOnly: Boolean = false
  )(implicit
      fresh: nir.Fresh,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): nir.Val = {
    origVal match {
      case nir.Val.Null | _: nir.Val.Zero =>
        return nir.Val.Int(0)
      case _ => ()
    }
    import buf._
    val analysis = programAnalysis()
    val sizeTy = nir.Type.Size
    val shiftVal = nir.Val.Size(meta.compressedRefShift)

    def loadHeapDecBase(): nir.Val =
      load(
        sizeTy,
        genHelixStateFieldPtr(buf, GCHelixStateHeapDecodeBaseIdx, unwind),
        unwind
      )

    def loadStaticDecBase(): nir.Val =
      load(
        sizeTy,
        genHelixStateFieldPtr(buf, GCHelixStateStaticDecodeBaseIdx, unwind),
        unwind
      )

    val rawPtr0 =
      if (storeVal.ty == nir.Type.Ptr) storeVal
      else conv(nir.Conv.Bitcast, nir.Type.Ptr, storeVal, unwind)
    // Pin non-constant 64-bit references right before encoding whenever the
    // value may have crossed an earlier safepoint, so LLVM cannot hoist/CSE a
    // 32-bit encoded index across an intervening allocation/call while killing
    // the 64-bit pointer register needed by conservative stack scanning.
    val rawPtr =
      if (!needsPin || isHelixConstantNonHeap(origVal)) rawPtr0
      else
        call(
          GCHelixPinRefRegSig,
          if (knownNonNull) GCHelixPinRefRegNonNull else GCHelixPinRefReg,
          Seq(rawPtr0),
          nir.Next.None
        )
    val addr = conv(nir.Conv.Ptrtoint, sizeTy, rawPtr, unwind)

    val isConstNonHeap = isHelixConstantNonHeap(origVal)
    val staticOnly =
      !analysis.hasCustomOffHeapObjects && (
        (isHelixReferenceType(slotTy) && analysis.isOffHeapOnlyType(slotTy)(meta)) ||
        (isHelixReferenceType(origVal.ty) && analysis.isOffHeapOnlyType(origVal.ty)(meta))
      )
    val heapOnly =
      !staticOnly && !isConstNonHeap && (
        knownHeapOnly ||
        analysis.isGuaranteedHeapOnlyType(slotTy) ||
        analysis.isGuaranteedHeapOnlyType(origVal.ty)
      )

    if (staticOnly) {
      val staticDecBase = loadStaticDecBase()
      val diff = bin(nir.Bin.Isub, sizeTy, addr, staticDecBase, unwind)
      val shifted = bin(nir.Bin.Lshr, sizeTy, diff, shiftVal, unwind)
      val raw = conv(nir.Conv.Trunc, nir.Type.Int, shifted, unwind)
      if (knownNonNull) raw
      else {
        // Test non-null on `rawPtr0` (before the opaque register-pin asm) so
        // LLVM folds away the null mask whenever `rawPtr0` is already known
        // non-null while still keeping `rawPtr0` live across prior safepoints.
        val nonZero = comp(nir.Comp.Ine, nir.Type.Ptr, rawPtr0, nir.Val.Null, unwind)
        val nullMask = conv(nir.Conv.Sext, nir.Type.Int, nonZero, unwind)
        bin(nir.Bin.And, nir.Type.Int, raw, nullMask, unwind)
      }
    } else if (heapOnly) {
      val heapDecBase = loadHeapDecBase()
      val diff = bin(nir.Bin.Isub, sizeTy, addr, heapDecBase, unwind)
      val shifted = bin(nir.Bin.Lshr, sizeTy, diff, shiftVal, unwind)
      val raw = conv(nir.Conv.Trunc, nir.Type.Int, shifted, unwind)
      if (knownNonNull) raw
      else {
        val nonZero = comp(nir.Comp.Ine, nir.Type.Ptr, rawPtr0, nir.Val.Null, unwind)
        val nullMask = conv(nir.Conv.Sext, nir.Type.Int, nonZero, unwind)
        bin(nir.Bin.And, nir.Type.Int, raw, nullMask, unwind)
      }
    } else if (!analysis.hasOffHeapDynamicObjects) {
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
      val heapOff = bin(nir.Bin.Isub, sizeTy, addr, heapBase, unwind)
      val isStatic = comp(nir.Comp.Uge, sizeTy, heapOff, heapSize, unwind)
      val staticMask = conv(nir.Conv.Sext, sizeTy, isStatic, unwind)
      val heapDecBase = loadHeapDecBase()
      val staticDecBase = loadStaticDecBase()
      val baseDiff = bin(nir.Bin.Xor, sizeTy, heapDecBase, staticDecBase, unwind)
      val maskedDiff = bin(nir.Bin.And, sizeTy, baseDiff, staticMask, unwind)
      val base = bin(nir.Bin.Xor, sizeTy, heapDecBase, maskedDiff, unwind)
      val diff = bin(nir.Bin.Isub, sizeTy, addr, base, unwind)
      val shifted = bin(nir.Bin.Lshr, sizeTy, diff, shiftVal, unwind)
      val raw = conv(nir.Conv.Trunc, nir.Type.Int, shifted, unwind)
      if (knownNonNull) raw
      else {
        val nonZero = comp(nir.Comp.Ine, nir.Type.Ptr, rawPtr0, nir.Val.Null, unwind)
        val nullMask = conv(nir.Conv.Sext, nir.Type.Int, nonZero, unwind)
        bin(nir.Bin.And, nir.Type.Int, raw, nullMask, unwind)
      }
    } else {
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
      val heapOff = bin(nir.Bin.Isub, sizeTy, addr, heapBase, unwind)
      val inHeap = comp(nir.Comp.Ult, sizeTy, heapOff, heapSize, unwind)
      val fastL = fresh()
      val nonHeapL = fresh()
      val slowL = fresh()
      val doneL = fresh()
      val merged = nir.Val.Local(fresh(), nir.Type.Int)
      branch(inHeap, nir.Next(fastL), nir.Next(nonHeapL))

      label(fastL)
      val heapDecBase = loadHeapDecBase()
      val diff = bin(nir.Bin.Isub, sizeTy, addr, heapDecBase, unwind)
      val shifted = bin(nir.Bin.Lshr, sizeTy, diff, shiftVal, unwind)
      val fastEnc = conv(nir.Conv.Trunc, nir.Type.Int, shifted, unwind)
      jump(nir.Next.Label(doneL, Seq(fastEnc)))

      label(nonHeapL)
      val isNull = comp(nir.Comp.Ieq, sizeTy, addr, nir.Val.Size(0), unwind)
      branch(isNull, nir.Next.Label(doneL, Seq(nir.Val.Int(0))), nir.Next(slowL))

      label(slowL)
      val slowEnc = call(
        GCHelixCompressOffheapSig,
        GCHelixCompressOffheap,
        Seq(rawPtr),
        nir.Next.None
      )
      jump(nir.Next.Label(doneL, Seq(slowEnc)))

      label(doneL, Seq(merged))
      merged
    }
  }
}
