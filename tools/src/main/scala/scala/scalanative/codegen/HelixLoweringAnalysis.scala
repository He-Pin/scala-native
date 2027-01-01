// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.linker._
import scalanative.nir.ControlFlow.{Block, Graph}

/** Whole-program closed-world Helix GC barrier analysis extracted from [[Lower]].
 *
 *  Computes four immutable closed-world facts once per lowering pass:
 *    1. `nonHeapClasses` / `hasZoneAllocatedRefArray` / `hasCustomOffHeapObjects`: identifies classes and reference arrays that may reside outside the GC heap;
 *       the complement enables branchless 2-instruction card marks via `cardTableBias[slot >> 9] = 1`.
 *    2. `offHeapOnlyTypes` / `immortalOrOffHeapTypes` / `nonLoadAllocatedClasses`:
 *       - `offHeapOnlyTypes`: reference types whose allocated concrete subtypes consist strictly of static off-heap objects (`isConstantModule` or
 *         `java.lang.Class`) or no allocated classes -> 0 LVB on loads, 0 SATB/Card on stores.
 *       - `immortalOrOffHeapTypes`: adds runtime-loaded module singletons allocated via `scalanative_GC_helix_alloc_immortal` into permanently pinned
 *         Old/Humongous regions (never in Young or Old Evacuation CSet) -> 0 LVB on loads, 0 post-write Card Mark when stored as a value (preserving SATB on
 *         overwritten slots).
 *    3. `safepointFreeMethods` / `readOnlySafepointFreeMethods`: acyclic direct-call methods proven 100% safepoint-free (zero yieldpoints, allocations, or
 *       catch-and-resume handlers) so callers preserve fresh allocation barrier elision across helper calls.
 *    4. `freshSatbFreeReturnMethods` / `freshYoungReturnMethods`: direct-call methods proven to return a freshly allocated (`>= TAMS`) heap object or array
 *       with no intervening safepoint before `Ret`.
 */
private[scalanative] final class HelixLoweringAnalysis(
    val nonHeapClasses: Set[nir.Global],
    val mayBeNonHeapTypes: Set[nir.Global],
    val hasZoneAllocatedRefArray: Boolean,
    val hasCustomOffHeapObjects: Boolean,
    val hasOffHeapDynamicObjects: Boolean,
    val offHeapOnlyTypes: Set[nir.Global],
    val immortalOrOffHeapTypes: Set[nir.Global],
    val nonLoadAllocatedClasses: Set[nir.Global],
    val cloneableClasses: Set[nir.Global],
    val safepointFreeMethods: Set[nir.Global],
    val readOnlySafepointFreeMethods: Set[nir.Global],
    val readOnlyNonAcquireSafepointFreeMethods: Set[nir.Global],
    val freshSatbFreeReturnMethods: Set[nir.Global],
    val freshYoungReturnMethods: Set[nir.Global],
    val definitelyNonNullFields: Set[nir.Global.Member],
    val heapOnlyFields: Set[nir.Global.Member],
    val nonEscapingBoxedPtrRetMethods: Set[nir.Global],
    val offHeapRawPtrEscapingClasses: Set[nir.Global],
    val entryYieldElidedMethods: Set[nir.Global],
    val compactInlineCandidates: Set[nir.Global],
    val leafFastCallees: Set[nir.Global]
) {
  def canElideEntryYieldPoint(method: nir.Global): Boolean =
    entryYieldElidedMethods.contains(method)

  def isCompactInlineCandidate(method: nir.Global): Boolean =
    compactInlineCandidates.contains(method)

  def isLeafFastCallee(method: nir.Global): Boolean =
    isSafepointFreeCallee(method) || leafFastCallees.contains(method)

  def isDefinitelyNonNullField(field: nir.Global.Member): Boolean =
    definitelyNonNullFields.contains(field)

  def isGuaranteedHeapOnlyField(field: nir.Global.Member): Boolean =
    !hasCustomOffHeapObjects && heapOnlyFields.contains(field)

  def isNonEscapingBoxedPtrRetMethod(method: nir.Global): Boolean =
    nonEscapingBoxedPtrRetMethods.contains(method)

  def isOffHeapPinnedClass(clsName: nir.Global): Boolean =
    offHeapRawPtrEscapingClasses.contains(clsName)

  def isSafepointFreeCallee(callee: nir.Global): Boolean =
    HelixLoweringAnalysis.isSafepointFreeIntrinsic(callee) ||
      safepointFreeMethods.contains(callee)

  def isReadOnlySafepointFreeCallee(callee: nir.Global): Boolean =
    HelixLoweringAnalysis.isReadOnlySafepointFreeIntrinsic(callee) ||
      readOnlySafepointFreeMethods.contains(callee)

  def isReadOnlyNonAcquireSafepointFreeCallee(callee: nir.Global): Boolean =
    HelixLoweringAnalysis.isReadOnlyNonAcquireSafepointFreeIntrinsic(callee) ||
      readOnlyNonAcquireSafepointFreeMethods.contains(callee)

  def isGuaranteedInHeapClass(cls: Class): Boolean =
    !hasCustomOffHeapObjects && !nonHeapClasses.contains(cls.name)

  /** True when every non-null runtime value of type `ty` is proven to reside strictly inside the GC heap `[heapBase, heapBase + heapSize)` (never in static
   *  sections, stack-allocated lambdas, SafeZone, or custom off-heap memory). Enables branchless 3-instruction compressed-ref encode/decode.
   */
  def isGuaranteedHeapOnlyType(ty: nir.Type): Boolean =
    if (hasCustomOffHeapObjects) false
    else
      ty match {
        case nir.Type.Ref(name, _, _) =>
          !mayBeNonHeapTypes.contains(name)
        case nir.Type.Array(elemTy, _) =>
          val arrCls = nir.Type.typeToArray.getOrElse(
            elemTy,
            nir.Type.typeToArray(nir.Rt.Object)
          )
          if (arrCls == nir.Rt.ObjectArray.name && hasZoneAllocatedRefArray) {
            false
          } else {
            !mayBeNonHeapTypes.contains(arrCls)
          }
        case _ => false
      }

  def isOffHeapOnlyType(ty: nir.Type)(implicit meta: Metadata): Boolean =
    if (!meta.platform.useHelixGCBarriers) false
    else {
      implicit val analysis: ReachabilityAnalysis.Result = meta.analysis
      ty match {
        case nir.Type.Unit | nir.Type.Null | nir.Type.Nothing => true
        case nir.Type.Ref(name, true, _)                      =>
          meta.analysis.infos.get(name) match {
            case Some(cls: Class) =>
              (!cls.allocated && !cls.isSyntheticArray && !cls.hasRuntimeSubclasses) || (
                !nonLoadAllocatedClasses.contains(cls.name) &&
                !cloneableClasses.contains(cls.name) &&
                ((cls.isModule && cls.isConstantModule) ||
                cls.name == nir.Rt.ClassName)
              )
            case _ => false
          }
        case nir.Type.Ref(name, false, _) =>
          offHeapOnlyTypes.contains(name)
        case _ => false
      }
    }

  /** True when every allocated concrete subtype of `ty` is either statically off-heap (`isConstantModule` / `java.lang.Class`) or an `AllocImmortal` runtime
   *  module singleton permanently pinned in Old/Humongous (never relocated and never in Young/Old CSet). Excludes `java.lang.Cloneable` implementors because
   *  `Object.__clone()` allocates clones directly into the movable Young TLAB via `GC.alloc`. Safe to elide LVB on loads and post-write Card Marks when storing
   *  a value of type `ty`.
   */
  def isImmortalOrOffHeapType(ty: nir.Type)(implicit meta: Metadata): Boolean =
    if (!meta.platform.useHelixGCBarriers) false
    else {
      implicit val analysis: ReachabilityAnalysis.Result = meta.analysis
      ty match {
        case nir.Type.Unit | nir.Type.Null | nir.Type.Nothing => true
        case nir.Type.Ref(name, true, _)                      =>
          meta.analysis.infos.get(name) match {
            case Some(cls: Class) =>
              (!cls.allocated && !cls.isSyntheticArray && !cls.hasRuntimeSubclasses) || (
                !nonLoadAllocatedClasses.contains(cls.name) &&
                !cloneableClasses.contains(cls.name) &&
                (cls.isModule || cls.name == nir.Rt.ClassName)
              )
            case _ => false
          }
        case nir.Type.Ref(name, false, _) =>
          immortalOrOffHeapTypes.contains(name)
        case _ => false
      }
    }
}

private[scalanative] object HelixLoweringAnalysis {
  import HelixBarriers._

  private val CloneableName = nir.Global.Top("java.lang.Cloneable")

  /** True iff an unzoned `Op.Classalloc(cls, None)` inside `defnName` is the module singleton allocator in `<module>.load`, which Helix routes to
   *  `scalanative_GC_helix_alloc_immortal` (permanently pinned Old/Humongous, NOT Young). Shared by [[Lower]], [[HelixLowering]], and [[HelixLoweringAnalysis]]
   *  so allocator routing and `freshYoungObjects` tracking stay strictly in lockstep.
   */
  def isModuleLoadClassAlloc(cls: Class, defnName: nir.Global): Boolean =
    cls.isModule && defnName == cls.name.member(nir.Sig.Generated("load"))

  val Empty: HelixLoweringAnalysis = new HelixLoweringAnalysis(
    nonHeapClasses = Set.empty,
    mayBeNonHeapTypes = Set.empty,
    hasZoneAllocatedRefArray = true,
    hasCustomOffHeapObjects = true,
    hasOffHeapDynamicObjects = true,
    offHeapOnlyTypes = Set.empty,
    immortalOrOffHeapTypes = Set.empty,
    nonLoadAllocatedClasses = Set.empty,
    cloneableClasses = Set.empty,
    safepointFreeMethods = Set.empty,
    readOnlySafepointFreeMethods = Set.empty,
    readOnlyNonAcquireSafepointFreeMethods = Set.empty,
    freshSatbFreeReturnMethods = Set.empty,
    freshYoungReturnMethods = Set.empty,
    definitelyNonNullFields = Set.empty,
    heapOnlyFields = Set.empty,
    nonEscapingBoxedPtrRetMethods = Set.empty,
    offHeapRawPtrEscapingClasses = Set.empty,
    entryYieldElidedMethods = Set.empty,
    compactInlineCandidates = Set.empty,
    leafFastCallees = Set.empty
  )

  def allocCallFreshness(
      callee: nir.Global,
      args: Seq[nir.Val]
  ): (Boolean, Boolean) = {
    val _ = args
    externName(callee) match {
      case Some(nm)
          if nm == "scalanative_GC_alloc_small" ||
            nm == "scalanative_GC_alloc" ||
            nm == "scalanative_GC_alloc_array" ||
            nm == "scalanative_GC_alloc_large" ||
            nm == "scalanative_GC_helix_copy_of_refs" ||
            nm == "scalanative_GC_helix_copy_of_prim" ||
            nm == "scalanative_GC_helix_alloc_raw_ptr_box" ||
            HelixBarriers.isHelixSizeSpecializedSmallAlloc(nm) ||
            HelixBarriers.isHelixSmallArrayAlloc(nm) ||
            HelixBarriers.isHelixStrideSpecializedArrayAlloc(nm) =>
        // All non-TLAB/Humongous reference allocations pre-dirty cards inside
        // `recordAllocationPublish` before returning (and `CopyOfRefsSlow`
        // re-establishes full card dirtying + SATB element preservation if an
        // inner `> 1024`-element copy yields to a safepoint), so initializing
        // stores prior to the next safepoint elide both SATB and Card barriers.
        (true, true)
      case _ =>
        (false, false)
    }
  }

  def isReadOnlyNonAcquireSafepointFreeIntrinsic(callee: nir.Global): Boolean =
    callee match {
      case nir.Global.Member(_, sig)
          if sig == Lower.ObjectRttiName.sig ||
            sig == Lower.ObjectHasRttiName.sig =>
        true
      case _ =>
        externName(callee).exists { name =>
          name.startsWith("llvm.ctlz.") || name.startsWith("llvm.cttz.") ||
          name.startsWith("llvm.ctpop.") || name.startsWith("llvm.bswap.") ||
          name.startsWith("llvm.bitreverse.") ||
          name.startsWith("llvm.fshl.") || name.startsWith("llvm.fshr.") ||
          name.startsWith("llvm.abs.") || name.startsWith("llvm.smin.") ||
          name.startsWith("llvm.smax.") || name.startsWith("llvm.umin.") ||
          name.startsWith("llvm.umax.") || name.startsWith("llvm.fabs.") ||
          name.startsWith("llvm.sqrt.") || name.startsWith("llvm.floor.") ||
          name.startsWith("llvm.ceil.") || name.startsWith("llvm.trunc.") ||
          name.startsWith("llvm.rint.") || name.startsWith("llvm.round.") ||
          name.startsWith("llvm.minnum.") || name.startsWith("llvm.maxnum.") ||
          name.startsWith("llvm.copysign.") ||
          name.startsWith("llvm.expect.")
        }
    }

  def isReadOnlySafepointFreeIntrinsic(callee: nir.Global): Boolean =
    isReadOnlyNonAcquireSafepointFreeIntrinsic(callee) ||
      externName(callee).exists { name =>
        name == "scalanative_atomic_thread_fence" ||
        HelixBarriers.AtomicMemoryOrderExterns.contains(name)
      }

  def isSafepointFreeIntrinsic(callee: nir.Global): Boolean =
    isReadOnlySafepointFreeIntrinsic(callee) ||
      externName(callee).exists { name =>
        // Note: `scalanative_GC_helix_arraycopy_refs` is intentionally excluded
        // because `helixArraycopyRefsSlow` / `helixArraycopyRefsLarge` poll
        // `scalanative_GC_yield()` on large reference copies, which can run STW
        // card-table swaps or TAMS snapshots.
        name == "scalanative_GC_helix_clone_barrier" ||
        name == "scalanative_GC_helix_register_raw_ptr_owner" ||
        name == "memcpy" || name == "memmove" || name == "memset" ||
        name.startsWith("llvm.")
      }

  // Matches `Lower.isExactArrayElement`: true iff no other array class can be
  // a subtype of arrays of `elem`, so `genArrayIsOp` emits a direct pointer
  // comparison with zero call to `Class.isAssignableFrom`.
  private def isExactArrayElement(elem: nir.Type)(implicit
      analysis: ReachabilityAnalysis.Result
  ): Boolean = elem match {
    case nir.Rt.Object            => false
    case nir.Type.Array(inner, _) => isExactArrayElement(inner)
    case ClassRef(cls)            => cls.subclasses.isEmpty
    case _: nir.Type.Ref          => false // traits
    case _                        => true // primitives
  }

  /** True iff `Lower.genIsOp` / `Lower.genArrayIsOp` may emit a runtime call to `java.lang.Class.isAssignableFrom` (which contains GC safepoint yieldpoints).
   */
  def mayCallArrayIsAssignableFrom(ty: nir.Type, isCast: Boolean)(implicit
      meta: Metadata
  ): Boolean = {
    implicit val analysis: ReachabilityAnalysis.Result = meta.analysis
    ty match {
      case nir.Type.Array(elem, _)
          if Sub.isStrictArrayTest(ty) &&
            (!isCast || meta.config.semanticsConfig.strictArrayCasts) =>
        !isExactArrayElement(nir.Type.canonicalArrayElement(elem))
      case _ => false
    }
  }

  /** True iff `op` (`Op.Is` or `Op.As`) is guaranteed not to emit a runtime call to `Class.isAssignableFrom`.
   */
  def isSafepointFreeIsOrAs(op: nir.Op)(implicit meta: Metadata): Boolean =
    op match {
      case nir.Op.Is(ty, v) =>
        v == nir.Val.Null || v.isInstanceOf[nir.Val.Zero] ||
          !mayCallArrayIsAssignableFrom(ty, isCast = false)
      case nir.Op.As(ty, v) =>
        v.ty == nir.Type.Null ||
          !mayCallArrayIsAssignableFrom(ty, isCast = true)
      case _ => false
    }

  /** True iff `Op.Arrayalloc` returns a fresh (`>= TAMS`) un-safepointed Young or pre-dirtied array. Reference-array literal snapshots (`ArrayValue`) lower to
   *  `ObjectArray.snapshot`, which executes safepoint-bearing steps after allocating the array (`while` loop backedge under compressed refs, un-inlined
   *  `atRawUnsafe` method-entry safepoint in `Mode.debug`, or `scalanative_GC_helix_arraycopy_refs` polling `scalanative_GC_yield()` on large literals), so the
   *  returned array MUST NOT elide subsequent SATB or card write barriers.
   */
  def isFreshArrayAlloc(
      op: nir.Op.Arrayalloc
  )(implicit meta: Metadata): Boolean =
    op.zone.isEmpty && (
      !(op.init.isInstanceOf[nir.Val.ArrayValue] &&
        !op.ty.isInstanceOf[nir.Type.PrimitiveKind]) ||
      HelixBarriers.smallArraySpec(op).isDefined
    )

  def isSafepointFreePrimitiveOp(op: nir.Op)(implicit meta: Metadata): Boolean = {
    implicit val analysis: ReachabilityAnalysis.Result = meta.analysis
    op match {
      case nir.Op.Module(name) =>
        meta.analysis.infos.get(name).exists {
          case cls: Class => cls.isConstantModule
          case _          => false
        }
      case op @ (_: nir.Op.Is | _: nir.Op.As) =>
        isSafepointFreeIsOrAs(op)
      case _: nir.Op.Fieldload | _: nir.Op.Fieldstore | _: nir.Op.Field | _: nir.Op.Load | _: nir.Op.Store | _: nir.Op.Fence | _: nir.Op.AtomicLoad |
          _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate | _: nir.Op.CmpXchg | _: nir.Op.AtomicFence | _: nir.Op.Elem | _: nir.Op.Extract | _: nir.Op.Insert |
          _: nir.Op.Vector | _: nir.Op.Conv | _: nir.Op.Bin | _: nir.Op.Comp | _: nir.Op.Copy | _: nir.Op.Arrayload | _: nir.Op.Arraystore |
          _: nir.Op.Arraylength | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf | _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Stackalloc |
          _: nir.Op.Method =>
        true
      case _ => false
    }
  }

  def isHeapWriteOp(op: nir.Op): Boolean = op match {
    case _: nir.Op.Fieldstore | _: nir.Op.Store | _: nir.Op.Arraystore | _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate | _: nir.Op.CmpXchg => true
    case _                                                                                                                                  => false
  }

  /** True iff `defn` is a tiny acyclic straight-line leaf method (`<= 32` NIR instructions) with zero loops, zero heap allocations, zero non-intrinsic calls,
   *  and zero internal catch handlers. Under Helix GC, omitting the redundant method-entry safepoint poll is sound because execution finishes in O(1) bounded
   *  steps and returns directly to a caller guarded by entry and backedge yieldpoints, while enabling inter-procedural barrier state preservation across leaf
   *  helper calls.
   */
  def isStraightLineLeaf(
      defn: nir.Defn.Define,
      hasStackOverflowCheck: => Boolean
  )(implicit meta: Metadata): Boolean = {
    if (defn.insts.size > 32 ||
        ExternalThreadEntry.shouldGuard(defn) ||
        hasStackOverflowCheck) {
      return false
    }
    val labelPos = mutable.LongMap.empty[Int]
    var pos = 0
    defn.insts.foreach {
      case nir.Inst.Label(id, _) =>
        labelPos(id.id) = pos
        pos += 1
      case _ => ()
    }
    var curPos = -1
    var ok = true
    val it = defn.insts.iterator
    while (it.hasNext && ok) {
      it.next() match {
        case nir.Inst.Label(id, _) =>
          curPos = labelPos(id.id)
        case nir.Inst.Let(_, op, unwind) =>
          if (unwind != nir.Next.None) ok = false
          else
            op match {
              case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
                if (!isReadOnlySafepointFreeIntrinsic(callee))
                  ok = false
              case _ =>
                if (!isSafepointFreePrimitiveOp(op)) ok = false
            }
        case nir.Inst.Jump(nir.Next.Label(target, _)) =>
          if (labelPos.getOrElse(target.id, -1) <= curPos) ok = false
        case nir.Inst.If(_, nir.Next.Label(t1, _), nir.Next.Label(t2, _)) =>
          if (labelPos.getOrElse(t1.id, -1) <= curPos ||
              labelPos.getOrElse(t2.id, -1) <= curPos) ok = false
        case nir.Inst.Switch(_, nir.Next.Label(defaultT, _), cases) =>
          if (labelPos.getOrElse(defaultT.id, -1) <= curPos) ok = false
          else {
            val cit = cases.iterator
            while (cit.hasNext && ok) {
              cit.next() match {
                case nir.Next.Case(_, nir.Next.Label(ct, _)) =>
                  if (labelPos.getOrElse(ct.id, -1) <= curPos) ok = false
                case _ => ok = false
              }
            }
          }
        case _: nir.Inst.Ret | _: nir.Inst.Unreachable => ()
        case _                                         => ok = false
      }
    }
    ok
  }

  def analyze(
      shouldGenerateStackOverflowChecks: nir.Defn.Define => Boolean,
      shouldGenerateGCYieldPoints: nir.Defn.Define => Boolean
  )(implicit meta: Metadata): HelixLoweringAnalysis = {
    if (!meta.platform.useHelixGCBarriers) return Empty

    implicit val analysis: ReachabilityAnalysis.Result = meta.analysis

    val nonHeap = mutable.Set.empty[nir.Global]
    val mayBeNonHeap = mutable.Set.empty[nir.Global]
    def markMayBeNonHeap(cls: Class): Unit =
      cls.linearized.foreach(info => mayBeNonHeap += info.name)
    def markNonHeapWithAncestors(cls: Class): Unit = {
      markMayBeNonHeap(cls)
      var cur: Option[Class] = Some(cls)
      while (cur.isDefined) {
        val c = cur.get
        if (nonHeap.add(c.name)) {
          cur = c.parent
        } else {
          cur = None
        }
      }
    }
    // Closed-world escape audit for static `java.lang.String` backing arrays
    // (`__sn_strings` ByteArray/CharArray stored strictly in the wide 64-bit
    // field `java.lang.String.value`). Only when a `String.value` load can
    // escape into a compressed `Array[Byte]` or `Array[Char]` slot (e.g.
    // `CharBuffer.wrap(utf16Chars)` in `String.getBytes(Charset)`) do we need
    // to pollute `ByteArray` or `CharArray` in `mayBeNonHeap`. Proving
    // non-escape lets every compressed `Array[Byte]` field/array load use
    // branchless 1-instruction `decodeHeapOnly` instead of 8-instruction
    // `decodeHeapOrStatic`.
    val (staticStringByteArrEscapes, staticStringCharArrEscapes) = {
      val byteArrTyName = Lower.ByteArrayName
      val charArrTyName = Lower.CharArrayName
      val stringCompanion = nir.Global.Top("java.lang.String$")
      val bulkOpsCompanion = nir.Global.Top("java.lang.BulkOps$")
      val runtimeArrayCompanion = nir.Global.Top("scala.scalanative.runtime.Array$")
      val systemCompanion = nir.Global.Top("java.lang.System$")
      val characterCompanion = nir.Global.Top("java.lang.Character$")

      var byteEsc = false
      var charEsc = false

      def isByteArrType(ty: nir.Type): Boolean = ty match {
        case nir.Type.Array(nir.Type.Byte, _) => true
        case nir.Type.Ref(n, _, _)            => n == byteArrTyName
        case _                                => false
      }
      def isCharArrType(ty: nir.Type): Boolean = ty match {
        case nir.Type.Array(nir.Type.Char, _) => true
        case nir.Type.Ref(n, _, _)            => n == charArrTyName
        case _                                => false
      }
      @scala.annotation.tailrec
      def methodNameOf(sig: nir.Sig): String = sig.unmangled match {
        case nir.Sig.Method(n, _, _)  => n
        case nir.Sig.Ctor(_)          => "<init>"
        case nir.Sig.Duplicate(of, _) => methodNameOf(of)
        case _                        => ""
      }
      def isSafeStringBackingCallee(callee: nir.Global, argIdx: Int): Boolean =
        callee match {
          case nir.Global.Member(owner, sig) =>
            val mName = methodNameOf(sig)
            if (owner == runtimeArrayCompanion &&
                (mName == "unsafeElemRawPtr" || (mName == "copy" && argIdx == 1))) {
              true
            } else if (owner == systemCompanion && mName == "arraycopy" && argIdx == 1) {
              true
            } else if (owner == bulkOpsCompanion) {
              true
            } else if (owner == characterCompanion &&
                (mName == "codePointAt" || mName == "codePointBefore" ||
                mName == "codePointCount" || mName == "offsetByCodePoints")) {
              true
            } else if (owner == stringCompanion &&
                (mName == "wrap" || mName == "copyRaw" || mName == "latin1Copy" ||
                mName == "narrowChars" || mName == "inflate" || mName == "isLatin1")) {
              true
            } else if (owner == nir.Rt.StringName &&
                (mName == "<init>" || mName == "init")) {
              true
            } else {
              externName(callee).exists { nm =>
                nm == "memcpy" || nm == "memmove" || nm == "memcmp" || nm == "memchr" ||
                nm.startsWith("llvm.memcpy.") || nm.startsWith("llvm.memmove.")
              }
            }
          case _ => false
        }

      // First fail-closed check: any address-of `String.value` or non-String
      // `String.value` escape in any reachable method.
      val defnsWithStringValLoad = mutable.ArrayBuffer.empty[nir.Defn.Define]
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define if !byteEsc || !charEsc =>
          var hasValLoad = false
          d.insts.foreach {
            case nir.Inst.Let(_, nir.Op.Field(_, fname), _) if fname == nir.Rt.StringValueName =>
              byteEsc = true
              charEsc = true
            case nir.Inst.Let(_, nir.Op.Fieldload(_, _, fname), _) if fname == nir.Rt.StringValueName =>
              hasValLoad = true
            case _ => ()
          }
          if (hasValLoad) defnsWithStringValLoad += d
        case _ => ()
      }

      defnsWithStringValLoad.foreach { d =>
        if (!byteEsc || !charEsc) {
          val taintB = mutable.Set.empty[Long]
          val taintC = mutable.Set.empty[Long]
          val labelParams = mutable.Map.empty[nir.Local, Seq[nir.Val.Local]]
          d.insts.foreach {
            case nir.Inst.Label(id, ps)                                                                => labelParams(id) = ps
            case nir.Inst.Let(id, nir.Op.Fieldload(_, _, fname), _) if fname == nir.Rt.StringValueName =>
              taintB += id.id
              taintC += id.id
            case _ => ()
          }
          def valB(v: nir.Val): Boolean = v match {
            case nir.Val.Local(id, _) => taintB.contains(id.id)
            case _                    => false
          }
          def valC(v: nir.Val): Boolean = v match {
            case nir.Val.Local(id, _) => taintC.contains(id.id)
            case _                    => false
          }
          def propNext(nxt: nir.Next): Boolean = nxt match {
            case nir.Next.Label(lbl, args) =>
              var ch = false
              labelParams.get(lbl).foreach { ps =>
                var i = 0
                val lim = math.min(args.length, ps.length)
                while (i < lim) {
                  val a = args(i)
                  val pid = ps(i).id.id
                  val pTy = ps(i).ty
                  if (valB(a) && !isCharArrType(pTy) && taintB.add(pid)) ch = true
                  if (valC(a) && !isByteArrType(pTy) && taintC.add(pid)) ch = true
                  i += 1
                }
              }
              ch
            case nir.Next.Case(_, inner)   => propNext(inner)
            case nir.Next.Unwind(_, inner) => propNext(inner)
            case _                         => false
          }
          var changed = true
          var round = 0
          while (changed && round < 64) {
            changed = false
            d.insts.foreach {
              case nir.Inst.Let(id, op, unwind) =>
                op match {
                  case nir.Op.Copy(v) =>
                    if (valB(v) && taintB.add(id.id)) changed = true
                    if (valC(v) && taintC.add(id.id)) changed = true
                  case nir.Op.Conv(nir.Conv.Bitcast, dstTy, v) =>
                    if (valB(v) && !isCharArrType(dstTy) && taintB.add(id.id)) changed = true
                    if (valC(v) && !isByteArrType(dstTy) && taintC.add(id.id)) changed = true
                  case nir.Op.As(dstTy, v) =>
                    if (valB(v) && !isCharArrType(dstTy) && taintB.add(id.id)) changed = true
                    if (valC(v) && !isByteArrType(dstTy) && taintC.add(id.id)) changed = true
                  case _ => ()
                }
                if (unwind != nir.Next.None && propNext(unwind)) changed = true
              case nir.Inst.Jump(n)           => if (propNext(n)) changed = true
              case nir.Inst.If(_, t, f)       => if (propNext(t) || propNext(f)) changed = true
              case nir.Inst.Switch(_, df, cs) =>
                if (propNext(df)) changed = true
                cs.foreach(c => if (propNext(c)) changed = true)
              case nir.Inst.Throw(_, u) => if (propNext(u)) changed = true
              case _                    => ()
            }
            round += 1
          }
          if (changed) {
            // Fail closed if taint fixpoint did not converge within the bound.
            byteEsc = true
            charEsc = true
          }
          def markEscape(v: nir.Val): Unit = {
            if (valB(v)) byteEsc = true
            if (valC(v)) charEsc = true
          }
          d.insts.foreach {
            case nir.Inst.Ret(v)        => markEscape(v)
            case nir.Inst.Throw(v, _)   => markEscape(v)
            case nir.Inst.Let(_, op, _) =>
              op match {
                case nir.Op.Fieldstore(_, _, fname, v) =>
                  if (fname != nir.Rt.StringValueName) markEscape(v)
                case nir.Op.Arraystore(_, _, _, v) =>
                  markEscape(v)
                case nir.Op.Store(_, _, v, _, _, _) =>
                  markEscape(v)
                case nir.Op.Varstore(_, v) =>
                  markEscape(v)
                case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                  var i = 0
                  while (i < args.length) {
                    val a = args(i)
                    if ((valB(a) || valC(a)) && !isSafeStringBackingCallee(callee, i)) {
                      markEscape(a)
                    }
                    i += 1
                  }
                case nir.Op.Call(_, _, args) =>
                  args.foreach(markEscape)
                case _: nir.Op.Copy | _: nir.Op.As | _: nir.Op.Is | _: nir.Op.Comp | _: nir.Op.Arrayload | _: nir.Op.Arraylength | _: nir.Op.Elem |
                    _: nir.Op.Fieldload | _: nir.Op.Field | _: nir.Op.Method | _: nir.Op.Dynmethod =>
                  ()
                case nir.Op.Conv(nir.Conv.Bitcast, _, _) =>
                  ()
                case other =>
                  val tr = new nir.Traverse {
                    override def onVal(v: nir.Val): Unit = {
                      markEscape(v)
                      super.onVal(v)
                    }
                  }
                  tr.onOp(other)
              }
            case _ => ()
          }
        }
      }
      (byteEsc, charEsc)
    }

    // Static constant modules, java.lang.Class RTTIs, and static string
    // literals reside outside the GC heap. Static ByteArray/CharArray backing
    // arrays of string literals live in `__sn_strings`, so mark them in
    // `mayBeNonHeap` ONLY if `java.lang.String.value` can escape to compressed
    // array slots (otherwise they stay strictly inside the wide 64-bit
    // `String.value` field). Runtime-initialized modules (`!cls.isConstantModule`)
    // are allocated in the GC heap via `scalanative_GC_helix_alloc_immortal`
    // (unless explicitly zone-allocated below), so writes to their own `var`
    // fields safely use the branchless 2-instruction `cardTableBias` fast path.
    meta.analysis.infos.values.foreach {
      case cls: Class
          if (cls.isModule && cls.isConstantModule) ||
            cls.name == nir.Rt.ClassName ||
            cls.name == nir.Rt.StringName =>
        markNonHeapWithAncestors(cls)
      case cls: Class if cls.name == Lower.ByteArrayName && staticStringByteArrEscapes =>
        markMayBeNonHeap(cls)
      case cls: Class if cls.name == Lower.CharArrayName && staticStringCharArrEscapes =>
        markMayBeNonHeap(cls)
      case _ => ()
    }
    // Stack-allocated lambdas (LambdaEscapeAnalysis) and statically allocated
    // non-capturing constant lambdas reside outside the GC heap; never emit
    // unchecked biased card marks for their classes or shape superclasses.
    meta.stackAllocatedLambdas.values.foreach { localMap =>
      if (localMap.isAllocated) {
        localMap.foreachValue(markNonHeapWithAncestors)
      }
    }
    meta.constantLambdas.foreach {
      case (_, _, cls) => markNonHeapWithAncestors(cls)
    }
    // Statically allocated cached Java primitive boxes live in
    // GlobalSections.GlobalObjects (outside the GC heap). Mark them and their
    // supertypes in `mayBeNonHeap` (without polluting `nonHeap` for mutable
    // `java.lang.Number` subclasses — box classes themselves have only final
    // primitive fields) so Helix compressed-ref encode and decode never take
    // the heap-only branch for cached boxed primitives.
    meta.boxCaches.foreach {
      case (cls, _) => markMayBeNonHeap(cls)
    }
    val objArrayZoneAllocName = Lower.arrayZoneAlloc(nir.Rt.Object)
    val typedObjArrayZoneAllocName = Lower.typedArrayZoneAlloc
    val zoneArrayAllocByMethod: Map[nir.Global, nir.Global.Top] =
      nir.Type.typeToArray.map {
        case (ty, arrCls) => (Lower.arrayZoneAlloc(ty): nir.Global) -> arrCls
      }.toMap +
        ((Lower.arrayZoneAllocOf(nir.Type.Byte, nir.Rt.BlobArray.name): nir.Global) -> nir.Rt.BlobArray.name) +
        ((typedObjArrayZoneAllocName: nir.Global) -> nir.Rt.ObjectArray.name)
    val zoneArrayAllocByOwnerSig: Map[(nir.Global, nir.Sig), (nir.Global.Member, nir.Global.Top)] =
      zoneArrayAllocByMethod.collect {
        case (m: nir.Global.Member, arrCls) => (m.owner, m.sig) -> (m, arrCls)
      }
    var markedZoneRefSubclasses = false
    def markZoneArrayClass(arrClsName: nir.Global): Unit =
      meta.analysis.infos.get(arrClsName) match {
        case Some(cls: Class) =>
          markMayBeNonHeap(cls)
          // All synthetic reference array classes (`Array[Foo]`, etc.) are
          // subclasses of `ObjectArray` and may be zone-allocated via
          // `ObjectArray.alloc(len, arrCls, zone)`. Memoize the lattice walk.
          if (arrClsName == nir.Rt.ObjectArray.name && !markedZoneRefSubclasses) {
            markedZoneRefSubclasses = true
            cls.subclasses.foreach(markMayBeNonHeap)
          }
        case _ => mayBeNonHeap += arrClsName
      }
    var zoneRefArr = false
    var hasZoneAllocatedObj = false
    var hasCustomOffHeapObj = false
    val nonLoadAllocated = mutable.Set.empty[nir.Global]
    val freshReturnCandidates = mutable.ArrayBuffer.empty[nir.Defn.Define]
    def recordZoneArrayMethodUse(
        enclosingDefn: nir.Global,
        target: nir.Global
    ): Unit = {
      // `Lower.injects` always includes `ObjectArray$.alloc(Int, SafeZone)`
      // whose sole delegation calls `ObjectArray$.alloc(Int, RawPtr, SafeZone)`.
      // Ignore only that exact self-delegation edge so programs that never
      // invoke `SafeZone` array allocation keep branchless `cardTableBias` and
      // compressed-ref fast paths; any other caller or escaping reference
      // triggers below.
      if (enclosingDefn == objArrayZoneAllocName &&
          target == typedObjArrayZoneAllocName) {
        return
      }
      zoneArrayAllocByMethod.get(target).foreach { arrClsName =>
        hasZoneAllocatedObj = true
        markZoneArrayClass(arrClsName)
      }
      if (target == objArrayZoneAllocName || target == typedObjArrayZoneAllocName) {
        zoneRefArr = true
      }
    }
    val zoneArrayAllocProxySigs: Set[nir.Sig] =
      zoneArrayAllocByMethod.keys.collect {
        case nir.Global.Member(_, sig) => sig.toProxy
      }.toSet
    var curZoneScanDefn: nir.Global = nir.Global.None
    val zoneGlobalScanner = new nir.Traverse {
      override def onVal(v: nir.Val): Unit = v match {
        case nir.Val.Global(g, _) =>
          recordZoneArrayMethodUse(curZoneScanDefn, g)
        case _ =>
          super.onVal(v)
      }
    }
    meta.analysis.defns.foreach {
      case d: nir.Defn.Define =>
        curZoneScanDefn = d.name
        var mayReturnFresh = false
        val isRefRet = isHelixReferenceType(d.ty.ret)
        d.insts.foreach { inst =>
          // Fail-closed recursive traversal over ALL operands (Call targets &
          // args, Jump/If/Switch phi block arguments, Ret, Store/Fieldstore/
          // Arraystore/Varstore, Copy, Conv, Insert, StructValue, ArrayValue)
          // for any direct or escaping reference to a zone array allocator.
          zoneGlobalScanner.onInst(inst)
          inst match {
            case nir.Inst.Let(_, nir.Op.Classalloc(clsName, zoneOpt), _) =>
              if (d.name != clsName.member(nir.Sig.Generated("load"))) {
                nonLoadAllocated += clsName
              }
              if (zoneOpt.isDefined) {
                hasZoneAllocatedObj = true
                meta.analysis.infos.get(clsName).foreach {
                  case cls: Class => markNonHeapWithAncestors(cls)
                  case _          =>
                    nonHeap += clsName
                    mayBeNonHeap += clsName
                }
              } else if (isRefRet) {
                mayReturnFresh = true
              }
            case nir.Inst.Let(_, nir.Op.Lambda(desc, impl, _), _) =>
              val cls = meta.lambdaClass(desc, impl.name)
              nonLoadAllocated += cls.name
            case nir.Inst.Let(_, nir.Op.Arrayalloc(ty, _, zoneOpt), _) =>
              if (zoneOpt.isDefined) {
                hasZoneAllocatedObj = true
                val arrClsName = nir.Type.typeToArray.getOrElse(
                  ty,
                  nir.Type.typeToArray(nir.Rt.Object)
                )
                markZoneArrayClass(arrClsName)
                if (arrClsName == nir.Rt.ObjectArray.name || isHelixReferenceType(ty)) {
                  zoneRefArr = true
                }
              } else if (isRefRet) {
                mayReturnFresh = true
              }
            case nir.Inst.Let(
                  _,
                  nir.Op.Call(_, nir.Val.Global(callee, _), _),
                  _
                ) =>
              if (externName(callee).contains("scalanative_object_set_rtti")) {
                hasCustomOffHeapObj = true
                zoneRefArr = true
              }
              if (isRefRet) {
                mayReturnFresh = true
              }
            case nir.Inst.Let(_, nir.Op.Method(obj, sig), _) =>
              obj.ty match {
                case nir.Type.Ref(owner, _, _) =>
                  zoneArrayAllocByOwnerSig.get((owner, sig)).foreach {
                    case (zoneAllocMeth, _) =>
                      recordZoneArrayMethodUse(d.name, zoneAllocMeth)
                  }
                case _ => ()
              }
            case nir.Inst.Let(_, nir.Op.Dynmethod(_, dynsig), _) if zoneArrayAllocProxySigs.contains(dynsig) =>
              hasZoneAllocatedObj = true
              zoneRefArr = true
              markZoneArrayClass(nir.Rt.ObjectArray.name)
            case _ => ()
          }
        }
        if (mayReturnFresh && d.insts.length <= 256) {
          freshReturnCandidates += d
        }
      case _ => ()
    }
    // Any class implementing java.lang.Cloneable may be instantiated into the
    // movable Young TLAB by Object.__clone() via GC.alloc without an explicit
    // Op.Classalloc, so Cloneable modules are NEVER off-heap-only or immortal.
    val cloneable: Set[nir.Global] = meta.analysis.infos.get(CloneableName) match {
      case Some(trt: Trait) =>
        trt.implementors.iterator.map(_.name: nir.Global).toSet
      case _ => Set.empty
    }
    def isOffHeapOnlyConcreteClass(cls: Class): Boolean =
      (!cls.allocated && !cls.isSyntheticArray && !cls.hasRuntimeSubclasses) || (
        !nonLoadAllocated.contains(cls.name) &&
        !cloneable.contains(cls.name) &&
        ((cls.isModule && cls.isConstantModule) ||
        cls.name == nir.Rt.ClassName)
      )
    def isImmortalOrOffHeapConcreteClass(cls: Class): Boolean =
      (!cls.allocated && !cls.isSyntheticArray && !cls.hasRuntimeSubclasses) || (
        !nonLoadAllocated.contains(cls.name) &&
        !cloneable.contains(cls.name) &&
        (cls.isModule || cls.name == nir.Rt.ClassName)
      )
    val offHeapOnly = mutable.Set.empty[nir.Global]
    val immortalOrOffHeap = mutable.Set.empty[nir.Global]
    meta.analysis.infos.values.foreach {
      case cls: Class =>
        if (isOffHeapOnlyConcreteClass(cls) && cls.subclasses.forall(isOffHeapOnlyConcreteClass)) {
          offHeapOnly += cls.name
        }
        if (isImmortalOrOffHeapConcreteClass(cls) &&
            cls.subclasses.forall(isImmortalOrOffHeapConcreteClass)) {
          immortalOrOffHeap += cls.name
        }
      case trt: Trait =>
        if (trt.implementors.forall(isOffHeapOnlyConcreteClass)) {
          offHeapOnly += trt.name
        }
        if (trt.implementors.forall(isImmortalOrOffHeapConcreteClass)) {
          immortalOrOffHeap += trt.name
        }
      case _ => ()
    }

    // Bottom-up inter-procedural safepoint-free callee fixpoint: proves
    // acyclic direct-call methods with zero yieldpoints, allocations,
    // catch-and-resume handlers, or non-safepoint-free calls.
    val safepointFreeCandidates =
      mutable.ArrayBuffer.empty[nir.Defn.Define]
    meta.analysis.defns.foreach {
      case d: nir.Defn.Define
          if d.insts.length <= 128 &&
            !ExternalThreadEntry.shouldGuard(d) &&
            !shouldGenerateStackOverflowChecks(d) &&
            !shouldGenerateGCYieldPoints(d) =>
        safepointFreeCandidates += d
      case _ => ()
    }
    val safepointFree = mutable.Set.empty[nir.Global]
    val readOnlySafepointFree = mutable.Set.empty[nir.Global]
    val readOnlyNonAcquireSafepointFree = mutable.Set.empty[nir.Global]
    def isAcquireSyncOp(op: nir.Op): Boolean = op match {
      case _: nir.Op.Fence | _: nir.Op.AtomicFence | _: nir.Op.AtomicLoad | _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate | _: nir.Op.CmpXchg =>
        true
      case nir.Op.Load(_, _, Some(_), _, _) =>
        true
      case nir.Op.Fieldload(_, _, fname) =>
        meta.analysis.infos.get(fname) match {
          case Some(f: Field) => f.attrs.isVolatile
          case _              => true
        }
      case _ =>
        false
    }
    def analyzeSafepointFree(d: nir.Defn.Define): (Boolean, Boolean, Boolean) = {
      val labelPos = mutable.LongMap.empty[Int]
      var pos = 0
      d.insts.foreach {
        case nir.Inst.Label(id, _) =>
          labelPos(id.id) = pos
          pos += 1
        case _ => ()
      }
      var curPos = -1
      var ok = true
      var readOnly = true
      var nonAcquire = true
      val it = d.insts.iterator
      while (it.hasNext && ok) {
        it.next() match {
          case nir.Inst.Label(id, _) =>
            curPos = labelPos(id.id)
          case nir.Inst.Let(_, op, unwind) =>
            if (unwind != nir.Next.None) ok = false
            else
              op match {
                case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
                  val calleeSf =
                    isSafepointFreeIntrinsic(callee) ||
                      safepointFree.contains(callee)
                  if (!calleeSf) ok = false
                  else {
                    if (readOnly &&
                        !(isReadOnlySafepointFreeIntrinsic(callee) ||
                          readOnlySafepointFree.contains(callee))) {
                      readOnly = false
                    }
                    if (nonAcquire &&
                        !(isReadOnlyNonAcquireSafepointFreeIntrinsic(callee) ||
                          readOnlyNonAcquireSafepointFree.contains(callee))) {
                      nonAcquire = false
                    }
                  }
                case _ =>
                  if (!isSafepointFreePrimitiveOp(op)) ok = false
                  else {
                    if (readOnly && isHeapWriteOp(op)) {
                      readOnly = false
                    }
                    if (nonAcquire && (isHeapWriteOp(op) || isAcquireSyncOp(op))) {
                      nonAcquire = false
                    }
                  }
              }
          case nir.Inst.Jump(nir.Next.Label(target, _)) =>
            if (labelPos.getOrElse(target.id, -1) <= curPos) ok = false
          case nir.Inst.If(_, nir.Next.Label(t1, _), nir.Next.Label(t2, _)) =>
            if (labelPos.getOrElse(t1.id, -1) <= curPos ||
                labelPos.getOrElse(t2.id, -1) <= curPos) ok = false
          case nir.Inst.Switch(_, nir.Next.Label(defaultT, _), cases) =>
            if (labelPos.getOrElse(defaultT.id, -1) <= curPos) ok = false
            else {
              val cit = cases.iterator
              while (cit.hasNext && ok) {
                cit.next() match {
                  case nir.Next.Case(_, nir.Next.Label(ct, _)) =>
                    if (labelPos.getOrElse(ct.id, -1) <= curPos) ok = false
                  case _ => ok = false
                }
              }
            }
          case _: nir.Inst.Ret | _: nir.Inst.Unreachable => ()
          case _                                         => ok = false
        }
      }
      (ok, ok && readOnly, ok && readOnly && nonAcquire)
    }
    locally {
      var sfRound = 0
      var sfChanged = true
      while (sfChanged && sfRound < 6) {
        sfChanged = false
        safepointFreeCandidates.foreach { d =>
          if (!readOnlyNonAcquireSafepointFree.contains(d.name)) {
            val (isSf, isRo, isRoNoAcq) = analyzeSafepointFree(d)
            if (isSf && safepointFree.add(d.name)) sfChanged = true
            if (isRo && readOnlySafepointFree.add(d.name)) sfChanged = true
            if (isRoNoAcq && readOnlyNonAcquireSafepointFree.add(d.name))
              sfChanged = true
          }
        }
        sfRound += 1
      }
    }

    // Identify concrete leaf classes whose instances are bitcast to a raw
    // pointer and stored into off-heap / raw memory (e.g. epoll_event.data or
    // kevent.udata handles). Routing their `Classalloc` directly to
    // `scalanative_GC_helix_alloc_pinned` packs all live handles into
    // `activePinnedPool` (Old) instead of permanently pinning one ephemeral
    // Young region per handle.
    val offHeapPinnedClasses = mutable.Set.empty[nir.Global]
    if (meta.platform.useHelixGCBarriers) {
      val stringName = nir.Global.Top("java.lang.String")
      val ptrCarrierIntTy: nir.Type =
        if (meta.platform.is32Bit) nir.Type.Int else nir.Type.Long
      def isRawStoreValTy(ty: nir.Type): Boolean =
        ty == nir.Type.Ptr || ty == nir.Type.Size || ty == ptrCarrierIntTy
      def isBoxedPtrTyLocal(ty: nir.Type): Boolean = ty match {
        case nir.Type.Ref(name, _, _) => name == nir.Rt.BoxedPtr.name
        case _                        => false
      }
      def isEligiblePinnedClass(clsName: nir.Global): Boolean =
        meta.analysis.infos.get(clsName) match {
          case Some(cls: Class) =>
            !cls.isModule &&
              !cls.isSyntheticArray &&
              cls.subclasses.isEmpty &&
              !cls.hasRuntimeSubclasses &&
              cls.name != nir.Rt.Object.name &&
              cls.name != nir.Rt.BoxedPtr.name &&
              cls.name != stringName &&
              !cloneable.contains(cls.name) &&
              !nonHeap.contains(cls.name) &&
              !meta.layout(cls).hasConservativeFields
          case _ => false
        }
      def resolveMonomorphicTarget(
          calleeVal: nir.Val,
          methodTargets: mutable.Map[Long, nir.Global]
      ): Option[nir.Global] = calleeVal match {
        case nir.Val.Global(g, _) => Some(g)
        case nir.Val.Local(id, _) => methodTargets.get(id.id)
        case _                    => None
      }
      def resolveLeafMethod(recv: nir.Val, sig: nir.Sig): Option[nir.Global] =
        recv.ty match {
          case nir.Type.Ref(clsName, _, _) =>
            meta.analysis.infos.get(clsName) match {
              case Some(cls: Class) if cls.subclasses.isEmpty && !cls.hasRuntimeSubclasses =>
                cls.resolve(sig)
              case _ => None
            }
          case _ => None
        }
      def isBoxedPtrPassThroughCall(
          callee: nir.Global,
          retTy: nir.Type
      ): Boolean = callee match {
        case nir.Global.Member(owner, sig) =>
          if (owner == nir.Rt.BoxedPtr.name) {
            !sig.isCtor && (isBoxedPtrTyLocal(retTy) ||
            retTy == nir.Type.Ptr || retTy == nir.Type.Size ||
            retTy == ptrCarrierIntTy)
          } else {
            sig.unmangled match {
              case nir.Sig.Method("fromRawPtr" | "boxToPtr", _, _) =>
                isBoxedPtrTyLocal(retTy)
              case nir.Sig.Method("toRawPtr" | "unboxToPtr", _, _) =>
                retTy == nir.Type.Ptr
              case _ => false
            }
          }
        case _ => false
      }
      def isBoxedPtrCtorCall(callee: nir.Global): Boolean = callee match {
        case nir.Global.Member(owner, sig) =>
          owner == nir.Rt.BoxedPtr.name && sig.isCtor
        case _ => false
      }

      val nonExternDefns = mutable.ArrayBuffer.empty[nir.Defn.Define]
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define if !d.attrs.isExtern && !d.attrs.isStub && d.insts.nonEmpty =>
          nonExternDefns += d
        case _ => ()
      }

      def isExternalNonIntrinsicExtern(callee: nir.Global): Boolean =
        externName(callee).exists { nm =>
          !nm.startsWith("llvm.") &&
          !nm.startsWith("scalanative_atomic_") &&
          !nm.startsWith("scalanative_GC_") &&
          nm != "memcpy" && nm != "memmove" && nm != "memset" && nm != "memcmp"
        }

      def computeIgnoredStoreDests(
          d: nir.Defn.Define,
          methodTargets: mutable.Map[Long, nir.Global]
      ): Set[Long] = {
        val inHeapFieldDests = mutable.Set.empty[Long]
        val stackRootOf = mutable.Map.empty[Long, Long]
        val externEscapingRoots = mutable.Set.empty[Long]
        def rootOf(v: nir.Val): Option[Long] = v match {
          case nir.Val.Local(id, _) => stackRootOf.get(id.id)
          case _                    => None
        }
        def isFieldDest(v: nir.Val): Boolean = v match {
          case nir.Val.Local(id, _) => inHeapFieldDests.contains(id.id)
          case _                    => false
        }
        var iter = 0
        var changed = true
        while (changed && iter < 4) {
          changed = false
          iter += 1
          d.insts.foreach {
            case nir.Inst.Let(id, op, _) =>
              op match {
                case _: nir.Op.Field =>
                  if (inHeapFieldDests.add(id.id)) changed = true
                case _: nir.Op.Stackalloc =>
                  if (!stackRootOf.contains(id.id)) {
                    stackRootOf(id.id) = id.id
                    changed = true
                  }
                case nir.Op.Elem(_, src, _) =>
                  if (isFieldDest(src) && inHeapFieldDests.add(id.id))
                    changed = true
                  rootOf(src).foreach { r =>
                    if (!stackRootOf.contains(id.id)) {
                      stackRootOf(id.id) = r
                      changed = true
                    }
                  }
                case nir.Op.Copy(src) =>
                  if (isFieldDest(src) && inHeapFieldDests.add(id.id))
                    changed = true
                  rootOf(src).foreach { r =>
                    if (!stackRootOf.contains(id.id)) {
                      stackRootOf(id.id) = r
                      changed = true
                    }
                  }
                case nir.Op.Conv(
                      nir.Conv.Bitcast | nir.Conv.Ptrtoint | nir.Conv.Inttoptr | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                      _,
                      src
                    ) =>
                  if (isFieldDest(src) && inHeapFieldDests.add(id.id))
                    changed = true
                  rootOf(src).foreach { r =>
                    if (!stackRootOf.contains(id.id)) {
                      stackRootOf(id.id) = r
                      changed = true
                    }
                  }
                case nir.Op.Box(boxTy, src) if isBoxedPtrTyLocal(boxTy) =>
                  if (isFieldDest(src) && inHeapFieldDests.add(id.id))
                    changed = true
                  rootOf(src).foreach { r =>
                    if (!stackRootOf.contains(id.id)) {
                      stackRootOf(id.id) = r
                      changed = true
                    }
                  }
                case nir.Op.Unbox(boxTy, src) if isBoxedPtrTyLocal(boxTy) =>
                  if (isFieldDest(src) && inHeapFieldDests.add(id.id))
                    changed = true
                  rootOf(src).foreach { r =>
                    if (!stackRootOf.contains(id.id)) {
                      stackRootOf(id.id) = r
                      changed = true
                    }
                  }
                case nir.Op.Fieldload(nir.Type.Ptr, src, _) if isBoxedPtrTyLocal(src.ty) =>
                  if (isFieldDest(src) && inHeapFieldDests.add(id.id))
                    changed = true
                  rootOf(src).foreach { r =>
                    if (!stackRootOf.contains(id.id)) {
                      stackRootOf(id.id) = r
                      changed = true
                    }
                  }
                case nir.Op.Call(
                      nir.Type.Function(_, retTy),
                      calleeVal,
                      args
                    ) =>
                  resolveMonomorphicTarget(calleeVal, methodTargets).foreach { callee =>
                    if (isBoxedPtrPassThroughCall(callee, retTy)) {
                      if (args.exists(isFieldDest) &&
                          inHeapFieldDests.add(id.id)) changed = true
                      args.foreach(a =>
                        rootOf(a).foreach { r =>
                          if (!stackRootOf.contains(id.id)) {
                            stackRootOf(id.id) = r
                            changed = true
                          }
                        }
                      )
                    } else if (isExternalNonIntrinsicExtern(callee)) {
                      args.foreach(a => rootOf(a).foreach(externEscapingRoots.add))
                    }
                  }
                case _ => ()
              }
            case _ => ()
          }
        }
        val ignored = mutable.Set.empty[Long]
        ignored ++= inHeapFieldDests
        stackRootOf.foreach {
          case (lid, root) =>
            if (!externEscapingRoots.contains(root)) ignored += lid
        }
        ignored.toSet
      }

      def isNonAtomicOrder(memOrder: Option[nir.MemoryOrder]): Boolean =
        memOrder.isEmpty || memOrder.contains(nir.MemoryOrder.Unordered)

      def isOffHeapRawStoreSink(
          stTy: nir.Type,
          destPtr: nir.Val,
          memOrder: Option[nir.MemoryOrder],
          ignoredDests: Set[Long]
      ): Boolean =
        isNonAtomicOrder(memOrder) && isRawStoreValTy(stTy) && (destPtr match {
          case _: nir.Val.Global    => false
          case nir.Val.Local(id, _) => !ignoredDests.contains(id.id)
          case _                    => true
        })

      // Pass A: compute bitmask of formal parameters (0..63) per method that
      // flow into an off-heap non-atomic raw pointer/word `Op.Store`, up to 4
      // call-graph hops.
      val storeParamMask = mutable.Map.empty[nir.Global, Long]
      locally {
        def analyzeMethodStoreParams(d: nir.Defn.Define): Long = {
          val entryParams = d.insts.headOption match {
            case Some(nir.Inst.Label(_, params)) if params.nonEmpty => params
            case _                                                  => return 0L
          }
          val labelParams = mutable.Map.empty[Long, Seq[Long]]
          val methodTargets = mutable.Map.empty[Long, nir.Global]
          var hasSinkCandidate = false
          d.insts.foreach {
            case nir.Inst.Label(lid, ps) =>
              if (ps.nonEmpty) labelParams(lid.id) = ps.map(_.id.id)
            case nir.Inst.Let(id, nir.Op.Method(recv, sig), _) =>
              resolveLeafMethod(recv, sig).foreach(methodTargets(id.id) = _)
            case nir.Inst.Let(_, nir.Op.Store(stTy, _, _, memOrder, _, _), _) if isNonAtomicOrder(memOrder) && isRawStoreValTy(stTy) =>
              hasSinkCandidate = true
            case nir.Inst.Let(_, nir.Op.Call(_, calleeVal, _), _) if !hasSinkCandidate =>
              if (resolveMonomorphicTarget(calleeVal, methodTargets)
                    .exists(storeParamMask.contains)) {
                hasSinkCandidate = true
              }
            case _ => ()
          }
          if (!hasSinkCandidate) return 0L

          val ignoredDests = computeIgnoredStoreDests(d, methodTargets)
          val masks = mutable.Map.empty[Long, Long]
          var pi = 0
          while (pi < entryParams.length && pi < 64) {
            masks(entryParams(pi).id.id) = 1L << pi
            pi += 1
          }
          def maskOf(v: nir.Val): Long = v match {
            case nir.Val.Local(id, _) => masks.getOrElse(id.id, 0L)
            case _                    => 0L
          }
          def addMask(id: Long, m: Long): Boolean =
            if (m == 0L) false
            else {
              val prev = masks.getOrElse(id, 0L)
              val next = prev | m
              if (next != prev) {
                masks(id) = next
                true
              } else false
            }
          def propagateNext(next: nir.Next): Boolean = next match {
            case nir.Next.Label(target, args) if args.nonEmpty =>
              var ch = false
              labelParams.get(target.id).foreach { ps =>
                val len = Math.min(ps.length, args.length)
                var k = 0
                while (k < len) {
                  if (addMask(ps(k), maskOf(args(k)))) ch = true
                  k += 1
                }
              }
              ch
            case nir.Next.Unwind(_, inner) => propagateNext(inner)
            case nir.Next.Case(_, inner)   => propagateNext(inner)
            case _                         => false
          }

          var sinkMask = 0L
          var iter = 0
          var changed = true
          while (changed && iter < 8) {
            changed = false
            iter += 1
            val it = d.insts.iterator
            while (it.hasNext) {
              it.next() match {
                case nir.Inst.Let(id, op, unw) =>
                  if (unw != nir.Next.None && propagateNext(unw)) changed = true
                  op match {
                    case nir.Op.Copy(v) =>
                      if (addMask(id.id, maskOf(v))) changed = true
                    case nir.Op.Conv(
                          nir.Conv.Bitcast | nir.Conv.Ptrtoint | nir.Conv.Inttoptr | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                          _,
                          v
                        ) =>
                      if (addMask(id.id, maskOf(v))) changed = true
                    case nir.Op.As(_, v) =>
                      if (addMask(id.id, maskOf(v))) changed = true
                    case nir.Op.Box(boxTy, v) if isBoxedPtrTyLocal(boxTy) =>
                      if (addMask(id.id, maskOf(v))) changed = true
                    case nir.Op.Unbox(boxTy, v) if isBoxedPtrTyLocal(boxTy) =>
                      if (addMask(id.id, maskOf(v))) changed = true
                    case nir.Op.Fieldload(nir.Type.Ptr, box, _) if isBoxedPtrTyLocal(box.ty) =>
                      if (addMask(id.id, maskOf(box))) changed = true
                    case nir.Op.Call(
                          nir.Type.Function(_, retTy),
                          calleeVal,
                          args
                        ) =>
                      resolveMonomorphicTarget(calleeVal, methodTargets)
                        .foreach { callee =>
                          if (isBoxedPtrCtorCall(callee)) {
                            args match {
                              case Seq(nir.Val.Local(boxId, _), rawArg) =>
                                if (addMask(boxId.id, maskOf(rawArg)))
                                  changed = true
                              case _ => ()
                            }
                          } else if (isBoxedPtrPassThroughCall(callee, retTy)) {
                            var combined = 0L
                            val ait = args.iterator
                            while (ait.hasNext) combined |= maskOf(ait.next())
                            if (addMask(id.id, combined)) changed = true
                          }
                          storeParamMask.get(callee).foreach { cm =>
                            val lim = Math.min(args.length, 64)
                            var k = 0
                            while (k < lim) {
                              if ((cm & (1L << k)) != 0L) {
                                sinkMask |= maskOf(args(k))
                              }
                              k += 1
                            }
                          }
                        }
                    case nir.Op.Store(stTy, destPtr, storeVal, memOrder, _, _)
                        if isOffHeapRawStoreSink(
                          stTy,
                          destPtr,
                          memOrder,
                          ignoredDests
                        ) =>
                      sinkMask |= maskOf(storeVal)
                    case _ => ()
                  }
                case nir.Inst.Jump(next) =>
                  if (propagateNext(next)) changed = true
                case nir.Inst.If(_, t1, t2) =>
                  if (propagateNext(t1)) changed = true
                  if (propagateNext(t2)) changed = true
                case nir.Inst.Switch(_, defN, cases) =>
                  if (propagateNext(defN)) changed = true
                  cases.foreach(c => if (propagateNext(c)) changed = true)
                case _ => ()
              }
            }
          }
          sinkMask
        }

        var round = 0
        var roundChanged = true
        while (roundChanged && round < 4) {
          roundChanged = false
          round += 1
          nonExternDefns.foreach { d =>
            val prev = storeParamMask.getOrElse(d.name, 0L)
            val next = prev | analyzeMethodStoreParams(d)
            if (next != prev) {
              storeParamMask(d.name) = next
              roundChanged = true
            }
          }
        }
      }

      // Pass B: find eligible leaf classes bitcast/ptrtoint'd to raw pointer
      // and flowing into a direct off-heap non-atomic `Op.Store` or a helper
      // parameter in `storeParamMask`.
      nonExternDefns.foreach { d =>
        var hasRawLeafConv = false
        val concreteCls = mutable.Map.empty[Long, nir.Global]
        def refLeafOf(ty: nir.Type): Option[nir.Global] = ty match {
          case nir.Type.Ref(clsName, _, _) if isEligiblePinnedClass(clsName) =>
            Some(clsName)
          case _ => None
        }
        def leafOfVal(v: nir.Val): Option[nir.Global] = v match {
          case nir.Val.Local(id, ty) =>
            concreteCls.get(id.id).orElse(refLeafOf(ty))
          case _ => refLeafOf(v.ty)
        }
        d.insts.foreach {
          case nir.Inst.Label(_, ps) =>
            ps.foreach(p => refLeafOf(p.ty).foreach(concreteCls(p.id.id) = _))
          case nir.Inst.Let(id, op, _) =>
            op match {
              case nir.Op.Classalloc(clsName, _) if isEligiblePinnedClass(clsName) =>
                concreteCls(id.id) = clsName
              case nir.Op.Copy(v) =>
                leafOfVal(v).foreach(concreteCls(id.id) = _)
              case nir.Op.As(dstTy, v) =>
                refLeafOf(dstTy)
                  .orElse(leafOfVal(v))
                  .foreach(concreteCls(id.id) = _)
              case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, v) =>
                if (leafOfVal(v).isDefined) hasRawLeafConv = true
              case nir.Op.Conv(nir.Conv.Ptrtoint, _, v) =>
                if (leafOfVal(v).isDefined) hasRawLeafConv = true
              case _ =>
                refLeafOf(op.resty).foreach(concreteCls(id.id) = _)
            }
          case _ => ()
        }

        if (hasRawLeafConv) {
          val labelParams = mutable.Map.empty[Long, Seq[Long]]
          val methodTargets = mutable.Map.empty[Long, nir.Global]
          d.insts.foreach {
            case nir.Inst.Label(lid, ps) =>
              if (ps.nonEmpty) labelParams(lid.id) = ps.map(_.id.id)
            case nir.Inst.Let(id, nir.Op.Method(recv, sig), _) =>
              resolveLeafMethod(recv, sig).foreach(methodTargets(id.id) = _)
            case _ => ()
          }
          val ignoredDests = computeIgnoredStoreDests(d, methodTargets)

          val origins = mutable.Map.empty[Long, mutable.Set[nir.Global]]
          def originsOf(v: nir.Val): Option[mutable.Set[nir.Global]] = v match {
            case nir.Val.Local(id, _) => origins.get(id.id)
            case _                    => None
          }
          def addOrigin(id: Long, clsName: nir.Global): Boolean =
            origins
              .getOrElseUpdate(id, mutable.Set.empty[nir.Global])
              .add(clsName)
          def addOrigins(id: Long, src: mutable.Set[nir.Global]): Boolean = {
            val dst = origins.getOrElseUpdate(id, mutable.Set.empty[nir.Global])
            var ch = false
            src.foreach(c => if (dst.add(c)) ch = true)
            ch
          }
          def propagateNext(next: nir.Next): Boolean = next match {
            case nir.Next.Label(target, args) if args.nonEmpty =>
              var ch = false
              labelParams.get(target.id).foreach { ps =>
                val len = Math.min(ps.length, args.length)
                var k = 0
                while (k < len) {
                  originsOf(args(k)).foreach { s =>
                    if (addOrigins(ps(k), s)) ch = true
                  }
                  k += 1
                }
              }
              ch
            case nir.Next.Unwind(_, inner) => propagateNext(inner)
            case nir.Next.Case(_, inner)   => propagateNext(inner)
            case _                         => false
          }

          var iter = 0
          var changed = true
          while (changed && iter < 8) {
            changed = false
            iter += 1
            val it = d.insts.iterator
            while (it.hasNext) {
              it.next() match {
                case nir.Inst.Let(id, op, unw) =>
                  if (unw != nir.Next.None && propagateNext(unw)) changed = true
                  op match {
                    case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, v) =>
                      leafOfVal(v).foreach(c => if (addOrigin(id.id, c)) changed = true)
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Conv(nir.Conv.Ptrtoint, _, v) =>
                      leafOfVal(v).foreach(c => if (addOrigin(id.id, c)) changed = true)
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Conv(
                          nir.Conv.Bitcast | nir.Conv.Inttoptr | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                          _,
                          v
                        ) =>
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Copy(v) =>
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.As(_, v) =>
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Box(boxTy, v) if isBoxedPtrTyLocal(boxTy) =>
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Unbox(boxTy, v) if isBoxedPtrTyLocal(boxTy) =>
                      originsOf(v).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Fieldload(nir.Type.Ptr, box, _) if isBoxedPtrTyLocal(box.ty) =>
                      originsOf(box).foreach(s => if (addOrigins(id.id, s)) changed = true)
                    case nir.Op.Call(
                          nir.Type.Function(_, retTy),
                          calleeVal,
                          args
                        ) =>
                      resolveMonomorphicTarget(calleeVal, methodTargets)
                        .foreach { callee =>
                          if (isBoxedPtrCtorCall(callee)) {
                            args match {
                              case Seq(nir.Val.Local(boxId, _), rawArg) =>
                                originsOf(rawArg).foreach(s => if (addOrigins(boxId.id, s)) changed = true)
                              case _ => ()
                            }
                          } else if (isBoxedPtrPassThroughCall(callee, retTy)) {
                            args.foreach(a => originsOf(a).foreach(s => if (addOrigins(id.id, s)) changed = true))
                          }
                          storeParamMask.get(callee).foreach { cm =>
                            val lim = Math.min(args.length, 64)
                            var k = 0
                            while (k < lim) {
                              if ((cm & (1L << k)) != 0L) {
                                originsOf(args(k)).foreach { s =>
                                  offHeapPinnedClasses ++= s
                                }
                              }
                              k += 1
                            }
                          }
                        }
                    case nir.Op.Store(stTy, destPtr, storeVal, memOrder, _, _)
                        if isOffHeapRawStoreSink(
                          stTy,
                          destPtr,
                          memOrder,
                          ignoredDests
                        ) =>
                      originsOf(storeVal).foreach { s =>
                        offHeapPinnedClasses ++= s
                      }
                    case _ => ()
                  }
                case nir.Inst.Jump(next) =>
                  if (propagateNext(next)) changed = true
                case nir.Inst.If(_, t1, t2) =>
                  if (propagateNext(t1)) changed = true
                  if (propagateNext(t2)) changed = true
                case nir.Inst.Switch(_, defN, cases) =>
                  if (propagateNext(defN)) changed = true
                  cases.foreach(c => if (propagateNext(c)) changed = true)
                case _ => ()
              }
            }
          }
        }
      }
    }

    // Bottom-up inter-procedural fresh-return fixpoint: proves methods
    // whose every reachable `Ret` returns a freshly allocated (`>= TAMS`)
    // object/array with no intervening safepoint (e.g. `Arrays.copyOf` ->
    // `Arrays$.copyOf` -> `Arrays$.copyOfImpl` -> `ObjectArray$.alloc`).
    val freshSatbRet = mutable.Set.empty[nir.Global]
    val freshYoungRet = mutable.Set.empty[nir.Global]
    def analyzeFreshReturn(d: nir.Defn.Define): (Boolean, Boolean) = {
      val cfg = Graph(d.insts)
      val outSatb = mutable.Map.empty[Block, Set[nir.Local]]
      val outYoung = mutable.Map.empty[Block, Set[nir.Local]]
      val aliases = mutable.Map.empty[nir.Local, nir.Local]
      def canon(v: nir.Val): Option[nir.Local] = v match {
        case nir.Val.Local(id, _) => Some(aliases.getOrElse(id, id))
        case _                    => None
      }
      var sawRet = false
      var allSatb = true
      var allYoung = true
      val blocks = cfg.all
      var bi = 0
      while (bi < blocks.size && allSatb) {
        val blk = blocks(bi)
        val curSatb = mutable.Set.empty[nir.Local]
        val curYoung = mutable.Set.empty[nir.Local]
        if (!blk.isEntry && blk.inEdges.nonEmpty) {
          var okPreds = true
          var first = true
          val pit = blk.inEdges.iterator
          while (pit.hasNext && okPreds) {
            val edge = pit.next()
            if (edge.next.isInstanceOf[nir.Next.Unwind]) {
              okPreds = false
            } else {
              outSatb.get(edge.from) match {
                case Some(ps) =>
                  val py = outYoung(edge.from)
                  if (first) {
                    curSatb ++= ps
                    curYoung ++= py
                    first = false
                  } else {
                    curSatb --= curSatb.filterNot(ps.contains(_))
                    curYoung --= curYoung.filterNot(py.contains(_))
                  }
                case None =>
                  okPreds = false
              }
            }
          }
          if (!okPreds) {
            curSatb.clear()
            curYoung.clear()
          }
        }
        val iit = blk.insts.iterator
        while (iit.hasNext && allSatb) {
          iit.next() match {
            case nir.Inst.Let(n, op, _) =>
              op match {
                case nir.Op.Classalloc(ClassRef(cls), None) =>
                  curSatb.clear()
                  curYoung.clear()
                  curSatb += n
                  if (!isModuleLoadClassAlloc(cls, d.name) &&
                      !offHeapPinnedClasses.contains(cls.name))
                    curYoung += n
                case arrOp: nir.Op.Arrayalloc =>
                  curSatb.clear()
                  curYoung.clear()
                  if (isFreshArrayAlloc(arrOp)) {
                    curSatb += n
                    curYoung += n
                  }
                case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                  val (allocSatb, allocYoung) = allocCallFreshness(callee, args)
                  if (allocSatb) {
                    curSatb.clear()
                    curYoung.clear()
                    curSatb += n
                    if (allocYoung) curYoung += n
                  } else if (freshSatbRet.contains(callee)) {
                    curSatb.clear()
                    curYoung.clear()
                    curSatb += n
                    if (freshYoungRet.contains(callee)) curYoung += n
                  } else if (!(isSafepointFreeIntrinsic(callee) ||
                        safepointFree.contains(callee))) {
                    curSatb.clear()
                    curYoung.clear()
                  }
                case nir.Op.Copy(v) =>
                  canon(v).foreach { c =>
                    aliases(n) = c
                    if (curSatb.contains(c)) curSatb += n
                    if (curYoung.contains(c)) curYoung += n
                  }
                case nir.Op.Conv(nir.Conv.Bitcast, _, v) =>
                  canon(v).foreach { c =>
                    aliases(n) = c
                    if (curSatb.contains(c)) curSatb += n
                    if (curYoung.contains(c)) curYoung += n
                  }
                case asOp @ nir.Op.As(_, v) =>
                  if (isSafepointFreeIsOrAs(asOp)) {
                    canon(v).foreach { c =>
                      aliases(n) = c
                      if (curSatb.contains(c)) curSatb += n
                      if (curYoung.contains(c)) curYoung += n
                    }
                  } else {
                    curSatb.clear()
                    curYoung.clear()
                  }
                case isOp: nir.Op.Is =>
                  if (!isSafepointFreeIsOrAs(isOp)) {
                    curSatb.clear()
                    curYoung.clear()
                  }
                case nir.Op.Module(name) if meta.analysis.infos.get(name).exists {
                      case cls: Class => cls.isConstantModule
                      case _          => false
                    } =>
                  ()
                case _: nir.Op.Fieldload | _: nir.Op.Fieldstore | _: nir.Op.Field | _: nir.Op.Load | _: nir.Op.Store | _: nir.Op.Fence | _: nir.Op.AtomicLoad |
                    _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate | _: nir.Op.CmpXchg | _: nir.Op.AtomicFence | _: nir.Op.Elem | _: nir.Op.Conv |
                    _: nir.Op.Bin | _: nir.Op.Comp | _: nir.Op.Arrayload | _: nir.Op.Arraystore | _: nir.Op.Arraylength | _: nir.Op.SizeOf |
                    _: nir.Op.AlignmentOf | _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Method =>
                  ()
                case _ =>
                  curSatb.clear()
                  curYoung.clear()
              }
            case nir.Inst.Ret(v) =>
              sawRet = true
              val c = canon(v)
              if (!c.exists(curSatb.contains)) {
                allSatb = false
                allYoung = false
              } else if (!c.exists(curYoung.contains)) {
                allYoung = false
              }
            case _ => ()
          }
        }
        outSatb(blk) = curSatb.toSet
        outYoung(blk) = curYoung.toSet
        bi += 1
      }
      (sawRet && allSatb, sawRet && allYoung)
    }
    var round = 0
    var changed = true
    while (changed && round < 6) {
      changed = false
      freshReturnCandidates.foreach { d =>
        if (!freshYoungRet.contains(d.name)) {
          val (isSatb, isYoung) = analyzeFreshReturn(d)
          if (isSatb && freshSatbRet.add(d.name)) changed = true
          if (isYoung && freshYoungRet.add(d.name)) changed = true
        }
      }
      round += 1
    }

    // 5. Closed-world JMM-safe `definitelyNonNullFields` analysis:
    //    Proves immutable (`final`) reference fields that are NEVER observed
    //    as null anywhere in the program:
    //      - disabled if `hasCustomOffHeapObj` (`scalanative_object_set_rtti`)
    //      - `field.attrs.isFinal` (immutable after initialization)
    //      - never address-taken via `Op.Field(_, f)`
    //      - every `Op.Fieldstore` to `f` in any reachable method is a
    //        pre-escape initializing store on either a fresh `Op.Classalloc(S)`
    //        (handling Interflow-inlined constructors) or `this` in an `<init>`
    //        of `S <: C`
    //      - every creation site of `C` and every allocated subclass `S <: C`
    //        (every `Op.Classalloc(S)` and module `<init>`) initializes `f`
    //        before any `obj`/`this`-escape, branch, unwind, or read of `f`
    //      - every reachable `Op.Fieldstore` to `f` stores a value proven
    //        non-null by monotonic whole-program fixed-point over allocations,
    //        literals, non-null types, non-null returns, non-escaped
    //        constructor parameters, and non-null fields.
    val nonNullFields = mutable.Set.empty[nir.Global.Member]
    val heapOnlyFieldsSet = mutable.Set.empty[nir.Global.Member]
    if (!hasCustomOffHeapObj) {
      val fieldAddrTaken = mutable.Set.empty[nir.Global.Member]
      val specialInstantiatedClasses = mutable.Set.empty[nir.Global.Top]
      meta.constantLambdas.foreach {
        case (_, _, cls) => specialInstantiatedClasses += cls.name
      }
      val boxCacheClasses = meta.boxCaches.map(_._1.name).toSet
      val ctorsByClass =
        mutable.Map.empty[nir.Global.Top, mutable.ArrayBuffer[nir.Defn.Define]]
      val ctorDefns = mutable.Map.empty[nir.Global, nir.Defn.Define]
      val allNonExternDefns = mutable.ArrayBuffer.empty[nir.Defn.Define]
      val escapedCtors = mutable.Set.empty[nir.Global]
      val escapedGlobals = mutable.Set.empty[nir.Global]
      val directCtorCalls =
        mutable.Map.empty[nir.Global, mutable.ArrayBuffer[(nir.Global, Seq[nir.Val])]]
      val directAllCalls =
        mutable.Map.empty[nir.Global, mutable.ArrayBuffer[(nir.Global, Seq[nir.Val])]]
      val virtualMethodSigsHO = mutable.Set.empty[nir.Sig]
      val dynProxySigsHO = mutable.Set.empty[nir.Sig]
      val allFieldStores =
        mutable.Map.empty[nir.Global.Member, mutable.ArrayBuffer[(nir.Global, Int, nir.Val)]]
      val classAllocsByClass =
        mutable.Map.empty[nir.Global.Top, mutable.ArrayBuffer[(nir.Defn.Define, IndexedSeq[nir.Inst], Int, Long)]]

      def isCtorGlobal(g: nir.Global): Boolean = g match {
        case nir.Global.Member(_, sig) => sig.isCtor
        case _                         => false
      }
      def markEscapedCtorVal(v: nir.Val): Unit = v match {
        case nir.Val.Global(g, _) =>
          escapedGlobals += g
          if (isCtorGlobal(g)) escapedCtors += g
        case nir.Val.ArrayValue(_, vals) => vals.foreach(markEscapedCtorVal)
        case nir.Val.StructValue(vals)   => vals.foreach(markEscapedCtorVal)
        case nir.Val.Const(inner)        => markEscapedCtorVal(inner)
        case _                           => ()
      }
      def isSameOrSuperclass(cls: Class, target: nir.Global.Top): Boolean = {
        var cur: Option[Class] = Some(cls)
        while (cur.isDefined) {
          val c = cur.get
          if (c.name == target) return true
          cur = c.parent
        }
        false
      }

      meta.analysis.defns.foreach {
        case d: nir.Defn.Define if d.insts.nonEmpty =>
          // Scan ALL non-empty definitions — INCLUDING `attrs.isExtern`
          // `@exported` wrappers and `CFuncPtr` forwarders — so their calls,
          // field stores, boxes, and global references feed `directAllCalls`,
          // `allFieldStores`, and `escapedGlobals`. Keep extern entrypoints
          // out of `allNonExternDefns` so their parameters are never narrowed.
          if (!d.attrs.isExtern) {
            allNonExternDefns += d
            val isCtor = isCtorGlobal(d.name)
            if (isCtor) {
              ctorsByClass.getOrElseUpdate(d.name.owner, mutable.ArrayBuffer.empty) += d
              ctorDefns(d.name) = d
            }
          }
          // The optimizer leaves a List, which a trace per allocation would
          // walk from its head for every instruction.
          val insts = d.insts.toIndexedSeq
          var instIdx = 0
          while (instIdx < insts.length) {
            insts(instIdx) match {
              case nir.Inst.Let(id, op, unw) =>
                if (unw != nir.Next.None) {
                  val unwTr = new nir.Traverse {
                    override def onVal(v: nir.Val): Unit = {
                      markEscapedCtorVal(v)
                      super.onVal(v)
                    }
                  }
                  unwTr.onNext(unw)
                }
                op match {
                  case nir.Op.Classalloc(clsName, _) =>
                    classAllocsByClass
                      .getOrElseUpdate(clsName, mutable.ArrayBuffer.empty) +=
                      ((d, insts, instIdx, id.id))
                  case nir.Op.Lambda(desc, impl, captures) =>
                    specialInstantiatedClasses +=
                      meta.lambdaClass(desc, impl.name).name
                    markEscapedCtorVal(impl)
                    captures.foreach(markEscapedCtorVal)
                  case nir.Op.Box(ty, v) =>
                    ty match {
                      case nir.Type.Ref(clsName, _, _) =>
                        specialInstantiatedClasses += clsName
                      case _ => ()
                    }
                    markEscapedCtorVal(v)
                  case nir.Op.Field(obj, name) =>
                    markEscapedCtorVal(obj)
                    fieldAddrTaken += name
                  case nir.Op.Fieldstore(_, obj, name, value) =>
                    markEscapedCtorVal(obj)
                    markEscapedCtorVal(value)
                    allFieldStores
                      .getOrElseUpdate(name, mutable.ArrayBuffer.empty) +=
                      ((d.name, instIdx, value))
                  case nir.Op.Method(obj, sig) =>
                    markEscapedCtorVal(obj)
                    virtualMethodSigsHO += sig
                  case nir.Op.Dynmethod(obj, proxySig) =>
                    markEscapedCtorVal(obj)
                    dynProxySigsHO += proxySig
                  case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                    args.foreach(markEscapedCtorVal)
                    directAllCalls
                      .getOrElseUpdate(callee, mutable.ArrayBuffer.empty) +=
                      ((d.name, args))
                    if (isCtorGlobal(callee)) {
                      directCtorCalls
                        .getOrElseUpdate(callee, mutable.ArrayBuffer.empty) +=
                        ((d.name, args))
                    }
                  case nir.Op.Call(_, ptr, args) =>
                    markEscapedCtorVal(ptr)
                    args.foreach(markEscapedCtorVal)
                  case other =>
                    val tr = new nir.Traverse {
                      override def onVal(v: nir.Val): Unit = {
                        markEscapedCtorVal(v)
                        super.onVal(v)
                      }
                    }
                    tr.onOp(other)
                }
              case other =>
                val tr = new nir.Traverse {
                  override def onVal(v: nir.Val): Unit = {
                    markEscapedCtorVal(v)
                    super.onVal(v)
                  }
                }
                tr.onInst(other)
            }
            instIdx += 1
          }
        case d: nir.Defn.Const =>
          markEscapedCtorVal(d.rhs)
        case d: nir.Defn.Var =>
          markEscapedCtorVal(d.rhs)
        case _ => ()
      }

      def isDeadUnescapedCtor(defnName: nir.Global): Boolean =
        isCtorGlobal(defnName) &&
          !escapedCtors.contains(defnName) &&
          directCtorCalls.get(defnName).forall(_.isEmpty) &&
          (meta.analysis.infos.get(defnName.top) match {
            case Some(cls: Class) => !cls.isModule
            case _                => false
          })

      // Straight-line pre-escape initialization trace starting at `startIdx`
      // for object local `initObjId` of concrete/declared class `cls`.
      // Works identically for `<init>` entry blocks (`startIdx = 1`) and
      // Interflow-inlined `Op.Classalloc` sites (`startIdx = allocIdx + 1`).
      final case class ObjInitTrace(
          storedFields: Set[nir.Global.Member],
          readBeforeStore: Set[nir.Global.Member],
          delegatedCtor: Option[nir.Global],
          validStoreIndices: Set[Int]
      )

      def traceFreshObjInit(
          d: nir.Defn.Define,
          insts: IndexedSeq[nir.Inst],
          startIdx: Int,
          initObjId: Long,
          cls: Class,
          isModuleCtor: Boolean,
          conservativeReads: Boolean
      ): ObjInitTrace = {
        val objIds = mutable.Set[Long](initObjId)
        def isObjVal(v: nir.Val): Boolean = v match {
          case nir.Val.Local(id, _) => objIds.contains(id.id)
          case _                    => false
        }
        def valMentionsObj(v: nir.Val): Boolean = v match {
          case nir.Val.Local(id, _)        => objIds.contains(id.id)
          case nir.Val.ArrayValue(_, vals) => vals.exists(valMentionsObj)
          case nir.Val.StructValue(vals)   => vals.exists(valMentionsObj)
          case nir.Val.Const(inner)        => valMentionsObj(inner)
          case _                           => false
        }

        val moduleSlotGlobalOpt: Option[nir.Global] =
          if (isModuleLoadClassAlloc(cls, d.name))
            Some(cls.name.member(nir.Sig.Generated("slot")))
          else None
        def isOwnModuleSlot(v: nir.Val): Boolean = moduleSlotGlobalOpt.exists { slotGlobal =>
          v match {
            case nir.Val.Global(g, _) => g == slotGlobal
            case nir.Val.Local(id, _) =>
              // `Generate.loadSinglethreadImpl` binds `slot = Copy(Val.Global(slotName))`.
              var found = false
              var k = 0
              while (k < startIdx && !found) {
                insts(k) match {
                  case nir.Inst.Let(lid, nir.Op.Copy(nir.Val.Global(g, _)), _) if lid.id == id.id && g == slotGlobal =>
                    found = true
                  case _ => ()
                }
                k += 1
              }
              found
            case _ => false
          }
        }

        def isPureNoThrowLlvmIntrinsic(callee: nir.Global): Boolean =
          externName(callee).exists { name =>
            name.startsWith("llvm.ctlz.") || name.startsWith("llvm.cttz.") ||
            name.startsWith("llvm.ctpop.") || name.startsWith("llvm.bswap.") ||
            name.startsWith("llvm.bitreverse.") ||
            name.startsWith("llvm.fshl.") || name.startsWith("llvm.fshr.") ||
            name.startsWith("llvm.abs.") || name.startsWith("llvm.smin.") ||
            name.startsWith("llvm.smax.") || name.startsWith("llvm.umin.") ||
            name.startsWith("llvm.umax.") || name.startsWith("llvm.fabs.") ||
            name.startsWith("llvm.sqrt.") || name.startsWith("llvm.floor.") ||
            name.startsWith("llvm.ceil.") || name.startsWith("llvm.trunc.") ||
            name.startsWith("llvm.rint.") || name.startsWith("llvm.round.") ||
            name.startsWith("llvm.minnum.") || name.startsWith("llvm.maxnum.") ||
            name.startsWith("llvm.copysign.") ||
            name.startsWith("llvm.expect.") ||
            HelixBarriers.AtomicMemoryOrderExterns.contains(name)
          }

        val stored = mutable.Set.empty[nir.Global.Member]
        val readBefore = mutable.Set.empty[nir.Global.Member]
        val validIdx = mutable.Set.empty[Int]
        var delegated: Option[nir.Global] = None
        var stop = false
        var i = startIdx
        while (i < insts.length && !stop) {
          insts(i) match {
            case nir.Inst.Let(id, op, unw) =>
              if (unw != nir.Next.None) {
                // Any throwing/catching instruction could jump to a handler
                // that swallows the exception and skips remaining stores.
                stop = true
              } else
                op match {
                  case nir.Op.Copy(v) =>
                    if (isObjVal(v)) objIds += id.id
                    else if (valMentionsObj(v)) stop = true
                  case nir.Op.Conv(nir.Conv.Bitcast, _, v) =>
                    if (isObjVal(v)) objIds += id.id
                    else if (valMentionsObj(v)) stop = true
                  case nir.Op.As(_, v) =>
                    // In single-threaded module `<init>`, `Module$slot` is
                    // already populated; any throwing `Op.As` would leave
                    // subsequent fields null if the caller catches CCE.
                    if (isModuleCtor) stop = true
                    else if (isObjVal(v)) objIds += id.id
                    else if (valMentionsObj(v)) stop = true
                  case nir.Op.Fieldstore(_, obj, name, value) =>
                    if (valMentionsObj(value)) {
                      stop = true
                    } else if (isObjVal(obj)) {
                      if (isSameOrSuperclass(cls, name.owner) && !readBefore.contains(name)) {
                        stored += name
                        validIdx += i
                      }
                    } else if (isModuleCtor) {
                      // Non-`this` field store may throw NPE.
                      stop = true
                    }
                  case nir.Op.Fieldload(_, obj, name) =>
                    if (isObjVal(obj)) {
                      if (!stored.contains(name)) readBefore += name
                    } else if (isModuleCtor) {
                      // Non-`this` field load may throw NPE.
                      stop = true
                    } else if (conservativeReads && !stored.contains(name)) {
                      readBefore += name
                    }
                  case nir.Op.Arraystore(_, arr, _, value) =>
                    if (isModuleCtor || valMentionsObj(arr) || valMentionsObj(value)) {
                      stop = true
                    }
                  case nir.Op.Arrayload(_, arr, _) =>
                    if (isModuleCtor || valMentionsObj(arr)) {
                      stop = true
                    }
                  case nir.Op.Arraylength(arr) =>
                    if (isModuleCtor || valMentionsObj(arr)) {
                      stop = true
                    }
                  case nir.Op.Store(_, ptr, value, _, _, _) =>
                    if (valMentionsObj(ptr)) {
                      stop = true
                    } else if (valMentionsObj(value)) {
                      if (!isOwnModuleSlot(ptr)) stop = true
                    } else if (isModuleCtor) {
                      stop = true
                    }
                  case nir.Op.AtomicStore(_, ptr, value, _) =>
                    if (valMentionsObj(ptr)) {
                      stop = true
                    } else if (valMentionsObj(value)) {
                      if (!isOwnModuleSlot(ptr)) stop = true
                    } else if (isModuleCtor) {
                      stop = true
                    }
                  case nir.Op.AtomicUpdate(_, _, ptr, value, _) =>
                    if (isModuleCtor || valMentionsObj(ptr) || valMentionsObj(value)) {
                      stop = true
                    }
                  case nir.Op.CmpXchg(_, ptr, expected, desired, _, _, _) =>
                    if (isModuleCtor || valMentionsObj(ptr) || valMentionsObj(expected) || valMentionsObj(desired)) {
                      stop = true
                    }
                  case nir.Op.Varstore(_, value) =>
                    if (valMentionsObj(value)) stop = true
                  case nir.Op.Field(obj, _) =>
                    if (isModuleCtor || valMentionsObj(obj)) stop = true
                  case nir.Op.Elem(_, ptr, _) =>
                    if (isModuleCtor || valMentionsObj(ptr)) stop = true
                  case nir.Op.Load(_, ptr, _, _, _) =>
                    if (isModuleCtor || valMentionsObj(ptr)) stop = true
                  case nir.Op.AtomicLoad(_, ptr, _) =>
                    if (isModuleCtor || valMentionsObj(ptr)) stop = true
                  case nir.Op.Method(obj, _) =>
                    if (isModuleCtor || valMentionsObj(obj)) stop = true
                  case nir.Op.Dynmethod(obj, _) =>
                    if (isModuleCtor || valMentionsObj(obj)) stop = true
                  case nir.Op.Insert(aggr, value, _) =>
                    if (valMentionsObj(aggr) || valMentionsObj(value)) stop = true
                  case nir.Op.Box(_, v) =>
                    if (isModuleCtor || valMentionsObj(v)) stop = true
                  case nir.Op.Unbox(_, v) =>
                    if (isModuleCtor || valMentionsObj(v)) stop = true
                  case nir.Op.Lambda(_, _, captures) =>
                    if (isModuleCtor || captures.exists(valMentionsObj)) stop = true
                  case nir.Op.Classalloc(_, _) =>
                    if (isModuleCtor) stop = true
                  case nir.Op.Arrayalloc(_, init, _) =>
                    if (isModuleCtor || valMentionsObj(init)) stop = true
                  case nir.Op.Conv(_, _, v) =>
                    if (valMentionsObj(v)) stop = true
                  case nir.Op.Bin(
                        nir.Bin.Sdiv | nir.Bin.Udiv | nir.Bin.Srem | nir.Bin.Urem,
                        _: nir.Type.I,
                        _,
                        _
                      ) if isModuleCtor =>
                    // Integer division/remainder may throw ArithmeticException.
                    stop = true
                  case _: nir.Op.Module if isModuleCtor =>
                    // Re-entrant module init could read `this` via module slot
                    // or throw during the other module's `<init>`.
                    stop = true
                  case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                    val calleeIsObjCtor =
                      callee == nir.Global.Member(
                        nir.Rt.Object.name,
                        nir.Sig.Ctor(Seq.empty)
                      )
                    val calleeIsSameOrSuperCtor = callee match {
                      case nir.Global.Member(owner, sig) =>
                        sig.isCtor && owner != nir.Rt.Object.name &&
                          isSameOrSuperclass(cls, owner)
                      case _ => false
                    }
                    if (calleeIsObjCtor && args.size == 1 && isObjVal(args.head)) {
                      ()
                    } else if (calleeIsSameOrSuperCtor &&
                        args.nonEmpty && isObjVal(args.head) &&
                        !args.tail.exists(valMentionsObj)) {
                      // Stop after delegating or calling `super.<init>`:
                      // superclass `<init>` may invoke overridden virtual
                      // methods on `this`, so fields stored AFTER it are NOT
                      // pre-escape initialized.
                      if (delegated.isEmpty) delegated = Some(callee)
                      stop = true
                    } else if (isModuleCtor) {
                      if (!isPureNoThrowLlvmIntrinsic(callee) ||
                          args.exists(valMentionsObj)) {
                        stop = true
                      }
                    } else if (args.exists(valMentionsObj)) {
                      if (!isReadOnlySafepointFreeIntrinsic(callee)) {
                        stop = true
                      }
                    }
                  case nir.Op.Call(_, ptr, args) =>
                    if (isModuleCtor || valMentionsObj(ptr) || args.exists(valMentionsObj)) {
                      stop = true
                    }
                  case _: nir.Op.Comp =>
                    ()
                  case nir.Op.Is(ty, _) =>
                    if (isModuleCtor && mayCallArrayIsAssignableFrom(ty, isCast = false)) {
                      stop = true
                    }
                  case other =>
                    var escaped = false
                    val tr = new nir.Traverse {
                      override def onVal(v: nir.Val): Unit = {
                        if (valMentionsObj(v)) escaped = true
                        super.onVal(v)
                      }
                    }
                    tr.onOp(other)
                    if (escaped) stop = true
                }
            case _ =>
              stop = true
          }
          i += 1
        }
        ObjInitTrace(stored.toSet, readBefore.toSet, delegated, validIdx.toSet)
      }

      val ctorEntryCache = mutable.Map.empty[nir.Global, ObjInitTrace]
      def getCtorEntry(d: nir.Defn.Define, cls: Class): ObjInitTrace =
        ctorEntryCache.getOrElseUpdate(
          d.name,
          d.insts.headOption match {
            case Some(nir.Inst.Label(_, params)) if params.nonEmpty =>
              traceFreshObjInit(
                d = d,
                insts = d.insts.toIndexedSeq,
                startIdx = 1,
                initObjId = params.head.id.id,
                cls = cls,
                isModuleCtor = cls.isModule,
                conservativeReads = cls.isModule || escapedCtors.contains(d.name)
              )
            case _ =>
              ObjInitTrace(Set.empty, Set.empty, None, Set.empty)
          }
        )

      // Pre-compute traces for all constructors and `Op.Classalloc` sites to
      // collect every verified pre-escape initializing `Fieldstore` index.
      val validInitStores = mutable.Set.empty[(nir.Global, Int)]
      ctorDefns.values.foreach { ctor =>
        meta.analysis.infos.get(ctor.name.owner) match {
          case Some(ownerCls: Class) =>
            val tr = getCtorEntry(ctor, ownerCls)
            tr.validStoreIndices.foreach(idx => validInitStores += ((ctor.name, idx)))
          case _ => ()
        }
      }
      val classAllocTraces =
        mutable.Map.empty[nir.Global.Top, mutable.ArrayBuffer[ObjInitTrace]]
      classAllocsByClass.foreach {
        case (clsName, sites) =>
          meta.analysis.infos.get(clsName) match {
            case Some(cls: Class) =>
              val traces =
                classAllocTraces.getOrElseUpdate(clsName, mutable.ArrayBuffer.empty)
              sites.foreach {
                case (d, insts, allocIdx, objId) =>
                  val tr = traceFreshObjInit(
                    d = d,
                    insts = insts,
                    startIdx = allocIdx + 1,
                    initObjId = objId,
                    cls = cls,
                    isModuleCtor = cls.isModule,
                    conservativeReads = cls.isModule
                  )
                  traces += tr
                  tr.validStoreIndices.foreach(idx => validInitStores += ((d.name, idx)))
              }
            case _ => ()
          }
      }

      def ctorInitsFieldBeforeEscape(
          ctor: nir.Defn.Define,
          fieldName: nir.Global.Member,
          visited: Set[nir.Global] = Set.empty
      ): Boolean = {
        if (visited.contains(ctor.name)) return false
        val ownerCls = meta.analysis.infos.get(ctor.name.owner) match {
          case Some(c: Class) => c
          case _              => return false
        }
        val tr = getCtorEntry(ctor, ownerCls)
        if (tr.readBeforeStore.contains(fieldName)) false
        else if (tr.storedFields.contains(fieldName)) true
        else
          tr.delegatedCtor match {
            case Some(del) =>
              ctorDefns
                .get(del)
                .exists(ctorInitsFieldBeforeEscape(_, fieldName, visited + ctor.name))
            case None => false
          }
      }

      def allocTraceInitsField(
          tr: ObjInitTrace,
          fieldName: nir.Global.Member
      ): Boolean =
        if (tr.readBeforeStore.contains(fieldName)) false
        else if (tr.storedFields.contains(fieldName)) true
        else
          tr.delegatedCtor match {
            case Some(del) =>
              ctorDefns.get(del).exists(ctorInitsFieldBeforeEscape(_, fieldName))
            case None => false
          }

      def isEligibleAllocatedClass(s: Class): Boolean =
        !s.isSyntheticArray &&
          !s.isConstantModule &&
          !s.hasRuntimeSubclasses &&
          s.name != nir.Rt.Object.name &&
          s.name != nir.Rt.ClassName &&
          s.name != nir.Rt.String.name &&
          !specialInstantiatedClasses.contains(s.name)

      // Collect structurally eligible `final` reference fields (supporting both
      // concrete classes and abstract base classes with allocated subclasses).
      val structuralCandidates = mutable.ArrayBuffer.empty[nir.Global.Member]
      meta.analysis.infos.values.foreach {
        case cls: Class
            if !cls.isSyntheticArray && !cls.isConstantModule &&
              !cls.hasRuntimeSubclasses && cls.name != nir.Rt.Object.name &&
              cls.name != nir.Rt.ClassName && cls.name != nir.Rt.String.name &&
              !specialInstantiatedClasses.contains(cls.name) =>
          val allocatedHierarchy =
            (if (cls.allocated) Seq(cls) else Seq.empty) ++
              cls.subclasses.filter(_.allocated)
          if (allocatedHierarchy.nonEmpty && allocatedHierarchy.forall(isEligibleAllocatedClass)) {
            cls.members.foreach {
              case fld: Field
                  if fld.attrs.isFinal &&
                    isHelixReferenceType(fld.ty) &&
                    !fieldAddrTaken.contains(fld.name) =>
                // JMM safe-publication soundness under multithreading:
                // eliding the `enc != 0` null mask on compressed refs would
                // decode an observed zero slot to `heapDecodeBase` (an invalid
                // non-null address) instead of `null`. Therefore in MT builds,
                // only treat a `final` field as definitely non-null when safe
                // publication is guaranteed:
                // - module singletons (synchronized by module-init mutex), OR
                // - `Strict` / `Relaxed + @safePublish` fields initialized
                //   inside `<init>` before `Lower`'s constructor release fence
                //   (never via an Interflow-inlined ctor bypassing `<init>`).
                val mtSafePublishField =
                  !meta.platform.isMultithreadingEnabled ||
                    meta.config.semanticsConfig.finalFields.isStrict ||
                    (meta.config.semanticsConfig.finalFields.isRelaxed &&
                    fld.attrs.isSafePublish)
                val reachableStores = allFieldStores
                  .get(fld.name)
                  .map(_.filterNot { case (dName, _, _) => isDeadUnescapedCtor(dName) })
                  .getOrElse(mutable.ArrayBuffer.empty)
                val allStoresValidInit = reachableStores.nonEmpty &&
                  reachableStores.forall {
                    case (dName, idx, _) => validInitStores.contains((dName, idx))
                  }
                val allCreationsInit = allStoresValidInit && allocatedHierarchy.forall { sub =>
                  val allocTraces =
                    classAllocTraces.getOrElse(sub.name, mutable.ArrayBuffer.empty)
                  val subCtors =
                    ctorsByClass.getOrElse(sub.name, mutable.ArrayBuffer.empty)
                  val escapedSubCtorsOk =
                    if (meta.platform.isMultithreadingEnabled && !sub.isModule) {
                      // Under MT, an escaped constructor's unknown caller could
                      // publish `this` before `<init>` finishes; reject outright.
                      subCtors.forall(c => !escapedCtors.contains(c.name))
                    } else {
                      subCtors
                        .filter(c => escapedCtors.contains(c.name))
                        .forall(ctorInitsFieldBeforeEscape(_, fld.name))
                    }
                  val allocsOk = allocTraces.forall { tr =>
                    allocTraceInitsField(tr, fld.name) &&
                    (!meta.platform.isMultithreadingEnabled ||
                    sub.isModule ||
                    (!tr.storedFields.contains(fld.name) &&
                    tr.delegatedCtor.isDefined))
                  }
                  if (sub.isModule) {
                    val modCtor = ctorDefns.get(sub.name.member(nir.Sig.Ctor(Seq.empty)))
                    allocsOk && escapedSubCtorsOk &&
                      modCtor.exists(ctorInitsFieldBeforeEscape(_, fld.name))
                  } else if (!mtSafePublishField) {
                    false
                  } else if (allocTraces.nonEmpty) {
                    allocsOk && escapedSubCtorsOk
                  } else {
                    subCtors.nonEmpty && subCtors.forall(ctorInitsFieldBeforeEscape(_, fld.name))
                  }
                }
                if (allCreationsInit) {
                  structuralCandidates += fld.name
                }
              case _ => ()
            }
          }
        case _ => ()
      }

      if (structuralCandidates.nonEmpty) {
        val nonNullReturns = mutable.Set.empty[nir.Global]
        val nonNullCtorParams = mutable.Set.empty[(nir.Global, Int)]
        val defnNonNullLocals =
          mutable.Map.empty[nir.Global, Set[Long]]

        def isNonNullType(ty: nir.Type): Boolean = ty match {
          case nir.Type.Ref(_, _, nullable) => !nullable
          case nir.Type.Array(_, nullable)  => !nullable
          case _                            => false
        }

        def isNonNullVal(
            v: nir.Val,
            nnLocals: scala.collection.Set[Long]
        ): Boolean = v match {
          case nir.Val.Null | _: nir.Val.Zero => false
          case _: nir.Val.String              => true
          case _: nir.Val.Global              => true
          case _: nir.Val.ClassOf             => true
          case nir.Val.Local(id, ty)          =>
            isNonNullType(ty) || nnLocals.contains(id.id)
          case _ => false
        }

        def computeDefnNonNull(d: nir.Defn.Define): (Set[Long], Boolean) = {
          val nn = mutable.Set.empty[Long]
          val isCtor = isCtorGlobal(d.name)
          // Pre-collect incoming label arguments per block for PHI merges.
          val incoming =
            mutable.Map.empty[nir.Local, mutable.ArrayBuffer[Seq[nir.Val]]]
          def recordNext(nxt: nir.Next): Unit = nxt match {
            case nir.Next.Label(lbl, args) =>
              incoming.getOrElseUpdate(lbl, mutable.ArrayBuffer.empty) += args
            case nir.Next.Case(_, inner)   => recordNext(inner)
            case nir.Next.Unwind(_, inner) => recordNext(inner)
            case _                         => ()
          }
          d.insts.foreach {
            case nir.Inst.Jump(n)                            => recordNext(n)
            case nir.Inst.If(_, t, f)                        => recordNext(t); recordNext(f)
            case nir.Inst.Switch(_, df, cs)                  => recordNext(df); cs.foreach(recordNext)
            case nir.Inst.Let(_, _, u) if u != nir.Next.None => recordNext(u)
            case nir.Inst.Throw(_, u) if u != nir.Next.None  => recordNext(u)
            case _                                           => ()
          }

          var pass = 0
          var passChanged = true
          var sawRet = false
          var allRetNonNull = true
          while (passChanged && pass < 4) {
            passChanged = false
            sawRet = false
            allRetNonNull = true
            var firstLabel = true
            d.insts.foreach {
              case nir.Inst.Label(lbl, params) =>
                if (firstLabel) {
                  firstLabel = false
                  params.zipWithIndex.foreach {
                    case (p, idx) =>
                      if ((idx == 0 && isCtor) ||
                          isNonNullType(p.ty) ||
                          (isCtor && nonNullCtorParams.contains((d.name, idx)))) {
                        if (nn.add(p.id.id)) passChanged = true
                      }
                  }
                } else if (params.nonEmpty) {
                  incoming.get(lbl).foreach { edges =>
                    if (edges.nonEmpty) {
                      params.zipWithIndex.foreach {
                        case (p, idx) =>
                          if (isNonNullType(p.ty) ||
                              edges.forall(a => idx < a.length && isNonNullVal(a(idx), nn))) {
                            if (nn.add(p.id.id)) passChanged = true
                          }
                      }
                    }
                  }
                }
              case nir.Inst.Let(id, op, _) =>
                // Match value-forwarding ops FIRST so `Copy(Val.Zero(Ref(_, false)))`,
                // `Conv(Bitcast, Ref(_, false), Val.Null)`, `As(Ref(_, false), maybeNull)`,
                // and pointer `Op.Box` NEVER short-circuit via `isNonNullType(op.resty)`.
                val prodNonNull = op match {
                  case _: nir.Op.Classalloc | _: nir.Op.Arrayalloc | _: nir.Op.Module | _: nir.Op.Lambda =>
                    true
                  case nir.Op.Box(ty, v) =>
                    // Pointer boxes (`Boxes.boxToPtr` / `boxToCArray` /
                    // `boxToCVarArgList` / `boxToCFuncPtr*`) return `null`
                    // when the raw pointer operand is `null`.
                    nir.Type.unbox(ty) != nir.Type.Ptr || isNonNullVal(v, nn)
                  case nir.Op.Copy(v) =>
                    isNonNullVal(v, nn)
                  case nir.Op.Conv(nir.Conv.Bitcast, _, v) =>
                    isNonNullVal(v, nn)
                  case nir.Op.As(_, v) =>
                    isNonNullVal(v, nn)
                  case nir.Op.Fieldload(_, _, fname) =>
                    isNonNullType(op.resty) || nonNullFields.contains(fname)
                  case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                    isNonNullType(op.resty) || nonNullReturns.contains(callee) ||
                      allocCallFreshness(callee, args)._1
                  case _ =>
                    isNonNullType(op.resty)
                }
                if (prodNonNull && nn.add(id.id)) passChanged = true
              case nir.Inst.Ret(v) =>
                sawRet = true
                if (!isNonNullVal(v, nn)) allRetNonNull = false
              case _ => ()
            }
            pass += 1
          }
          (nn.toSet, sawRet && allRetNonNull)
        }

        // Track constructors, ref-returning methods, callers of tracked ctors,
        // and any method performing an inlined initializing store to a candidate.
        val refRetDefns: Set[nir.Global] = allNonExternDefns.iterator
          .filter(d => isHelixReferenceType(d.ty.ret))
          .map(_.name)
          .toSet
        val activeCtors = ctorDefns.values.filter { c =>
          !escapedCtors.contains(c.name) &&
          directCtorCalls.get(c.name).exists(_.nonEmpty)
        }.toSeq
        val activeCallers = mutable.Set.empty[nir.Global]
        activeCtors.foreach { c =>
          directCtorCalls(c.name).foreach { case (caller, _) => activeCallers += caller }
        }
        structuralCandidates.foreach { fname =>
          allFieldStores.get(fname).foreach { stores =>
            stores.foreach {
              case (dName, _, _) if !isDeadUnescapedCtor(dName) =>
                activeCallers += dName
              case _ => ()
            }
          }
        }
        val defnsToTrack = allNonExternDefns.filter { d =>
          isCtorGlobal(d.name) ||
          refRetDefns.contains(d.name) ||
          activeCallers.contains(d.name)
        }

        var nnRound = 0
        var nnChanged = true
        while (nnChanged && nnRound < 8) {
          nnChanged = false
          defnsToTrack.foreach { d =>
            val (nnSet, isRetNN) = computeDefnNonNull(d)
            val prev = defnNonNullLocals.getOrElse(d.name, Set.empty)
            val merged = prev ++ nnSet
            if (merged.size > prev.size) {
              defnNonNullLocals(d.name) = merged
              nnChanged = true
            }
            if (isRetNN && isHelixReferenceType(d.ty.ret) &&
                nonNullReturns.add(d.name)) {
              nnChanged = true
            }
          }
          activeCtors.foreach { c =>
            val calls = directCtorCalls(c.name)
            val paramCount = c.insts.headOption match {
              case Some(nir.Inst.Label(_, ps)) => ps.size
              case _                           => 0
            }
            var idx = 1
            while (idx < paramCount) {
              val key = (c.name, idx)
              if (!nonNullCtorParams.contains(key)) {
                val allPassNN = calls.forall {
                  case (callerName, callArgs) =>
                    idx < callArgs.length && {
                      val callerNN =
                        defnNonNullLocals.getOrElse(callerName, Set.empty)
                      isNonNullVal(callArgs(idx), callerNN)
                    }
                }
                if (allPassNN && nonNullCtorParams.add(key)) {
                  nnChanged = true
                }
              }
              idx += 1
            }
          }
          structuralCandidates.foreach { fname =>
            if (!nonNullFields.contains(fname)) {
              val stores = allFieldStores(fname).filterNot {
                case (dName, _, _) => isDeadUnescapedCtor(dName)
              }
              val allStoresNN = stores.nonEmpty && stores.forall {
                case (defnName, _, storedVal) =>
                  val defnNN = defnNonNullLocals.getOrElse(defnName, Set.empty)
                  isNonNullVal(storedVal, defnNN)
              }
              if (allStoresNN && nonNullFields.add(fname)) {
                nnChanged = true
              }
            }
          }
          nnRound += 1
        }
      }

      // 5b. Closed-world per-field `heapOnlyFields` analysis (least fixed point):
      //     Proves reference fields (mutable or final, e.g. `Array[Byte]` /
      //     `Array[Char]` buffer fields whose declared type sits in
      //     `mayBeNonHeap` due to static string backing arrays) that NEVER hold
      //     a static, stack-allocated, SafeZone, or off-heap reference anywhere
      //     in the closed-world program. Enables branchless heap-only 32-bit
      //     compressed-ref decode/encode (zero `staticDecodeBase` load / tag
      //     select) on every load and store of those fields.
      def isHeapOnlyTypeLocal(ty: nir.Type): Boolean = ty match {
        case nir.Type.Ref(name, _, _) =>
          !mayBeNonHeap.contains(name)
        case nir.Type.Array(elemTy, _) =>
          val arrCls = nir.Type.typeToArray.getOrElse(
            elemTy,
            nir.Type.typeToArray(nir.Rt.Object)
          )
          if (arrCls == nir.Rt.ObjectArray.name && zoneRefArr) false
          else !mayBeNonHeap.contains(arrCls)
        case _ => false
      }
      def isOffHeapOnlyTypeLocal(ty: nir.Type): Boolean = ty match {
        case nir.Type.Ref(name, _, _) => offHeapOnly.contains(name)
        case _                        => false
      }
      def isEligibleHeapOnlyOwnerClass(c: Class): Boolean =
        !c.isSyntheticArray &&
          !c.isConstantModule &&
          !c.hasRuntimeSubclasses &&
          c.name != nir.Rt.Object.name &&
          c.name != nir.Rt.ClassName &&
          c.name != nir.Rt.StringName &&
          !specialInstantiatedClasses.contains(c.name) &&
          !boxCacheClasses.contains(c.name)

      val heapOnlyCandidates = mutable.ArrayBuffer.empty[nir.Global.Member]
      meta.analysis.infos.values.foreach {
        case cls: Class
            if isEligibleHeapOnlyOwnerClass(cls) &&
              cls.subclasses.forall(isEligibleHeapOnlyOwnerClass) =>
          cls.members.foreach {
            case fld: Field
                if isHelixReferenceType(fld.ty) &&
                  !isHeapOnlyTypeLocal(fld.ty) &&
                  !isOffHeapOnlyTypeLocal(fld.ty) &&
                  !fieldAddrTaken.contains(fld.name) &&
                  allFieldStores.get(fld.name).exists(_.nonEmpty) =>
              heapOnlyCandidates += fld.name
            case _ => ()
          }
        case _ => ()
      }

      if (heapOnlyCandidates.nonEmpty) {
        val entrySet = meta.analysis.entries.toSet
        val heapOnlyReturns = mutable.Set.empty[nir.Global]
        val heapOnlyParams = mutable.Set.empty[(nir.Global, Int)]
        val defnHeapOnlyLocals = mutable.Map.empty[nir.Global, Set[Long]]

        def isHeapOnlyVal(
            v: nir.Val,
            hoLocals: scala.collection.Set[Long]
        ): Boolean = v match {
          case nir.Val.Null | _: nir.Val.Zero => true
          case nir.Val.Local(id, ty)          =>
            isHeapOnlyTypeLocal(ty) || hoLocals.contains(id.id)
          case _ => false
        }

        def computeDefnHeapOnly(d: nir.Defn.Define): (Set[Long], Boolean) = {
          val ho = mutable.Set.empty[Long]
          val incoming =
            mutable.Map.empty[nir.Local, mutable.ArrayBuffer[Seq[nir.Val]]]
          val virtualMethods =
            mutable.Map.empty[Long, (nir.Type, nir.Sig)]
          def recordNext(nxt: nir.Next): Unit = nxt match {
            case nir.Next.Label(lbl, args) =>
              incoming.getOrElseUpdate(lbl, mutable.ArrayBuffer.empty) += args
            case nir.Next.Case(_, inner)   => recordNext(inner)
            case nir.Next.Unwind(_, inner) => recordNext(inner)
            case _                         => ()
          }
          d.insts.foreach {
            case nir.Inst.Jump(n)                              => recordNext(n)
            case nir.Inst.If(_, t, f)                          => recordNext(t); recordNext(f)
            case nir.Inst.Switch(_, df, cs)                    => recordNext(df); cs.foreach(recordNext)
            case nir.Inst.Let(id, nir.Op.Method(recv, sig), u) =>
              virtualMethods(id.id) = (recv.ty, sig)
              if (u != nir.Next.None) recordNext(u)
            case nir.Inst.Let(_, _, u) if u != nir.Next.None => recordNext(u)
            case nir.Inst.Throw(_, u) if u != nir.Next.None  => recordNext(u)
            case _                                           => ()
          }

          def isAllVirtualTargetsHO(recvTy: nir.Type, sig: nir.Sig): Boolean =
            recvTy match {
              case nir.Type.Ref(clsName, _, _) =>
                meta.analysis.infos.get(clsName) match {
                  case Some(scope: ScopeInfo) =>
                    val targets = meta.analysis.targets(scope, sig)
                    targets.nonEmpty && targets.forall(heapOnlyReturns.contains)
                  case _ => false
                }
              case _ => false
            }

          var pass = 0
          var passChanged = true
          var sawRet = false
          var allRetHO = true
          while (passChanged && pass < 4) {
            passChanged = false
            sawRet = false
            allRetHO = true
            var firstLabel = true
            d.insts.foreach {
              case nir.Inst.Label(lbl, params) =>
                if (firstLabel) {
                  firstLabel = false
                  params.zipWithIndex.foreach {
                    case (p, idx) =>
                      if (isHeapOnlyTypeLocal(p.ty) ||
                          heapOnlyParams.contains((d.name, idx))) {
                        if (ho.add(p.id.id)) passChanged = true
                      }
                  }
                } else if (params.nonEmpty) {
                  incoming.get(lbl).foreach { edges =>
                    if (edges.nonEmpty) {
                      params.zipWithIndex.foreach {
                        case (p, idx) =>
                          if (isHeapOnlyTypeLocal(p.ty) ||
                              edges.forall(a => idx < a.length && isHeapOnlyVal(a(idx), ho))) {
                            if (ho.add(p.id.id)) passChanged = true
                          }
                      }
                    }
                  }
                }
              case nir.Inst.Let(id, op, _) =>
                val prodHO = op match {
                  case nir.Op.Classalloc(_, None) | nir.Op.Arrayalloc(_, _, None) =>
                    true
                  case nir.Op.Classalloc(_, Some(_)) | nir.Op.Arrayalloc(_, _, Some(_)) =>
                    false
                  case nir.Op.Copy(v) =>
                    isHeapOnlyVal(v, ho)
                  case nir.Op.Conv(nir.Conv.Bitcast, _, v) =>
                    isHeapOnlyVal(v, ho)
                  case nir.Op.As(_, v) =>
                    isHeapOnlyVal(v, ho) || isHeapOnlyTypeLocal(op.resty)
                  case nir.Op.Fieldload(_, _, fname) =>
                    isHeapOnlyTypeLocal(op.resty) || heapOnlyFieldsSet.contains(fname)
                  case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                    allocCallFreshness(callee, args)._1 ||
                      heapOnlyReturns.contains(callee) ||
                      isHeapOnlyTypeLocal(op.resty)
                  case nir.Op.Call(_, nir.Val.Local(mId, _), _) =>
                    isHeapOnlyTypeLocal(op.resty) ||
                      virtualMethods.get(mId.id).exists {
                        case (recvTy, sig) => isAllVirtualTargetsHO(recvTy, sig)
                      }
                  case _ =>
                    isHeapOnlyTypeLocal(op.resty)
                }
                if (prodHO && ho.add(id.id)) passChanged = true
              case nir.Inst.Ret(v) =>
                sawRet = true
                if (!isHeapOnlyVal(v, ho)) allRetHO = false
              case _ => ()
            }
            pass += 1
          }
          (ho.toSet, sawRet && allRetHO)
        }

        val activeDirectDefns = allNonExternDefns.filter { d =>
          val owner = d.name.owner
          val sig = d.name.sig
          !escapedGlobals.contains(d.name) &&
            !entrySet.contains(d.name) &&
            directAllCalls.get(d.name).exists(_.nonEmpty) &&
            (sig.isCtor || (
              sig.isMethod &&
              !virtualMethodSigsHO.contains(sig) &&
              !dynProxySigsHO.contains(sig.toProxy) &&
              !owner.id.startsWith("scala.scalanative.runtime.")
            ))
        }
        val activeHOTrackNames = mutable.Set.empty[nir.Global]
        allNonExternDefns.foreach { d =>
          if (isHelixReferenceType(d.ty.ret) && !isHeapOnlyTypeLocal(d.ty.ret)) {
            activeHOTrackNames += d.name
          }
        }
        activeDirectDefns.foreach { d =>
          activeHOTrackNames += d.name
          directAllCalls(d.name).foreach { case (caller, _) => activeHOTrackNames += caller }
        }
        heapOnlyCandidates.foreach { fname =>
          allFieldStores.get(fname).foreach { stores =>
            stores.foreach { case (dName, _, _) => activeHOTrackNames += dName }
          }
        }
        val hoDefnsToTrack = allNonExternDefns.filter(d => activeHOTrackNames.contains(d.name))

        var hoRound = 0
        var hoChanged = true
        while (hoChanged && hoRound < 8) {
          hoChanged = false
          hoDefnsToTrack.foreach { d =>
            val (hoSet, isRetHO) = computeDefnHeapOnly(d)
            val prev = defnHeapOnlyLocals.getOrElse(d.name, Set.empty)
            val merged = prev ++ hoSet
            if (merged.size > prev.size) {
              defnHeapOnlyLocals(d.name) = merged
              hoChanged = true
            }
            if (isRetHO && isHelixReferenceType(d.ty.ret) &&
                !isHeapOnlyTypeLocal(d.ty.ret) &&
                heapOnlyReturns.add(d.name)) {
              hoChanged = true
            }
          }
          activeDirectDefns.foreach { d =>
            val calls = directAllCalls(d.name)
            val params = d.insts.headOption match {
              case Some(nir.Inst.Label(_, ps)) => ps
              case _                           => Seq.empty
            }
            val startIdx = if (isCtorGlobal(d.name)) 1 else 0
            var idx = startIdx
            while (idx < params.length) {
              val pTy = params(idx).ty
              val key = (d.name, idx)
              if (isHelixReferenceType(pTy) &&
                  !isHeapOnlyTypeLocal(pTy) &&
                  !heapOnlyParams.contains(key)) {
                val allPassHO = calls.forall {
                  case (callerName, callArgs) =>
                    idx < callArgs.length && {
                      val callerHO =
                        defnHeapOnlyLocals.getOrElse(callerName, Set.empty)
                      isHeapOnlyVal(callArgs(idx), callerHO)
                    }
                }
                if (allPassHO && heapOnlyParams.add(key)) {
                  hoChanged = true
                }
              }
              idx += 1
            }
          }
          heapOnlyCandidates.foreach { fname =>
            if (!heapOnlyFieldsSet.contains(fname)) {
              val stores = allFieldStores(fname)
              val allStoresHO = stores.nonEmpty && stores.forall {
                case (defnName, _, storedVal) =>
                  val defnHO = defnHeapOnlyLocals.getOrElse(defnName, Set.empty)
                  isHeapOnlyVal(storedVal, defnHO)
              }
              if (allStoresHO && heapOnlyFieldsSet.add(fname)) {
                hoChanged = true
              }
            }
          }
          hoRound += 1
        }
      }
    }

    // -------------------------------------------------------------------------
    // Pass 5: Closed-world confinement analysis for methods whose Interflow-
    // refined return type is `BoxedPtr` while their declared signature returns
    // a supertype (e.g. `Function1.apply(Object): Object` for
    // `AtomicReferenceFieldUpdater` field-binding lambdas).
    //
    // Proves when NO caller in the closed-world program can observe the
    // returned `BoxedPtr` at a non-`Ptr` type and let it escape (every call
    // site either already carries a `BoxedPtr` return type or immediately
    // narrows/unboxes via `Op.As(BoxedPtr)` / `Op.Unbox(BoxedPtr)`). This
    // keeps `TrieMap` / `AtomicReferenceFieldUpdater` zero-overhead while
    // ensuring any escaping `AnyRef => AnyRef` / virtual `Ptr` return still
    // registers at `Inst.Ret`.
    // -------------------------------------------------------------------------
    val nonEscapingBoxedPtrRet = mutable.Set.empty[nir.Global]
    if (meta.platform.useHelixGCBarriers) {
      def isBoxedPtrTy(ty: nir.Type): Boolean = ty match {
        case nir.Type.Ref(name, _, _) => name == nir.Rt.BoxedPtr.name
        case _                        => false
      }
      @scala.annotation.tailrec
      def declaredRetTy(sig: nir.Sig, fallback: nir.Type): nir.Type =
        sig.unmangled match {
          case nir.Sig.Method(_, types, _) if types.nonEmpty => types.last
          case nir.Sig.Duplicate(of, _)                      => declaredRetTy(of, fallback)
          case _                                             => fallback
        }

      val candidates = mutable.ArrayBuffer.empty[nir.Defn.Define]
      val candidateNames = mutable.Set.empty[nir.Global]
      val candidateOwners = mutable.Set.empty[nir.Global.Top]
      val defnsByGlobal = mutable.Map.empty[nir.Global, nir.Defn.Define]
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define if !d.attrs.isExtern && d.insts.nonEmpty =>
          defnsByGlobal(d.name) = d
          if (isBoxedPtrTy(d.ty.ret) &&
              !isBoxedPtrTy(declaredRetTy(d.name.sig, d.ty.ret))) {
            candidates += d
            candidateNames += d.name
            candidateOwners += d.name.owner
          }
        case _ => ()
      }

      if (candidates.nonEmpty) {
        val methodSigsInvoked = mutable.Set.empty[nir.Sig]
        val dynProxySigs = mutable.Set.empty[nir.Sig]
        val directCallsToCand =
          mutable.Map.empty[nir.Global, mutable.ArrayBuffer[(nir.Defn.Define, Long, nir.Type)]]
        val directCallsByCallee =
          mutable.Map.empty[nir.Global, mutable.ArrayBuffer[(nir.Defn.Define, Long)]]
        val escapedCandGlobals = mutable.Set.empty[nir.Global]
        val escapedMemberGlobals = mutable.Set.empty[nir.Global]
        val ownerCreations =
          mutable.Map.empty[nir.Global.Top, mutable.ArrayBuffer[(nir.Defn.Define, Long)]]
        val ownerEscapedGlobal = mutable.Set.empty[nir.Global.Top]
        val fieldAddrTakenP5 = mutable.Set.empty[nir.Global.Member]
        val finalFieldLoads =
          mutable.Map.empty[nir.Global.Member, mutable.ArrayBuffer[(nir.Defn.Define, Long)]]

        val typeGeneratedSig: nir.Sig = nir.Sig.Generated("type").mangled
        def scanGlobalRef(g: nir.Global, isDirectCallTarget: Boolean): Unit = {
          if (!isDirectCallTarget && candidateNames.contains(g)) {
            escapedCandGlobals += g
          }
          g match {
            case m: nir.Global.Member =>
              if (!isDirectCallTarget && m.sig != typeGeneratedSig) {
                escapedMemberGlobals += m
              }
              if (candidateOwners.contains(m.owner) &&
                  m.sig != typeGeneratedSig &&
                  !(isDirectCallTarget && (m.sig.isCtor || candidateNames.contains(m)))) {
                ownerEscapedGlobal += m.owner
              }
            case _ => ()
          }
        }
        def scanValGlobals(v: nir.Val): Unit = v match {
          case nir.Val.Global(g, _)        => scanGlobalRef(g, isDirectCallTarget = false)
          case nir.Val.ArrayValue(_, vals) => vals.foreach(scanValGlobals)
          case nir.Val.StructValue(vals)   => vals.foreach(scanValGlobals)
          case nir.Val.Const(inner)        => scanValGlobals(inner)
          case _                           => ()
        }

        meta.analysis.defns.foreach {
          case d: nir.Defn.Define if !d.attrs.isExtern && d.insts.nonEmpty =>
            d.insts.foreach {
              case nir.Inst.Let(id, op, unw) =>
                op match {
                  case nir.Op.Method(recv, sig) =>
                    methodSigsInvoked += sig
                    scanValGlobals(recv)
                  case nir.Op.Dynmethod(recv, dynsig) =>
                    dynProxySigs += dynsig
                    scanValGlobals(recv)
                  case nir.Op.Field(obj, fname) =>
                    fieldAddrTakenP5 += fname
                    scanValGlobals(obj)
                  case nir.Op.Fieldload(_, obj, fname) =>
                    meta.analysis.infos.get(fname) match {
                      case Some(fld: Field) if fld.attrs.isFinal =>
                        finalFieldLoads
                          .getOrElseUpdate(fname, mutable.ArrayBuffer.empty) +=
                          ((d, id.id))
                      case _ => ()
                    }
                    scanValGlobals(obj)
                  case nir.Op.Classalloc(clsName, _) =>
                    if (candidateOwners.contains(clsName)) {
                      ownerCreations.getOrElseUpdate(clsName, mutable.ArrayBuffer.empty) +=
                        ((d, id.id))
                    }
                  case nir.Op.Lambda(desc, impl, captures) =>
                    val lCls = meta.lambdaClass(desc, impl.name).name
                    if (candidateOwners.contains(lCls)) {
                      ownerCreations.getOrElseUpdate(lCls, mutable.ArrayBuffer.empty) +=
                        ((d, id.id))
                    }
                    scanValGlobals(impl)
                    captures.foreach(scanValGlobals)
                  case nir.Op.Call(callTy, nir.Val.Global(callee, _), args) =>
                    if (candidateNames.contains(callee)) {
                      directCallsToCand
                        .getOrElseUpdate(callee, mutable.ArrayBuffer.empty) +=
                        ((d, id.id, callTy.ret))
                    }
                    if (defnsByGlobal.contains(callee)) {
                      directCallsByCallee
                        .getOrElseUpdate(callee, mutable.ArrayBuffer.empty) +=
                        ((d, id.id))
                    }
                    scanGlobalRef(callee, isDirectCallTarget = true)
                    args.foreach(scanValGlobals)
                  case other =>
                    val tr = new nir.Traverse {
                      override def onVal(v: nir.Val): Unit = {
                        scanValGlobals(v)
                        super.onVal(v)
                      }
                    }
                    tr.onOp(other)
                }
                if (unw != nir.Next.None) {
                  val tr = new nir.Traverse {
                    override def onVal(v: nir.Val): Unit = {
                      scanValGlobals(v)
                      super.onVal(v)
                    }
                  }
                  tr.onNext(unw)
                }
              case other =>
                val tr = new nir.Traverse {
                  override def onVal(v: nir.Val): Unit = {
                    scanValGlobals(v)
                    super.onVal(v)
                  }
                }
                tr.onInst(other)
            }
          case d: nir.Defn.Const => scanValGlobals(d.rhs)
          case d: nir.Defn.Var   => scanValGlobals(d.rhs)
          case _                 => ()
        }

        def valMentionsAny(v: nir.Val, ids: scala.collection.Set[Long]): Boolean = v match {
          case nir.Val.Local(id, _)        => ids.contains(id.id)
          case nir.Val.ArrayValue(_, vals) => vals.exists(valMentionsAny(_, ids))
          case nir.Val.StructValue(vals)   => vals.exists(valMentionsAny(_, ids))
          case nir.Val.Const(inner)        => valMentionsAny(inner, ids)
          case _                           => false
        }
        def nextMentionsAny(n: nir.Next, ids: scala.collection.Set[Long]): Boolean = {
          var found = false
          val tr = new nir.Traverse {
            override def onVal(v: nir.Val): Unit = {
              if (valMentionsAny(v, ids)) found = true
              super.onVal(v)
            }
          }
          tr.onNext(n)
          found
        }
        def opMentionsAny(op: nir.Op, ids: scala.collection.Set[Long]): Boolean = {
          var found = false
          val tr = new nir.Traverse {
            override def onVal(v: nir.Val): Unit = {
              if (valMentionsAny(v, ids)) found = true
              super.onVal(v)
            }
          }
          tr.onOp(op)
          found
        }
        def instMentionsAny(inst: nir.Inst, ids: scala.collection.Set[Long]): Boolean = {
          var found = false
          val tr = new nir.Traverse {
            override def onVal(v: nir.Val): Unit = {
              if (valMentionsAny(v, ids)) found = true
              super.onVal(v)
            }
          }
          tr.onInst(inst)
          found
        }

        def callResultStaysBoxedPtrOrSafe(caller: nir.Defn.Define, resId: Long): Boolean = {
          val aliases = mutable.Set[Long](resId)
          var grown = true
          while (grown) {
            grown = false
            caller.insts.foreach {
              case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Local(src, _)), _) if aliases.contains(src.id) =>
                if (aliases.add(id.id)) grown = true
              case _ => ()
            }
          }
          caller.insts.forall {
            case _: nir.Inst.Label        => true
            case nir.Inst.Let(_, op, unw) =>
              if (unw != nir.Next.None && nextMentionsAny(unw, aliases)) false
              else
                op match {
                  case nir.Op.Copy(nir.Val.Local(src, _)) if aliases.contains(src.id) =>
                    true
                  case nir.Op.As(ty, nir.Val.Local(src, _)) if aliases.contains(src.id) =>
                    isBoxedPtrTy(ty)
                  case nir.Op.Unbox(ty, nir.Val.Local(src, _)) if aliases.contains(src.id) =>
                    isBoxedPtrTy(ty)
                  case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, _, _) =>
                    true
                  case _: nir.Op.Is =>
                    true
                  case _ =>
                    !opMentionsAny(op, aliases)
                }
            case other =>
              !instMentionsAny(other, aliases)
          }
        }

        def isSuperclassOf(sub: Class, sup: nir.Global.Top): Boolean = {
          var cur: Option[Class] = Some(sub)
          while (cur.isDefined) {
            val c = cur.get
            if (c.name == sup) return true
            cur = c.parent
          }
          false
        }

        def ownerCtorDoesNotEscapeThis(
            ctor: nir.Defn.Define,
            ownerCls: Class,
            visited: Set[nir.Global] = Set.empty
        ): Boolean = {
          if (visited.contains(ctor.name)) return false
          val thisId = ctor.insts.headOption match {
            case Some(nir.Inst.Label(_, params)) if params.nonEmpty => params.head.id.id
            case _                                                  => return false
          }
          val aliases = mutable.Set[Long](thisId)
          var grown = true
          while (grown) {
            grown = false
            ctor.insts.foreach {
              case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Local(s, _)), _) if aliases.contains(s.id) =>
                if (aliases.add(id.id)) grown = true
              case nir.Inst.Let(id, nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(s, _)), _) if aliases.contains(s.id) =>
                if (aliases.add(id.id)) grown = true
              case nir.Inst.Let(id, nir.Op.As(_, nir.Val.Local(s, _)), _) if aliases.contains(s.id) =>
                if (aliases.add(id.id)) grown = true
              case _ => ()
            }
          }
          ctor.insts.forall {
            case _: nir.Inst.Label        => true
            case nir.Inst.Let(_, op, unw) =>
              if (unw != nir.Next.None && nextMentionsAny(unw, aliases)) false
              else
                op match {
                  case nir.Op.Copy(nir.Val.Local(s, _)) if aliases.contains(s.id)                      => true
                  case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(s, _)) if aliases.contains(s.id) => true
                  case nir.Op.As(_, nir.Val.Local(s, _)) if aliases.contains(s.id)                     => true
                  case nir.Op.Fieldstore(_, _, _, value)                                               =>
                    !valMentionsAny(value, aliases)
                  case nir.Op.Fieldload(_, _, _) =>
                    true
                  case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, _, _) | _: nir.Op.Is =>
                    true
                  case nir.Op.Call(_, nir.Val.Global(callee, _), args)
                      if args.nonEmpty && args.head.isInstanceOf[nir.Val.Local] &&
                        aliases.contains(args.head.asInstanceOf[nir.Val.Local].id.id) &&
                        !args.tail.exists(valMentionsAny(_, aliases)) =>
                    callee match {
                      case nir.Global.Member(cOwner, cSig) if cSig.isCtor && isSuperclassOf(ownerCls, cOwner) =>
                        cOwner == nir.Rt.Object.name ||
                          defnsByGlobal
                            .get(callee)
                            .exists(ownerCtorDoesNotEscapeThis(_, ownerCls, visited + ctor.name))
                      case _ => false
                    }
                  case _ =>
                    !opMentionsAny(op, aliases)
                }
            case nir.Inst.Ret(nir.Val.Unit) => true
            case other                      => !instMentionsAny(other, aliases)
          }
        }

        // Verify all uses of `aliases` where every virtual dispatch must match
        // `targetSig` and produce a non-escaping `BoxedPtr` result, tracking
        // transitive `final` non-address-taken field stores, direct non-escaped
        // helper/constructor calls, and direct-only private/helper getter returns.
        def checkAliasDispatchAndUses(
            defn: nir.Defn.Define,
            startId: Long,
            targetSig: nir.Sig,
            ownerCls: Class,
            confinedFieldsOut: mutable.Set[nir.Global.Member],
            visitedParams: Set[(nir.Global, Int)],
            visitedRetMethods: Set[nir.Global]
        ): Boolean = {
          val aliases = mutable.Set[Long](startId)
          var grown = true
          while (grown) {
            grown = false
            defn.insts.foreach {
              case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Local(s, _)), _) if aliases.contains(s.id) =>
                if (aliases.add(id.id)) grown = true
              case nir.Inst.Let(id, nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(s, _)), _) if aliases.contains(s.id) =>
                if (aliases.add(id.id)) grown = true
              case nir.Inst.Let(id, nir.Op.As(_, nir.Val.Local(s, _)), _) if aliases.contains(s.id) =>
                if (aliases.add(id.id)) grown = true
              case _ => ()
            }
          }
          // Pre-collect `Op.Method(alias, targetSig)` locals so we can verify
          // both the method pointer uses and the `Op.Call(_, mId, alias +: _)`
          // receiver argument cleanly.
          val verifiedMethodPtrs = mutable.Set.empty[Long]
          defn.insts.foreach {
            case nir.Inst.Let(id, nir.Op.Method(nir.Val.Local(recv, _), mSig), _) if aliases.contains(recv.id) && mSig == targetSig =>
              verifiedMethodPtrs += id.id
            case _ => ()
          }
          val methodPtrsValid = verifiedMethodPtrs.forall { mId =>
            val mSet = Set(mId)
            defn.insts.forall {
              case _: nir.Inst.Label                                                                                         => true
              case nir.Inst.Let(callResId, nir.Op.Call(callTy, nir.Val.Local(calleeId, _), args), unw) if calleeId.id == mId =>
                !nextMentionsAny(unw, mSet) &&
                  !args.exists(valMentionsAny(_, mSet)) &&
                  (isBoxedPtrTy(callTy.ret) || callResultStaysBoxedPtrOrSafe(defn, callResId.id))
              case nir.Inst.Let(_, op, unw) =>
                !nextMentionsAny(unw, mSet) && !opMentionsAny(op, mSet)
              case other =>
                !instMentionsAny(other, mSet)
            }
          }
          if (!methodPtrsValid) return false

          val localConfinedFields = mutable.Set.empty[nir.Global.Member]
          val allUsesOk = defn.insts.forall {
            case _: nir.Inst.Label        => true
            case nir.Inst.Let(_, op, unw) =>
              if (unw != nir.Next.None && nextMentionsAny(unw, aliases)) false
              else
                op match {
                  case nir.Op.Copy(nir.Val.Local(s, _)) if aliases.contains(s.id)                      => true
                  case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(s, _)) if aliases.contains(s.id) => true
                  case nir.Op.As(_, nir.Val.Local(s, _)) if aliases.contains(s.id)                     => true
                  case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, _, _) | _: nir.Op.Is                =>
                    true
                  case nir.Op.Method(nir.Val.Local(recv, _), mSig) if aliases.contains(recv.id) =>
                    mSig == targetSig
                  case nir.Op.Call(_, nir.Val.Local(mId, _), args)
                      if verifiedMethodPtrs.contains(mId.id) &&
                        args.nonEmpty && args.head.isInstanceOf[nir.Val.Local] &&
                        aliases.contains(args.head.asInstanceOf[nir.Val.Local].id.id) &&
                        !args.tail.exists(valMentionsAny(_, aliases)) =>
                    true
                  case nir.Op.Fieldstore(_, obj, fName, nir.Val.Local(vs, _)) if aliases.contains(vs.id) && !valMentionsAny(obj, aliases) =>
                    val isFinalNonAddrTaken =
                      !fieldAddrTakenP5.contains(fName) && (meta.analysis.infos.get(fName) match {
                        case Some(fld: Field) => fld.attrs.isFinal
                        case _                => false
                      })
                    if (isFinalNonAddrTaken) {
                      localConfinedFields += fName
                      true
                    } else false
                  case nir.Op.Call(_, nir.Val.Global(callee, _), args) if args.exists(valMentionsAny(_, aliases)) =>
                    callee match {
                      case nir.Global.Member(cOwner, cSig)
                          if cSig.isCtor && cOwner == ownerCls.name &&
                            args.head.isInstanceOf[nir.Val.Local] &&
                            aliases.contains(args.head.asInstanceOf[nir.Val.Local].id.id) &&
                            !args.tail.exists(valMentionsAny(_, aliases)) =>
                        defnsByGlobal
                          .get(callee)
                          .exists(ownerCtorDoesNotEscapeThis(_, ownerCls))
                      case nir.Global.Member(_, cSig)
                          if !cSig.isCtor ||
                            (!escapedMemberGlobals.contains(callee) &&
                            args.nonEmpty &&
                            !valMentionsAny(args.head, aliases)) =>
                        defnsByGlobal.get(callee).exists { calleeDefn =>
                          !calleeDefn.attrs.isExtern &&
                          !calleeDefn.attrs.isStub &&
                          (calleeDefn.insts.headOption match {
                            case Some(nir.Inst.Label(_, params)) =>
                              args.zipWithIndex.forall {
                                case (arg, idx) if valMentionsAny(arg, aliases) =>
                                  arg match {
                                    case nir.Val.Local(s, _) if aliases.contains(s.id) =>
                                      idx < params.length &&
                                        !visitedParams.contains((callee, idx)) &&
                                        visitedParams.size < 16 &&
                                        checkAliasDispatchAndUses(
                                          calleeDefn,
                                          params(idx).id.id,
                                          targetSig,
                                          ownerCls,
                                          localConfinedFields,
                                          visitedParams + ((callee, idx)),
                                          visitedRetMethods
                                        )
                                    case _ => false
                                  }
                                case _ => true
                              }
                            case _ => false
                          })
                        }
                      case _ => false
                    }
                  case _ =>
                    !opMentionsAny(op, aliases)
                }
            case nir.Inst.Ret(v) =>
              if (!valMentionsAny(v, aliases)) true
              else
                v match {
                  case nir.Val.Local(s, _) if aliases.contains(s.id) =>
                    !escapedMemberGlobals.contains(defn.name) &&
                      !defn.attrs.isExtern &&
                      !defn.attrs.isStub &&
                      !ExternalThreadEntry.shouldGuard(defn) &&
                      !(defn.name.sig.isMethod &&
                        (methodSigsInvoked.contains(defn.name.sig) ||
                        dynProxySigs.contains(defn.name.sig.toProxy))) &&
                      !visitedRetMethods.contains(defn.name) &&
                      visitedRetMethods.size < 16 &&
                      directCallsByCallee
                        .getOrElse(defn.name, mutable.ArrayBuffer.empty)
                        .forall {
                          case (callerDefn, callResId) =>
                            checkAliasDispatchAndUses(
                              callerDefn,
                              callResId,
                              targetSig,
                              ownerCls,
                              localConfinedFields,
                              visitedParams,
                              visitedRetMethods + defn.name
                            )
                        }
                  case _ => false
                }
            case other =>
              !instMentionsAny(other, aliases)
          }
          if (allUsesOk) {
            confinedFieldsOut ++= localConfinedFields
          }
          allUsesOk
        }

        candidates.foreach { d =>
          val directCallsOk = !escapedCandGlobals.contains(d.name) &&
            directCallsToCand
              .getOrElse(d.name, mutable.ArrayBuffer.empty)
              .forall {
                case (caller, resId, callRetTy) =>
                  isBoxedPtrTy(callRetTy) || callResultStaysBoxedPtrOrSafe(caller, resId)
              }
          if (directCallsOk) {
            val sig = d.name.sig
            val hasDyn = sig.isMethod && dynProxySigs.contains(sig.toProxy)
            val hasVirtual = sig.isMethod && methodSigsInvoked.contains(sig)
            if (!hasDyn && !hasVirtual) {
              nonEscapingBoxedPtrRet += d.name
            } else if (!hasDyn) {
              meta.analysis.infos.get(d.name.owner) match {
                case Some(ownerCls: Class)
                    if ownerCls.subclasses.isEmpty &&
                      !ownerCls.hasRuntimeSubclasses &&
                      !ownerCls.isModule &&
                      ownerCls.name != nir.Rt.Object.name &&
                      !cloneable.contains(ownerCls.name) &&
                      !ownerEscapedGlobal.contains(ownerCls.name) =>
                  val creations = ownerCreations.getOrElse(ownerCls.name, mutable.ArrayBuffer.empty)
                  val initialFields = mutable.Set.empty[nir.Global.Member]
                  val creationsOk = creations.nonEmpty && creations.forall {
                    case (creatorDefn, instId) =>
                      checkAliasDispatchAndUses(
                        creatorDefn,
                        instId,
                        sig,
                        ownerCls,
                        initialFields,
                        Set.empty,
                        Set.empty
                      )
                  }
                  if (creationsOk) {
                    val auditedFields = mutable.Set.empty[nir.Global.Member]
                    val workQueue = mutable.Queue.empty[nir.Global.Member]
                    initialFields.foreach { f =>
                      auditedFields += f
                      workQueue.enqueue(f)
                    }
                    var allFieldsSafe = true
                    while (workQueue.nonEmpty && allFieldsSafe) {
                      val fName = workQueue.dequeue()
                      if (auditedFields.size > 32 || fieldAddrTakenP5.contains(fName)) {
                        allFieldsSafe = false
                      } else {
                        val nextFields = mutable.Set.empty[nir.Global.Member]
                        val loadsOk = finalFieldLoads
                          .getOrElse(fName, mutable.ArrayBuffer.empty)
                          .forall {
                            case (loadDefn, loadId) =>
                              checkAliasDispatchAndUses(
                                loadDefn,
                                loadId,
                                sig,
                                ownerCls,
                                nextFields,
                                Set.empty,
                                Set.empty
                              )
                          }
                        if (!loadsOk) {
                          allFieldsSafe = false
                        } else {
                          nextFields.foreach { nf =>
                            if (auditedFields.add(nf)) {
                              workQueue.enqueue(nf)
                            }
                          }
                        }
                      }
                    }
                    if (allFieldsSafe) {
                      nonEscapingBoxedPtrRet += d.name
                    }
                  }
                case _ => ()
              }
            }
          }
        }
      }
    }

    // Closed-world acyclic entry-yieldpoint elision:
    // Eliding the entry block GC poll (while preserving ALL real CFG loop
    // backedge yieldpoints) unblocks LLVM `ShrinkWrap` on hot guard helpers
    // (avoiding callee-saved register spills on fast paths) and reduces LLVM
    // `InlineCost` penalty.
    //
    // Soundness / bounded-TTSP proof:
    //   `entryYieldElided` is partitioned into three strictly decreasing ranks
    //   (`rank0`, `rank1`, `rank2`) where every eligible method has
    //   `insts.length <= 256`, no unknown function-pointer or `Dynmethod` call,
    //   and no unknown C extern callback:
    //   - `rank0`: calls only `safepointFree` methods or non-callback externs.
    //   - `rank1`: calls only `safepointFree`, non-callback externs, or `rank0`.
    //   - `rank2`: independent set whose remaining non-`rank0`/`rank1` Scala
    //     callees all belong to `defaultYieldSet \ entryYieldElided` (locked in
    //     `mustKeepEntryYield` so they emit an entry yieldpoint).
    //   Any call-graph cycle cannot stay inside `safepointFree ∪ rank0 ∪ rank1 ∪ rank2`
    //   because ranks strictly decrease and `safepointFree` is acyclic.
    val entryYieldElided = mutable.Set.empty[nir.Global]
    locally {
      val allDefnsByName = mutable.Map.empty[nir.Global, nir.Defn.Define]
      val defaultYieldSet = mutable.Set.empty[nir.Global]
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define =>
          allDefnsByName(d.name) = d
          if (shouldGenerateGCYieldPoints(d)) {
            defaultYieldSet += d.name
          }
        case _ => ()
      }
      val neverElide: Set[nir.Global] = Set(
        Lower.throwNullPointer,
        Lower.throwOutOfBounds,
        Lower.throwClassCast,
        Lower.throwDivisionByZero,
        Lower.throwUndefined,
        Lower.throwNoSuchMethod
      )
      def isNonCallbackEntryYieldExtern(callee: nir.Global): Boolean =
        externName(callee).exists { nm =>
          nm.startsWith("scalanative_GC_") ||
          nm.startsWith("scalanative_atomic_") ||
          nm.startsWith("llvm.") ||
          nm == "memcpy" || nm == "memmove" || nm == "memset" ||
          nm == "memcmp" || nm == "memchr" || nm == "strlen" ||
          nm == "scalanative_throw" ||
          nm == "scalanative_dyndispatch" ||
          nm == "scalanative_itable_find" ||
          nm == "scalanative_Exception_onCatch" ||
          nm == "scalanative_StackOverflowGuards_check" ||
          nm == "scalanative_StackOverflowGuards_poll"
        }
      def resolveVirtualTargets(
          recvTy: nir.Type,
          sig: nir.Sig
      ): Option[Seq[nir.Global]] = recvTy match {
        case nir.Type.Ref(name, exact, _) =>
          if (exact) {
            meta.analysis.infos.get(name) match {
              case Some(cls: Class) =>
                Some(cls.resolve(sig).toSeq)
              case _ => None
            }
          } else if (name == nir.Rt.Object.name) {
            None
          } else {
            meta.analysis.infos.get(name) match {
              case Some(cls: Class) =>
                if (cls.hasRuntimeSubclasses) None
                else {
                  val targets = mutable.Set.empty[nir.Global]
                  if (cls.allocated || cls.isSyntheticArray) {
                    cls.resolve(sig).foreach(targets += _)
                  }
                  var ok = true
                  val subIt = cls.subclasses.iterator
                  while (subIt.hasNext && ok) {
                    val sub = subIt.next()
                    if (sub.hasRuntimeSubclasses) ok = false
                    else if (sub.allocated || sub.isSyntheticArray) {
                      sub.resolve(sig).foreach(targets += _)
                      if (targets.size > 256) ok = false
                    }
                  }
                  if (ok) Some(targets.toSeq) else None
                }
              case Some(trt: Trait) =>
                val targets = mutable.Set.empty[nir.Global]
                var ok = true
                val impIt = trt.implementors.iterator
                while (impIt.hasNext && ok) {
                  val sub = impIt.next()
                  if (sub.hasRuntimeSubclasses) ok = false
                  else if (sub.allocated || sub.isSyntheticArray) {
                    sub.resolve(sig).foreach(targets += _)
                    if (targets.size > 32) ok = false
                  }
                }
                if (ok) Some(targets.toSeq) else None
              case _ => None
            }
          }
        case _ => None
      }

      val eligible = mutable.ArrayBuffer.empty[(nir.Defn.Define, Set[nir.Global])]
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define
            if d.insts.nonEmpty &&
              d.insts.length <= 256 &&
              !d.attrs.isExtern &&
              !d.attrs.isStub &&
              !neverElide.contains(d.name) &&
              defaultYieldSet.contains(d.name) &&
              !ExternalThreadEntry.shouldGuard(d) &&
              !shouldGenerateStackOverflowChecks(d) &&
              !meta.analysis.references.isSelfRecursive(d.name) =>
          val methodPtrTargets = mutable.LongMap.empty[Seq[nir.Global]]
          var ok = true
          // Pass 1: resolve virtual method pointers and copy/bitcast aliases.
          d.insts.foreach {
            case nir.Inst.Let(id, nir.Op.Method(recv, sig), _) if ok =>
              resolveVirtualTargets(recv.ty, sig) match {
                case Some(ts) => methodPtrTargets(id.id) = ts
                case None     => ok = false
              }
            case nir.Inst.Let(_, _: nir.Op.Dynmethod, _) =>
              ok = false
            case _ => ()
          }
          if (ok && methodPtrTargets.nonEmpty) {
            var ch = true
            while (ch) {
              ch = false
              d.insts.foreach {
                case nir.Inst.Let(id, nir.Op.Copy(nir.Val.Local(src, _)), _)
                    if !methodPtrTargets.contains(id.id) &&
                      methodPtrTargets.contains(src.id) =>
                  methodPtrTargets(id.id) = methodPtrTargets(src.id)
                  ch = true
                case nir.Inst.Let(
                      id,
                      nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(src, _)),
                      _
                    )
                    if !methodPtrTargets.contains(id.id) &&
                      methodPtrTargets.contains(src.id) =>
                  methodPtrTargets(id.id) = methodPtrTargets(src.id)
                  ch = true
                case _ => ()
              }
            }
          }
          val callees = mutable.Set.empty[nir.Global]
          def recordScalaCallee(target: nir.Global): Unit = {
            if (target == d.name) {
              ok = false
            } else if (isSafepointFreeIntrinsic(target) ||
                safepointFree.contains(target) ||
                isNonCallbackEntryYieldExtern(target)) {
              ()
            } else if (defaultYieldSet.contains(target)) {
              callees += target
            } else {
              ok = false
            }
          }
          def recordModuleInit(clsName: nir.Global): Unit =
            meta.analysis.infos.get(clsName) match {
              case Some(cls: Class) if cls.isConstantModule => ()
              case Some(cls: Class)                         =>
                val ctor = cls.name.member(nir.Sig.Ctor(Nil))
                recordScalaCallee(ctor)
              case _ => ok = false
            }
          val it = d.insts.iterator
          while (it.hasNext && ok) {
            it.next() match {
              case nir.Inst.Let(_, op, _) =>
                op match {
                  case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
                    recordScalaCallee(callee)
                  case nir.Op.Call(_, nir.Val.Local(fnId, _), _) =>
                    methodPtrTargets.get(fnId.id) match {
                      case Some(targets) => targets.foreach(recordScalaCallee)
                      case None          => ok = false
                    }
                  case nir.Op.Call(_, _, _) =>
                    ok = false
                  case nir.Op.Module(clsName) =>
                    recordModuleInit(clsName)
                  case op @ (_: nir.Op.Is | _: nir.Op.As) if !isSafepointFreeIsOrAs(op) =>
                    recordScalaCallee(Lower.isAssignableFrom)
                  case nir.Op.Arraystore(ty, _, _, _) if isHelixReferenceType(ty) =>
                    if (allDefnsByName.contains(Lower.isAssignableFrom)) {
                      recordScalaCallee(Lower.isAssignableFrom)
                    }
                  case nir.Op.Box(bty, _) =>
                    Lower.BoxTo.get(bty) match {
                      case Some(h) => recordScalaCallee(h)
                      case None    => ok = false
                    }
                  case nir.Op.Unbox(bty, _) =>
                    Lower.UnboxTo.get(bty) match {
                      case Some(h) => recordScalaCallee(h)
                      case None    => ok = false
                    }
                  case nir.Op.Arrayalloc(ty, init, zoneOpt) =>
                    val (primMap, objFallback, typedHelper) =
                      if (init.isInstanceOf[nir.Val.ArrayValue]) {
                        (Lower.arraySnapshot, Lower.arraySnapshot(nir.Rt.Object), Lower.typedArraySnapshot)
                      } else if (zoneOpt.isDefined) {
                        (Lower.arrayZoneAlloc, Lower.arrayZoneAlloc(nir.Rt.Object), Lower.typedArrayZoneAlloc)
                      } else {
                        (Lower.arrayHeapAlloc, Lower.arrayHeapAlloc(nir.Rt.Object), Lower.typedArrayHeapAlloc)
                      }
                    primMap.get(ty) match {
                      case Some(helper) =>
                        recordModuleInit(helper.owner)
                        recordScalaCallee(helper)
                      case None =>
                        if (allDefnsByName.contains(objFallback)) {
                          recordModuleInit(objFallback.owner)
                          recordScalaCallee(objFallback)
                        }
                        if (allDefnsByName.contains(typedHelper)) {
                          recordModuleInit(typedHelper.owner)
                          recordScalaCallee(typedHelper)
                        }
                    }
                  case _ => ()
                }
              case _ => ()
            }
          }
          if (ok) {
            eligible += ((d, callees.toSet))
          }
        case _ => ()
      }

      // Bottom-up acyclic rank assignment (`rank 0..3`, max elided chain = 4):
      // Any callee `c` not in `eligibleNames` belongs to
      // `defaultYieldSet \ eligibleNames` (e.g. `neverElide` throw helpers,
      // large methods, or recursive methods) and is permanently guaranteed to
      // emit an entry yieldpoint, so it does not block lower ranks.
      val eligibleNames: Set[nir.Global] = eligible.iterator.map(_._1.name: nir.Global).toSet
      val ranked = mutable.Set.empty[nir.Global]
      var rankRound = 0
      while (rankRound < 4) {
        val addedThisRound = mutable.ArrayBuffer.empty[nir.Global]
        eligible.foreach {
          case (d, cs)
              if !ranked.contains(d.name) &&
                cs.forall(c => !eligibleNames.contains(c) || ranked.contains(c)) =>
            addedThisRound += d.name
          case _ => ()
        }
        if (addedThisRound.isEmpty) {
          rankRound = 4
        } else {
          addedThisRound.foreach { g =>
            ranked += g
            entryYieldElided += g
          }
          rankRound += 1
        }
      }
      // Final independent-set pass for remaining eligible methods (mutually-
      // calling pairs or depth >= 5), sorted ascending by NIR instruction count
      // so compact hot guard/write helpers take priority.
      val mustKeepEntryYield = mutable.Set.empty[nir.Global]
      val remaining = eligible
        .filter { case (d, _) => !ranked.contains(d.name) }
        .sortBy { case (d, _) => d.insts.length }
      remaining.foreach {
        case (d, cs) =>
          val unrankedCallees = cs.filter(c => eligibleNames.contains(c) && !ranked.contains(c))
          if (unrankedCallees.size <= 32 &&
              !mustKeepEntryYield.contains(d.name) &&
              unrankedCallees.forall(c => !entryYieldElided.contains(c))) {
            entryYieldElided += d.name
            unrankedCallees.foreach(mustKeepEntryYield += _)
          }
      }
    }

    // Compensatory LLVM `inlinehint` (+100 inline cost headroom, not forced
    // `alwaysinline`) for originally-compact non-recursive `MayInline` methods
    // (`<= 64` pre-lowering NIR instructions, `<= 80` when entry yieldpoint is
    // also elided, or `<= 160` total with `<= 48` hot-path instructions outside
    // cold never-returning throw blocks) so Helix barrier expansion does not
    // starve LLVM's inliner on compact guard/helper methods.
    def fastPathInstCount(d: nir.Defn.Define): Int = {
      val cfg = nir.ControlFlow.Graph(d.insts)
      val cold = mutable.HashSet.empty[nir.ControlFlow.Block]
      val work = mutable.ArrayBuffer.empty[nir.ControlFlow.Block]
      cfg.all.foreach { b =>
        val insts = b.insts
        val isCold = insts.nonEmpty && ((insts.last match {
          case _: nir.Inst.Throw | _: nir.Inst.Unreachable => true
          case _                                           => false
        }) || insts.exists {
          case nir.Inst.Let(_, nir.Op.Call(ty, _, _), _) =>
            ty.ret == nir.Type.Nothing
          case _ => false
        })
        if (isCold) {
          cold += b
          work += b
        }
      }
      var wi = 0
      while (wi < work.length) {
        val b = work(wi)
        wi += 1
        b.inEdges.foreach { e =>
          if (!e.next.isInstanceOf[nir.Next.Unwind]) {
            val pred = e.from
            if (!cold.contains(pred) &&
                pred.outEdges.exists(oe => !oe.next.isInstanceOf[nir.Next.Unwind]) &&
                pred.outEdges.forall(oe => oe.next.isInstanceOf[nir.Next.Unwind] || cold.contains(oe.to))) {
              cold += pred
              work += pred
            }
          }
        }
      }
      var count = 0
      cfg.all.foreach { b =>
        if (!cold.contains(b)) count += b.insts.size
      }
      count
    }

    val compactInline = mutable.Set.empty[nir.Global]
    if (meta.config.optimize) {
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define
            if d.insts.nonEmpty &&
              !d.attrs.isExtern &&
              !d.attrs.isStub &&
              d.attrs.inlineHint == nir.Attr.MayInline &&
              d.attrs.opt != nir.Attr.NoOpt &&
              d.attrs.targetFeatures.isEmpty &&
              !d.name.sig.isGenerated &&
              !ExternalThreadEntry.shouldGuard(d) &&
              !meta.analysis.references.isSelfRecursive(d.name) &&
              d.insts.exists(_.isInstanceOf[nir.Inst.Ret]) &&
              (d.insts.length <= 64 ||
              (d.insts.length <= 80 && entryYieldElided.contains(d.name)) ||
              (d.insts.length <= 160 && fastPathInstCount(d) <= 48)) =>
          compactInline += d.name
        case _ => ()
      }
    }

    // Compact acyclic leaf methods (<= 48 pre-lowering NIR insts, zero loops,
    // zero unwinds, zero allocations/throws, and no calls other than
    // safepoint-free intrinsics/callees). Used by `HelixColdOutliner` to
    // recognize fast-path predicates such as `hasCapacity` without weakening
    // bounded TTSP.
    def isLeafFastBody(insts: Seq[nir.Inst]): Boolean = {
      val seenLabels = mutable.LongMap.empty[Unit]
      val it = insts.iterator
      while (it.hasNext) {
        it.next() match {
          case nir.Inst.Label(id, _) =>
            seenLabels(id.id) = ()
          case nir.Inst.Let(_, op, unwind) =>
            if (unwind ne nir.Next.None) return false
            op match {
              case nir.Op.Call(_, nir.Val.Global(callee, _), _) =>
                if (!(isSafepointFreeIntrinsic(callee) || safepointFree.contains(callee))) {
                  return false
                }
              case _: nir.Op.Call | _: nir.Op.Classalloc | _: nir.Op.Arrayalloc | _: nir.Op.Box | _: nir.Op.Unbox | _: nir.Op.Module | _: nir.Op.Method |
                  _: nir.Op.Dynmethod | _: nir.Op.As | _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Stackalloc | _: nir.Op.Lambda |
                  _: nir.Op.Fence | _: nir.Op.Atomic =>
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
          case _: nir.Inst.Ret => ()
          case _               => return false
        }
      }
      true
    }

    val leafFast = mutable.Set.empty[nir.Global]
    if (meta.config.optimize) {
      meta.analysis.defns.foreach {
        case d: nir.Defn.Define
            if d.insts.nonEmpty &&
              d.insts.length <= 48 &&
              !d.attrs.isExtern &&
              !d.attrs.isStub &&
              d.attrs.opt != nir.Attr.NoOpt &&
              d.attrs.targetFeatures.isEmpty &&
              !d.hasUnwind &&
              !d.hasStackalloc &&
              !ExternalThreadEntry.shouldGuard(d) &&
              !meta.analysis.references.isSelfRecursive(d.name) &&
              d.insts.exists(_.isInstanceOf[nir.Inst.Ret]) &&
              isLeafFastBody(d.insts) =>
          leafFast += d.name
        case _ => ()
      }
    }

    new HelixLoweringAnalysis(
      nonHeapClasses = nonHeap.toSet,
      mayBeNonHeapTypes = mayBeNonHeap.toSet,
      hasZoneAllocatedRefArray = zoneRefArr,
      hasCustomOffHeapObjects = hasCustomOffHeapObj,
      hasOffHeapDynamicObjects = hasCustomOffHeapObj || hasZoneAllocatedObj || zoneRefArr,
      offHeapOnlyTypes = offHeapOnly.toSet,
      immortalOrOffHeapTypes = immortalOrOffHeap.toSet,
      nonLoadAllocatedClasses = nonLoadAllocated.toSet,
      cloneableClasses = cloneable,
      safepointFreeMethods = safepointFree.toSet,
      readOnlySafepointFreeMethods = readOnlySafepointFree.toSet,
      readOnlyNonAcquireSafepointFreeMethods = readOnlyNonAcquireSafepointFree.toSet,
      freshSatbFreeReturnMethods = freshSatbRet.toSet,
      freshYoungReturnMethods = freshYoungRet.toSet,
      definitelyNonNullFields = nonNullFields.toSet,
      heapOnlyFields = heapOnlyFieldsSet.toSet,
      nonEscapingBoxedPtrRetMethods = nonEscapingBoxedPtrRet.toSet,
      offHeapRawPtrEscapingClasses = offHeapPinnedClasses.toSet,
      entryYieldElidedMethods = entryYieldElided.toSet,
      compactInlineCandidates = compactInline.toSet,
      leafFastCallees = leafFast.toSet
    )
  }
}
