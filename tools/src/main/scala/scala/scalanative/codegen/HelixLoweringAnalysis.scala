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
    val freshSatbFreeReturnMethods: Set[nir.Global],
    val freshYoungReturnMethods: Set[nir.Global]
) {
  def isSafepointFreeCallee(callee: nir.Global): Boolean =
    HelixLoweringAnalysis.isSafepointFreeIntrinsic(callee) ||
      safepointFreeMethods.contains(callee)

  def isReadOnlySafepointFreeCallee(callee: nir.Global): Boolean =
    HelixLoweringAnalysis.isReadOnlySafepointFreeIntrinsic(callee) ||
      readOnlySafepointFreeMethods.contains(callee)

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
    freshSatbFreeReturnMethods = Set.empty,
    freshYoungReturnMethods = Set.empty
  )

  def allocCallFreshness(
      callee: nir.Global,
      args: Seq[nir.Val]
  ): (Boolean, Boolean) = {
    val _ = args
    externName(callee) match {
      case Some("scalanative_GC_alloc_small") | Some("scalanative_GC_alloc") | Some("scalanative_GC_alloc_array") | Some("scalanative_GC_alloc_large") | Some(
            "scalanative_GC_helix_copy_of_refs"
          ) =>
        // All non-TLAB/Humongous reference allocations pre-dirty cards inside
        // `recordAllocationPublish` before returning, so initializing stores
        // prior to the next safepoint elide both SATB and Card barriers.
        (true, true)
      case _ =>
        (false, false)
    }
  }

  def isReadOnlySafepointFreeIntrinsic(callee: nir.Global): Boolean =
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

  def isSafepointFreeIntrinsic(callee: nir.Global): Boolean =
    isReadOnlySafepointFreeIntrinsic(callee) ||
      externName(callee).exists { name =>
        name == "scalanative_GC_helix_arraycopy_refs" ||
        name == "scalanative_GC_helix_clone_barrier" ||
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

  /** True iff `Op.Arrayalloc` returns a fresh (`>= TAMS`) un-safepointed Young or pre-dirtied array. Under compressed references, reference-array literal
   *  snapshots (`ArrayValue`) lower to `ObjectArray.snapshot`'s `while` loop, which carries a backedge GC safepoint poll after allocating and partially
   *  populating the array, so the returned array MUST NOT elide subsequent SATB or card write barriers.
   */
  def isFreshArrayAlloc(op: nir.Op.Arrayalloc)(implicit meta: Metadata): Boolean =
    op.zone.isEmpty && !(
      meta.usesCompressedRefs &&
        op.init.isInstanceOf[nir.Val.ArrayValue] &&
        !op.ty.isInstanceOf[nir.Type.PrimitiveKind]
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
      case _: nir.Op.Fieldload | _: nir.Op.Fieldstore | _: nir.Op.Field | _: nir.Op.Load | _: nir.Op.Store | _: nir.Op.Fence | _: nir.Op.Elem |
          _: nir.Op.Extract | _: nir.Op.Insert | _: nir.Op.Conv | _: nir.Op.Bin | _: nir.Op.Comp | _: nir.Op.Copy | _: nir.Op.Arrayload | _: nir.Op.Arraystore |
          _: nir.Op.Arraylength | _: nir.Op.SizeOf | _: nir.Op.AlignmentOf | _: nir.Op.Var | _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Stackalloc |
          _: nir.Op.Method =>
        true
      case _ => false
    }
  }

  def isHeapWriteOp(op: nir.Op): Boolean = op match {
    case _: nir.Op.Fieldstore | _: nir.Op.Store | _: nir.Op.Arraystore => true
    case _                                                             => false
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
    // Static constant modules, java.lang.Class RTTIs, and static string
    // literals reside outside the GC heap. Static ByteArray/CharArray backing
    // arrays of string literals also live in `__sn_strings`, so mark them in
    // `mayBeNonHeap` (for compressed-ref decode/encode) without polluting
    // `nonHeap` (they have no mutable reference fields). Runtime-initialized
    // modules (`!cls.isConstantModule`) are allocated in the GC heap via
    // `scalanative_GC_helix_alloc_immortal` (unless explicitly zone-allocated
    // below), so writes to their own `var` fields safely use the branchless
    // 2-instruction `cardTableBias` fast path.
    meta.analysis.infos.values.foreach {
      case cls: Class
          if (cls.isModule && cls.isConstantModule) ||
            cls.name == nir.Rt.ClassName ||
            cls.name == nir.Rt.StringName =>
        markNonHeapWithAncestors(cls)
      case cls: Class if cls.name == Lower.ByteArrayName || cls.name == Lower.CharArrayName =>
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
    def analyzeSafepointFree(d: nir.Defn.Define): (Boolean, Boolean) = {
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
                  else if (readOnly &&
                      !(isReadOnlySafepointFreeIntrinsic(callee) ||
                        readOnlySafepointFree.contains(callee))) {
                    readOnly = false
                  }
                case _ =>
                  if (!isSafepointFreePrimitiveOp(op)) ok = false
                  else if (readOnly && isHeapWriteOp(op)) {
                    readOnly = false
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
      (ok, ok && readOnly)
    }
    locally {
      var sfRound = 0
      var sfChanged = true
      while (sfChanged && sfRound < 6) {
        sfChanged = false
        safepointFreeCandidates.foreach { d =>
          if (!readOnlySafepointFree.contains(d.name)) {
            val (isSf, isRo) = analyzeSafepointFree(d)
            if (isSf && safepointFree.add(d.name)) sfChanged = true
            if (isRo && readOnlySafepointFree.add(d.name)) sfChanged = true
          }
        }
        sfRound += 1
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
                  if (!isModuleLoadClassAlloc(cls, d.name))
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
                case _: nir.Op.Fieldload | _: nir.Op.Fieldstore | _: nir.Op.Field | _: nir.Op.Load | _: nir.Op.Store | _: nir.Op.Elem | _: nir.Op.Conv |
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
      freshSatbFreeReturnMethods = freshSatbRet.toSet,
      freshYoungReturnMethods = freshYoungRet.toSet
    )
  }
}
