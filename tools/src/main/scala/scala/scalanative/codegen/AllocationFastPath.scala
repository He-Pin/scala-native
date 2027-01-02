// scalafmt: { maxColumn = 120 }
package scala.scalanative
package codegen

import scala.collection.mutable

import scala.scalanative.build.{Discover, GC, Mode, NativeConfig}
import scala.scalanative.linker.{ClassRef, ReachabilityAnalysis}
import scala.scalanative.nir.ControlFlow.{Block, Graph}

/** Bump allocation of Immix, Commix, and Helix generated inline.
 *    - Immix/Commix: the mutator thread starts with its allocator, and object
 *      metadata is a byte at `address / 16` from `objectMetaBase` (checked by
 *      `gc/immix_commix/AllocationFastPath.h`).
 *    - Helix: `helixCurrentTlab_storage` points to the current thread's
 *      `HelixAllocBuffer` (or `helixEmptyTlabSentinel` where `cursor == limit
 *      == 0` when unattached). TLAB slices are pre-zeroed and anchor-marked in
 *      `allocBitmap` on refill, so the inline fast path needs zero bitmap RMWs
 *      (checked by `gc/helix/HelixAllocationFastPath.h`).
 */
private[scalanative] object AllocationFastPath {
  val CurrentMutatorThreadName = Extern("currentMutatorThread")
  private val CurrentMutatorThread = nir.Val.Global(CurrentMutatorThreadName, nir.Type.Ptr)

  val HelixCurrentTlabName = Extern("helixCurrentTlab_storage")
  private val HelixCurrentTlab = nir.Val.Global(HelixCurrentTlabName, nir.Type.Ptr)

  // The address of a thread-local, LLVM hoists it like a load of a constant
  val ThreadLocalAddressName = Extern("llvm.threadlocal.address.p0")
  private val ThreadLocalAddress = nir.Val.Global(ThreadLocalAddressName, nir.Type.Ptr)
  private val ThreadLocalAddressSig = nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr)

  // As the C fast path, prefetch the memory after the object
  private val PrefetchName = Extern("llvm.prefetch.p0")
  private val Prefetch = nir.Val.Global(PrefetchName, nir.Type.Ptr)
  private val PrefetchSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Int, nir.Type.Int, nir.Type.Int), nir.Type.Unit)

  // The fast path is likely, as UNLIKELY marks the slow one in C
  private val ExpectName = Extern("llvm.expect.i1")
  private[codegen] val Expect = nir.Val.Global(ExpectName, nir.Type.Ptr)
  private[codegen] val ExpectSig = nir.Type.Function(Seq(nir.Type.Bool, nir.Type.Bool), nir.Type.Bool)

  private final val AllocatorOffset = 0
  private final val ObjectMetaBaseOffset = 0
  private final val CursorOffset = 8
  private final val LimitOffset = 16
  private final val AlignmentShift = 4
  private final val Alignment = 1 << AlignmentShift
  private final val Allocated = 2
  private final val PrefetchDistance = 36 * 8
  private final val MaxSize = Lower.LARGE_OBJECT_MIN_SIZE

  private final val HelixCursorOffset = 0
  private final val HelixLimitOffset = 8
  // Must stay in sync with `HELIX_YOUNG_LEAF_MIN_BYTES` in `HelixConstants.h`.
  private[codegen] final val HelixYoungLeafMinBytes = 512

  private final val CDefine = "SCALANATIVE_INLINE_ALLOC"
  private final val HelixCDefine = "SCALANATIVE_HELIX_INLINE_ALLOC"

  /** What the generated code relies on, the GC checks each value */
  private val layout = Seq(
    "MUTATOR_THREAD_ALLOCATOR" -> AllocatorOffset,
    "ALLOCATOR_OBJECT_META_BASE" -> ObjectMetaBaseOffset,
    "ALLOCATOR_CURSOR" -> CursorOffset,
    "ALLOCATOR_LIMIT" -> LimitOffset,
    "ALIGNMENT" -> Alignment,
    "OBJECT_ALLOCATED" -> Allocated,
    "MAX_SIZE" -> MaxSize
  )

  private[codegen] def helixAlignment(config: NativeConfig): Int =
    CompressedReferences
      .shiftFor(config)
      .map(s => math.max(8, 1 << s))
      .getOrElse(8)

  private def helixLayout(config: NativeConfig): Seq[(String, Int)] = Seq(
    "CURSOR" -> HelixCursorOffset,
    "LIMIT" -> HelixLimitOffset,
    "ALIGNMENT" -> helixAlignment(config),
    "MAX_SIZE" -> MaxSize
  )

  /** release-fast and release-full builds with Immix, Commix, or Helix on 64-bit targets, unless the GC checks its
   *  allocations (release-size keeps the call: the fast path adds code to each allocation). Programs that suspend
   *  continuations with multithreading keep the call: a resumed frame can run on another thread than the one it read
   *  the thread-local from.
   *
   *  Helix with precise stack roots keeps the call as well: the raw cursor would be a root without an object. There
   *  `HelixStatepointPlugin` expands the calls after LLVM optimized the code, see `HelixStatepointGate.useInlineAllocs`.
   */
  def isUsed(config: NativeConfig, analysis: ReachabilityAnalysis.Result): Boolean = {
    def threadLocalIsSafe =
      !config.multithreadingSupport ||
        !analysis.usesContinuations && Discover.features.threadLocalAddress(config).isAvailable
    (config.gc == GC.Immix || config.gc == GC.Commix || config.gc == GC.Helix) &&
      !(config.gc == GC.Helix && HelixStatepointGate.isPreciseStatepointMode(useHelixGCBarriers = true)) &&
      !config.is32BitPlatform &&
      (config.mode == Mode.ReleaseFast || config.mode == Mode.ReleaseFull) &&
      !assertsAllocations(config.compileOptions ++ config.cOptions) &&
      threadLocalIsSafe
  }

  // -DGC_ASSERTIONS[=value], also split as -D GC_ASSERTIONS
  private def assertsAllocations(options: Seq[String]): Boolean = {
    def isAssertions(define: String) = define == "GC_ASSERTIONS" || define.startsWith("GC_ASSERTIONS=")
    options.exists(o => o.startsWith("-D") && isAssertions(o.drop(2))) ||
      options.zip(options.drop(1)).exists { case (flag, define) => flag == "-D" && isAssertions(define) }
  }

  def compileOptions(config: NativeConfig, analysis: ReachabilityAnalysis.Result): Seq[String] =
    if (!isUsed(config, analysis)) Nil
    else if (config.gc == GC.Helix)
      s"-D$HelixCDefine" +: helixLayout(config).map { case (name, value) => s"-D${HelixCDefine}_$name=$value" }
    else
      s"-D$CDefine" +: layout.map { case (name, value) => s"-D${CDefine}_$name=$value" }

  /** Declarations of what the fast path uses */
  def injects(implicit meta: Metadata): Seq[nir.Defn] = {
    implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
    val extern = nir.Attrs.None.withIsExtern(true)
    val threadLocalAddress =
      if (meta.platform.isMultithreadingEnabled)
        Seq(nir.Defn.Declare(extern, ThreadLocalAddressName, ThreadLocalAddressSig))
      else Nil
    val tlabGlobal =
      if (meta.platform.useHelixGCBarriers) HelixCurrentTlabName
      else CurrentMutatorThreadName
    Seq(
      nir.Defn.Var(extern, tlabGlobal, nir.Type.Ptr, nir.Val.Null),
      nir.Defn.Declare(extern, PrefetchName, PrefetchSig),
      nir.Defn.Declare(extern, ExpectName, ExpectSig)
    ) ++ threadLocalAddress
  }

  private val none = nir.Next.None

  private[codegen] def isLazyInitSig(sig: nir.Sig): Boolean =
    sig.unmangled match {
      case nir.Sig.Method(id, _, _) =>
        id.contains("$lzyINIT") || id.contains("$lzycompute")
      case _ => false
    }

  private def isLazyRetryCallGlobal(g: nir.Global): Boolean = g match {
    case nir.Global.Member(owner, sig) =>
      val top = owner.id
      val isLazyOwner =
        top.startsWith("scala.runtime.LazyVals") ||
          top.startsWith("scala.scalanative.runtime.LazyVals")
      sig.unmangled match {
        case nir.Sig.Extern(nm)                      => nm.startsWith("scalanative_lazyval_")
        case nir.Sig.Method(nm, _, _) if isLazyOwner =>
          nm != "get" && nm != "getFlag" && nm != "STATE" && nm != "LAZY_VAL_MASK"
        case _ => false
      }
    case _ => false
  }

  private def isLazyValsGlobal(g: nir.Global): Boolean = {
    val top = g.top.id
    top.startsWith("scala.runtime.LazyVals") ||
      top.startsWith("scala.scalanative.runtime.LazyVals") ||
      (g match {
        case nir.Global.Member(_, sig) =>
          sig.unmangled match {
            case nir.Sig.Extern(nm) => nm.startsWith("scalanative_lazyval_")
            case _                  => false
          }
        case _ => false
      })
  }

  private def valRefsLazyVals(v: nir.Val, lazyLocals: collection.Set[nir.Local]): Boolean = v match {
    case nir.Val.Global(g, _) => isLazyValsGlobal(g)
    case nir.Val.Local(id, _) => lazyLocals.contains(id)
    case _                    => false
  }

  private def isPureJumpTrampoline(b: Block): Boolean =
    b.insts.lastOption.exists(_.isInstanceOf[nir.Inst.Jump]) &&
      b.insts.forall {
        case _: nir.Inst.Label | _: nir.Inst.Jump => true
        case nir.Inst.Let(_, op, _)               =>
          op match {
            case _: nir.Op.Copy | _: nir.Op.Conv | _: nir.Op.Elem | _: nir.Op.Field | _: nir.Op.Module =>
              true
            case _ => false
          }
        case _ => false
      }

  /** Extracts the memory pointer operand of an atomic/volatile state read/CAS (excluding post-HelixLowering ordinary
   *  `MemoryOrder.Unordered` loads/stores).
   */
  private def syncPtrOperand(op: nir.Op): Option[nir.Val] = op match {
    case nir.Op.Load(_, ptr, Some(ord), _, _) if ord != nir.MemoryOrder.Unordered     => Some(ptr)
    case nir.Op.Store(_, ptr, _, Some(ord), _, _) if ord != nir.MemoryOrder.Unordered => Some(ptr)
    case nir.Op.CmpXchg(_, ptr, _, _, _, _, _)                                        => Some(ptr)
    case nir.Op.AtomicLoad(_, ptr, _)                                                 => Some(ptr)
    case nir.Op.AtomicStore(_, ptr, _, _)                                             => Some(ptr)
    case nir.Op.AtomicUpdate(_, _, ptr, _, _)                                         => Some(ptr)
    case nir.Op.Call(_, nir.Val.Global(nir.Global.Member(_, sig), _), args)           =>
      sig.unmangled match {
        case nir.Sig.Extern(nm)
            if (nm.startsWith("scalanative_atomic_") ||
              nm.startsWith("scalanative_GC_helix_atomic_")) && args.nonEmpty =>
          Some(args.head)
        case _ => None
      }
    case _ => None
  }

  /** Computes loop-member blocks that should stay hot inside a method. For Scala 3 `$lzyINIT*` / Scala 2 `$lzycompute`
   *  one-shot initializers, strips back-edges targeting compiler-synthesized `LazyVals` CAS/wait retry loop headers
   *  while strictly preserving genuine nested user loops (including user `@volatile`, `Atomic*`, `CmpXchg`,
   *  `LockSupport`, and loops reading other lazy vals) across both pre-lowering and post-`HelixLowering` NIR.
   */
  private[codegen] def computeHotLoopBlocks(
      defn: nir.Defn.Define,
      graph: Graph
  ): collection.Set[Block] = {
    var curLoops = util.Cycles.members(graph.all.iterator)(_.outEdges.iterator.map(_.to))
    if (!isLazyInitSig(defn.name.sig) || curLoops.isEmpty) return curLoops

    // Collect locals holding `LazyVals*` symbols/instances (hoisted
    // `Op.Module(LazyVals$Evaluating$)` / `LazyVals$NullValue$` loads) and
    // receiver (`self` / `ownerTop`) pointer derivations to distinguish THIS
    // initializer's lazy-state slot from ordinary user `@volatile` fields on
    // `self` and from foreign inlined lazy reads (`other.otherLazy`).
    val lazyLocals = mutable.HashSet.empty[nir.Local]
    val ownerTop = defn.name.top
    val selfDerivedLocals = mutable.HashSet.empty[nir.Local]
    graph.entry.params.headOption.foreach(p => selfDerivedLocals += p.id)

    def isSelfDerivedVal(v: nir.Val): Boolean = v match {
      case nir.Val.Local(id, _) => selfDerivedLocals.contains(id)
      case nir.Val.Global(g, _) => g.top == ownerTop
      case _                    => false
    }

    def isHelixAtomicRefCall(g: nir.Global): Boolean = g match {
      case nir.Global.Member(_, sig) =>
        sig.unmangled match {
          case nir.Sig.Extern(nm) =>
            nm == "scalanative_GC_helix_atomic_cas_ref" ||
              nm == "scalanative_GC_helix_atomic_cas_intptr" ||
              nm == "scalanative_GC_helix_atomic_store_ref" ||
              nm == "scalanative_GC_helix_atomic_exchange_ref" ||
              nm.startsWith("scalanative_atomic_compare_exchange_")
          case _ => false
        }
      case _ => false
    }

    def isHelixAtomicLoadCall(g: nir.Global): Boolean = g match {
      case nir.Global.Member(_, sig) =>
        sig.unmangled match {
          case nir.Sig.Extern(nm) =>
            nm == "scalanative_GC_helix_atomic_load_ref" ||
              nm.startsWith("scalanative_atomic_load_")
          case _ => false
        }
      case _ => false
    }

    def isHelixBarrierOrEncodeCall(g: nir.Global): Boolean = g match {
      case nir.Global.Member(_, sig) =>
        sig.unmangled match {
          case nir.Sig.Extern(nm) =>
            nm.startsWith("scalanative_GC_helix_load_barrier") ||
              nm == "scalanative_GC_helix_pin_ref_reg" ||
              nm == "scalanative_GC_helix_pin_ref_reg_nonnull"
          case _ => false
        }
      case _ => false
    }

    // Track canonical `self` / `ownerTop` base aliases and per-slot field keys
    // so separate `Op.Elem(structTy, self, [0, k])` / `Op.Field(self, fg)`
    // instructions emitted for the SAME lazy-state slot (e.g. header load `%7`
    // vs body CAS `%59`) share provenance while other `@volatile` or foreign
    // fields at different offsets/bases remain strictly distinct.
    // Derive this initializer's exact Scala 3 backing field name (`foo$lzy<N>`
    // for `foo$lzyINIT<N>`) so a sibling lazy val (`bar$lzy<M>`) on the same
    // `this` receiver — even if its `objCAS` was inlined into a user loop — is
    // strictly excluded from THIS initializer's own lazy-slot set.
    val ownLazyFieldNameOpt: Option[String] = defn.name.sig.unmangled match {
      case nir.Sig.Method(id, _, _) =>
        val marker = "$lzyINIT"
        val idx = id.indexOf(marker)
        if (idx >= 0) {
          val suffix = id.substring(idx + marker.length)
          if (suffix.nonEmpty && suffix.forall(_.isDigit))
            Some(id.substring(0, idx) + "$lzy" + suffix)
          else None
        } else None
      case _ => None
    }
    def isOwnLazyFieldGlobal(g: nir.Global): Boolean = g match {
      case nir.Global.Member(_, sig) =>
        sig.unmangled match {
          case nir.Sig.Field(id, _) =>
            id.startsWith("bitmap$") || id.startsWith("OFFSET$") ||
              ownLazyFieldNameOpt.contains(id) ||
              (ownLazyFieldNameOpt.isEmpty && id.contains("$lzy"))
          case _ => false
        }
      case _ => false
    }
    def isForeignSiblingLazyField(g: nir.Global): Boolean = g match {
      case nir.Global.Member(_, sig) =>
        sig.unmangled match {
          case nir.Sig.Field(id, _) =>
            ownLazyFieldNameOpt.exists(own => id.contains("$lzy") && id != own)
          case _ => false
        }
      case _ => false
    }
    val foreignSiblingSlotLocals = mutable.HashSet.empty[nir.Local]

    val canonicalSelfBase = mutable.HashMap.empty[nir.Local, Either[nir.Local, nir.Global]]
    val isModuleOwner = ownerTop.id.endsWith("$")
    graph.entry.params.headOption.foreach { p =>
      canonicalSelfBase.put(p.id, if (isModuleOwner) Right(ownerTop) else Left(p.id))
    }
    def canonicalBaseOf(v: nir.Val): Option[Either[nir.Local, nir.Global]] = v match {
      case nir.Val.Local(id, _)                      => canonicalSelfBase.get(id)
      case nir.Val.Global(g, _) if g.top == ownerTop => Some(Right(ownerTop))
      case _                                         => None
    }
    val selfSlotKeyOf = mutable.HashMap.empty[nir.Local, Any]

    // Track `Stackalloc` locals so lowered `scalanative_GC_helix_atomic_cas_ref`
    // calls (whose `expected` operand is stored into a stack slot `expectedPtr`)
    // retain `LazyVals` provenance without tainting heap pointers.
    val stackAllocLocals = mutable.HashSet.empty[nir.Local]
    graph.all.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(id, _: nir.Op.Stackalloc, _) => stackAllocLocals += id
        case _                                         => ()
      }
    }

    // Track locals loaded by atomic/volatile loads (localId -> ptrVal) so we
    // can identify `objCAS` slots whose loaded value is compared against
    // `LazyVals$Evaluating$` / `LazyVals$NullValue$` without tainting unrelated
    // `@volatile` fields on `this`.
    val syncLoadSrc = mutable.HashMap.empty[nir.Local, nir.Val]
    def recordSyncLoadSrc(id: nir.Local, ptr: nir.Val): Boolean =
      if (!syncLoadSrc.contains(id)) {
        syncLoadSrc.put(id, ptr)
        true
      } else false
    // Track locals loaded by pre-`Lower` `Op.Fieldload(_, self, fg)` so Scala 3
    // `objCAS` `@volatile` lazy-field reads in `AllocationFastPath.ColdBlocks`
    // (before `Lower` turns `Op.Fieldload` into `Op.Elem` + `Op.Load`) bind to
    // the exact `(canonicalBase, fg)` slot key without tainting other fields.
    val syncFieldLoadKey =
      mutable.HashMap.empty[nir.Local, (Either[nir.Local, nir.Global], nir.Global)]
    def recordSyncFieldLoadKey(
        id: nir.Local,
        key: (Either[nir.Local, nir.Global], nir.Global)
    ): Boolean =
      if (!syncFieldLoadKey.contains(id)) {
        syncFieldLoadKey.put(id, key)
        true
      } else false

    // Map block label ID -> block params so compressed-ref null-check decode
    // merges (`if raw == 0 then merge(null) else merge(decode(raw))`) preserve
    // `syncLoadSrc` and `lazyLocals` provenance across block parameters.
    val blockParamsById = mutable.HashMap.empty[nir.Local, Seq[nir.Val.Local]]
    graph.all.foreach { b =>
      blockParamsById.put(b.id, b.params)
    }

    // Pre-pass 1: gather hoisted `LazyVals` locals (including compressed-ref
    // encoded forms), `self`/owner-module derivations, and atomic-load
    // provenance (including post-lowering compressed-ref decode & barrier calls).
    var preChanged = true
    while (preChanged) {
      preChanged = false
      graph.all.foreach { b =>
        b.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            op match {
              case nir.Op.Module(n) if isLazyValsGlobal(n) =>
                if (lazyLocals.add(id)) preChanged = true
              case nir.Op.Classalloc(n, _) if isLazyValsGlobal(n) =>
                if (lazyLocals.add(id)) preChanged = true
              case nir.Op.Copy(v) if valRefsLazyVals(v, lazyLocals) =>
                if (lazyLocals.add(id)) preChanged = true
              case nir.Op.Conv(_, _, v) if valRefsLazyVals(v, lazyLocals) =>
                if (lazyLocals.add(id)) preChanged = true
              case nir.Op.Bin(bin, _, l, r)
                  if (bin == nir.Bin.Isub || bin == nir.Bin.Iadd ||
                    bin == nir.Bin.Shl || bin == nir.Bin.Lshr) &&
                    (valRefsLazyVals(l, lazyLocals) || valRefsLazyVals(r, lazyLocals)) =>
                if (lazyLocals.add(id)) preChanged = true
              case nir.Op.Call(_, nir.Val.Global(g, _), args)
                  if isHelixBarrierOrEncodeCall(g) &&
                    args.headOption.exists(valRefsLazyVals(_, lazyLocals)) =>
                if (lazyLocals.add(id)) preChanged = true
              case nir.Op.Store(_, nir.Val.Local(sp, _), v, _, _, _)
                  if stackAllocLocals.contains(sp) && valRefsLazyVals(v, lazyLocals) =>
                if (lazyLocals.add(sp)) preChanged = true
              case _ => ()
            }
            op match {
              case nir.Op.Load(_, ptr, Some(ord), _, _) if ord != nir.MemoryOrder.Unordered =>
                if (recordSyncLoadSrc(id, ptr)) preChanged = true
              case nir.Op.AtomicLoad(_, ptr, _) =>
                if (recordSyncLoadSrc(id, ptr)) preChanged = true
              case nir.Op.Fieldload(_, base, fg) if !isForeignSiblingLazyField(fg) =>
                canonicalBaseOf(base).foreach { cb =>
                  if (recordSyncFieldLoadKey(id, (cb, fg))) preChanged = true
                }
              case nir.Op.Call(_, nir.Val.Global(g, _), args) if isHelixAtomicLoadCall(g) && args.nonEmpty =>
                if (recordSyncLoadSrc(id, args.head)) preChanged = true
              case nir.Op.Copy(nir.Val.Local(src, _)) =>
                syncLoadSrc.get(src).foreach { p =>
                  if (recordSyncLoadSrc(id, p)) preChanged = true
                }
                syncFieldLoadKey.get(src).foreach { k =>
                  if (recordSyncFieldLoadKey(id, k)) preChanged = true
                }
              case nir.Op.Conv(_, _, nir.Val.Local(src, _)) =>
                syncLoadSrc.get(src).foreach { p =>
                  if (recordSyncLoadSrc(id, p)) preChanged = true
                }
                syncFieldLoadKey.get(src).foreach { k =>
                  if (recordSyncFieldLoadKey(id, k)) preChanged = true
                }
              case nir.Op.Bin(bin, _, l, r)
                  if bin == nir.Bin.Shl || bin == nir.Bin.Iadd || bin == nir.Bin.Lshr ||
                    bin == nir.Bin.Xor || bin == nir.Bin.And =>
                val srcOpt = l match {
                  case nir.Val.Local(lid, _) if syncLoadSrc.contains(lid) => syncLoadSrc.get(lid)
                  case _                                                  =>
                    r match {
                      case nir.Val.Local(rid, _) => syncLoadSrc.get(rid)
                      case _                     => None
                    }
                }
                srcOpt.foreach { p =>
                  if (recordSyncLoadSrc(id, p)) preChanged = true
                }
              case nir.Op.Call(_, nir.Val.Global(g, _), args) if isHelixBarrierOrEncodeCall(g) =>
                args.headOption.foreach {
                  case nir.Val.Local(src, _) =>
                    syncLoadSrc.get(src).foreach { p =>
                      if (recordSyncLoadSrc(id, p)) preChanged = true
                    }
                    syncFieldLoadKey.get(src).foreach { k =>
                      if (recordSyncFieldLoadKey(id, k)) preChanged = true
                    }
                  case _ => ()
                }
              case _ => ()
            }
            op match {
              case nir.Op.Module(n) if n == ownerTop =>
                if (!canonicalSelfBase.contains(id)) {
                  canonicalSelfBase.put(id, Right(ownerTop))
                  preChanged = true
                }
              case nir.Op.Copy(v) =>
                canonicalBaseOf(v).foreach { cb =>
                  if (!canonicalSelfBase.contains(id)) {
                    canonicalSelfBase.put(id, cb)
                    preChanged = true
                  }
                }
                v match {
                  case nir.Val.Local(src, _) =>
                    selfSlotKeyOf.get(src).foreach { k =>
                      if (!selfSlotKeyOf.contains(id)) {
                        selfSlotKeyOf.put(id, k)
                        preChanged = true
                      }
                    }
                  case _ => ()
                }
              case nir.Op.Conv(_, _, v) =>
                canonicalBaseOf(v).foreach { cb =>
                  if (!canonicalSelfBase.contains(id)) {
                    canonicalSelfBase.put(id, cb)
                    preChanged = true
                  }
                }
                v match {
                  case nir.Val.Local(src, _) =>
                    selfSlotKeyOf.get(src).foreach { k =>
                      if (!selfSlotKeyOf.contains(id)) {
                        selfSlotKeyOf.put(id, k)
                        preChanged = true
                      }
                    }
                  case _ => ()
                }
              case nir.Op.Elem(ty, base, indexes) if indexes.forall(_.isCanonical) =>
                canonicalBaseOf(base).foreach { cb =>
                  if (!selfSlotKeyOf.contains(id)) {
                    selfSlotKeyOf.put(id, (cb, ty, indexes))
                    preChanged = true
                  }
                }
              case nir.Op.Field(base, fg) =>
                if (isForeignSiblingLazyField(fg)) {
                  if (foreignSiblingSlotLocals.add(id)) preChanged = true
                } else {
                  canonicalBaseOf(base).foreach { cb =>
                    if (!selfSlotKeyOf.contains(id)) {
                      selfSlotKeyOf.put(id, (cb, fg))
                      preChanged = true
                    }
                  }
                }
              case _ => ()
            }
            op match {
              case nir.Op.Copy(nir.Val.Local(src, _)) if foreignSiblingSlotLocals.contains(src) =>
                if (foreignSiblingSlotLocals.add(id)) preChanged = true
              case nir.Op.Conv(_, _, nir.Val.Local(src, _)) if foreignSiblingSlotLocals.contains(src) =>
                if (foreignSiblingSlotLocals.add(id)) preChanged = true
              case _ => ()
            }
            val isSelfDerived = op match {
              case nir.Op.Module(n) if n == ownerTop                 => true
              case nir.Op.Elem(_, base, _) if isSelfDerivedVal(base) => true
              case nir.Op.Field(base, _) if isSelfDerivedVal(base)   => true
              case nir.Op.Conv(_, _, v) if isSelfDerivedVal(v)       => true
              case nir.Op.Copy(v) if isSelfDerivedVal(v)             => true
              case nir.Op.Call(_, nir.Val.Global(g, _), args) if args.headOption.exists {
                    case nir.Val.Local(base, _) => selfDerivedLocals.contains(base)
                    case _                      => false
                  } && g.top.id.startsWith("scala.scalanative.runtime.Intrinsics") =>
                true
              case _ => false
            }
            if (isSelfDerived && selfDerivedLocals.add(id)) preChanged = true
          case _ => ()
        }
        // Propagate `syncLoadSrc` and `lazyLocals` across outgoing label args
        // (e.g. compressed-ref null-check decode diamond merging `null` and
        // `decode(raw)` into a single block parameter before comparing with
        // `LazyVals$Evaluating$`).
        b.outEdges.foreach { e =>
          e.next match {
            case nir.Next.Label(tgtId, args) if args.nonEmpty =>
              blockParamsById.get(tgtId).foreach { params =>
                val n = math.min(params.size, args.size)
                var idx = 0
                while (idx < n) {
                  val pId = params(idx).id
                  args(idx) match {
                    case v if valRefsLazyVals(v, lazyLocals) =>
                      if (lazyLocals.add(pId)) preChanged = true
                    case nir.Val.Local(srcId, _) =>
                      syncLoadSrc.get(srcId).foreach { ptr =>
                        if (recordSyncLoadSrc(pId, ptr)) preChanged = true
                      }
                      syncFieldLoadKey.get(srcId).foreach { key =>
                        if (recordSyncFieldLoadKey(pId, key)) preChanged = true
                      }
                    case _ => ()
                  }
                  idx += 1
                }
              }
            case _ => ()
          }
        }
      }
    }

    def lazyCallSlotArg(args: Seq[nir.Val]): Option[nir.Val] =
      // Skip the `LazyVals$` module receiver (which is `Type.Ref` before
      // `Lower` and `Type.Ptr` after `Lower`) so we extract the actual
      // `bitmap` / `objPtr` / target-object slot argument in both pre- and
      // post-lowering NIR.
      args
        .dropWhile(v => valRefsLazyVals(v, lazyLocals))
        .find(v => v.ty == nir.Type.Ptr || v.ty.isInstanceOf[nir.Type.RefKind])

    // Pre-pass 2: identify ONLY actual lazy-state slot pointers belonging to
    // `this`/`ownerTop` (bitmap fields, `objCAS` slots compared/CAS'd with
    // `LazyVals$Evaluating$`/`NullValue$`, or the `Type.Ptr` slot argument
    // passed to `LazyVals.*`). Ordinary `@volatile` fields on `this` are
    // strictly excluded.
    val ownLazySlotPtrLocals = mutable.HashSet.empty[nir.Local]
    val ownLazySlotPtrGlobals = mutable.HashSet.empty[nir.Global]
    val ownLazySlotKeys = mutable.HashSet.empty[Any]
    def recordOwnLazySlotPtr(v: nir.Val): Boolean = v match {
      case nir.Val.Local(id, _) if selfDerivedLocals.contains(id) && !foreignSiblingSlotLocals.contains(id) =>
        val addedLocal = ownLazySlotPtrLocals.add(id)
        val addedKey = selfSlotKeyOf.get(id).exists(ownLazySlotKeys.add)
        addedLocal || addedKey
      case nir.Val.Global(g, _) if (g.top == ownerTop || isLazyValsGlobal(g)) && !isForeignSiblingLazyField(g) =>
        ownLazySlotPtrGlobals.add(g)
      case _ => false
    }
    var slotChanged = true
    while (slotChanged) {
      slotChanged = false
      graph.all.foreach { b =>
        b.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            op match {
              case nir.Op.Field(base, fg) if isSelfDerivedVal(base) && isOwnLazyFieldGlobal(fg) =>
                val addedLocal = ownLazySlotPtrLocals.add(id)
                val addedKey = selfSlotKeyOf.get(id).exists(ownLazySlotKeys.add)
                if (addedLocal || addedKey) slotChanged = true
              case nir.Op.Call(_, fn, args) if valRefsLazyVals(fn, lazyLocals) =>
                // Extract ONLY the first non-receiver pointer slot argument
                // (never arbitrary value args or unrelated `self` fields).
                lazyCallSlotArg(args).foreach { ptrArg =>
                  if (recordOwnLazySlotPtr(ptrArg)) slotChanged = true
                }
              case nir.Op.Call(_, nir.Val.Global(g, _), args)
                  if isHelixAtomicRefCall(g) && args.size >= 2 &&
                    args.tail.exists(valRefsLazyVals(_, lazyLocals)) =>
                if (recordOwnLazySlotPtr(args.head)) slotChanged = true
              case nir.Op.CmpXchg(_, ptr, exp, des, _, _, _)
                  if valRefsLazyVals(exp, lazyLocals) || valRefsLazyVals(des, lazyLocals) =>
                if (recordOwnLazySlotPtr(ptr)) slotChanged = true
              case nir.Op.Store(_, ptr, v, _, _, _) if valRefsLazyVals(v, lazyLocals) =>
                if (recordOwnLazySlotPtr(ptr)) slotChanged = true
              case nir.Op.Fieldstore(_, base, fg, v)
                  if valRefsLazyVals(v, lazyLocals) && !isForeignSiblingLazyField(fg) =>
                canonicalBaseOf(base).foreach { cb =>
                  if (ownLazySlotKeys.add((cb, fg))) slotChanged = true
                }
              case nir.Op.Comp(_, _, l, r) =>
                if (valRefsLazyVals(r, lazyLocals)) {
                  l match {
                    case nir.Val.Local(lid, _) =>
                      syncLoadSrc.get(lid).foreach { ptr =>
                        if (recordOwnLazySlotPtr(ptr)) slotChanged = true
                      }
                      syncFieldLoadKey.get(lid).foreach { key =>
                        if (ownLazySlotKeys.add(key)) slotChanged = true
                      }
                    case _ => ()
                  }
                }
                if (valRefsLazyVals(l, lazyLocals)) {
                  r match {
                    case nir.Val.Local(rid, _) =>
                      syncLoadSrc.get(rid).foreach { ptr =>
                        if (recordOwnLazySlotPtr(ptr)) slotChanged = true
                      }
                      syncFieldLoadKey.get(rid).foreach { key =>
                        if (ownLazySlotKeys.add(key)) slotChanged = true
                      }
                    case _ => ()
                  }
                }
              case nir.Op.Copy(nir.Val.Local(src, _)) if ownLazySlotPtrLocals.contains(src) =>
                if (ownLazySlotPtrLocals.add(id)) slotChanged = true
              case nir.Op.Conv(_, _, nir.Val.Local(src, _)) if ownLazySlotPtrLocals.contains(src) =>
                if (ownLazySlotPtrLocals.add(id)) slotChanged = true
              case _ => ()
            }
          case _ => ()
        }
      }
    }

    def isOwnLazySlotPtr(v: nir.Val): Boolean = v match {
      case nir.Val.Local(id, _) if !foreignSiblingSlotLocals.contains(id) =>
        ownLazySlotPtrLocals.contains(id) ||
          selfSlotKeyOf.get(id).exists(ownLazySlotKeys.contains)
      case nir.Val.Global(g, _) if !isForeignSiblingLazyField(g) =>
        ownLazySlotPtrGlobals.contains(g) || isLazyValsGlobal(g)
      case _ => false
    }

    // Once the outermost retry loop header is stripped on a concrete slot key
    // `k0` (e.g. post-`Lower` `(self, structTy, [0, 3])`), lock subsequent
    // nested-loop checks to `k0` so an inlined sibling `lazy val` at a
    // different offset `[0, 4]` inside a user loop is never misclassified as
    // THIS initializer's own retry loop even after `Lower` erases field names.
    var lockedOwnSlotKey: Option[Any] = None

    def matchesLockedSlotPtr(v: nir.Val): Boolean = lockedOwnSlotKey match {
      case None     => isOwnLazySlotPtr(v)
      case Some(k0) =>
        isOwnLazySlotPtr(v) && (v match {
          case nir.Val.Local(id, _) => selfSlotKeyOf.get(id).forall(_ == k0)
          case _                    => true
        })
    }

    def matchesLockedSlotKey(k: Any): Boolean =
      ownLazySlotKeys.contains(k) && lockedOwnSlotKey.forall(_ == k)

    def slotKeyOfOp(op: nir.Op): Option[Any] = op match {
      case nir.Op.Fieldload(_, base, fg) =>
        canonicalBaseOf(base).map(cb => (cb, fg)).filter(ownLazySlotKeys.contains)
      case nir.Op.Fieldstore(_, base, fg, _) =>
        canonicalBaseOf(base).map(cb => (cb, fg)).filter(ownLazySlotKeys.contains)
      case _ =>
        syncPtrOperand(op)
          .orElse(op match {
            case nir.Op.Call(_, fn, args) if valRefsLazyVals(fn, lazyLocals) =>
              lazyCallSlotArg(args)
            case _ => None
          })
          .collect { case nir.Val.Local(id, _) => id }
          .flatMap(selfSlotKeyOf.get)
          .filter(ownLazySlotKeys.contains)
    }

    // Explicit `LazyVals` retry/wait witness bound to THIS initializer's own
    // lazy slot (excludes foreign `other.otherLazy` calls, sibling `$lzy`
    // fields, and read-only `LazyVals.get` lookups).
    def isOwnLazyRetryWitnessOp(op: nir.Op): Boolean = op match {
      case nir.Op.Call(_, fn @ nir.Val.Global(g, _), args) if isLazyRetryCallGlobal(g) =>
        lazyCallSlotArg(args).forall(matchesLockedSlotPtr)
      case nir.Op.Call(_, nir.Val.Global(g, _), args)
          if isHelixAtomicRefCall(g) && args.size >= 2 &&
            matchesLockedSlotPtr(args.head) &&
            args.tail.exists(valRefsLazyVals(_, lazyLocals)) =>
        true
      case nir.Op.CmpXchg(_, ptr, exp, des, _, _, _)
          if matchesLockedSlotPtr(ptr) &&
            (valRefsLazyVals(exp, lazyLocals) || valRefsLazyVals(des, lazyLocals)) =>
        true
      case nir.Op.Comp(_, _, l, r) =>
        (valRefsLazyVals(r, lazyLocals) && (l match {
          case nir.Val.Local(lid, _) =>
            syncLoadSrc.get(lid).exists(matchesLockedSlotPtr) ||
              syncFieldLoadKey.get(lid).exists(matchesLockedSlotKey)
          case _ => false
        })) ||
          (valRefsLazyVals(l, lazyLocals) && (r match {
            case nir.Val.Local(rid, _) =>
              syncLoadSrc.get(rid).exists(matchesLockedSlotPtr) ||
                syncFieldLoadKey.get(rid).exists(matchesLockedSlotKey)
            case _ => false
          }))
      case nir.Op.Store(_, ptr, v, _, _, _) if matchesLockedSlotPtr(ptr) && valRefsLazyVals(v, lazyLocals) =>
        true
      case nir.Op.Fieldstore(_, base, fg, v)
          if valRefsLazyVals(v, lazyLocals) &&
            canonicalBaseOf(base).exists(cb => matchesLockedSlotKey((cb, fg))) =>
        true
      case _ => false
    }

    def isOwnLazyHeaderBlock(b: Block): Boolean =
      b.insts.exists {
        case nir.Inst.Let(_, op, _) =>
          isOwnLazyRetryWitnessOp(op) ||
            syncPtrOperand(op).exists(matchesLockedSlotPtr) ||
            (op match {
              case nir.Op.Fieldload(_, base, fg) =>
                canonicalBaseOf(base).exists(cb => matchesLockedSlotKey((cb, fg)))
              case nir.Op.Fieldstore(_, base, fg, _) =>
                canonicalBaseOf(base).exists(cb => matchesLockedSlotKey((cb, fg)))
              case nir.Op.Call(_, fn, args) if valRefsLazyVals(fn, lazyLocals) =>
                lazyCallSlotArg(args).forall(matchesLockedSlotPtr)
              case _ => false
            })
        case _ => false
      }

    val strippedHeaders = mutable.HashSet.empty[Block]
    var changed = true
    while (changed && curLoops.nonEmpty) {
      changed = false
      // Find outermost loop entry headers reachable from `graph.entry` without
      // traversing into any earlier active loop block or stripped back-edge.
      val outerHeaders = mutable.HashSet.empty[Block]
      val visited = mutable.HashSet.empty[Block]
      val queue = mutable.Queue.empty[Block]
      visited += graph.entry
      queue.enqueue(graph.entry)
      while (queue.nonEmpty) {
        val cur = queue.dequeue()
        if (curLoops.contains(cur)) {
          outerHeaders += cur
        } else {
          cur.outEdges.foreach { e =>
            if (!e.next.isInstanceOf[nir.Next.Unwind] &&
                !strippedHeaders.contains(e.to) &&
                visited.add(e.to)) {
              queue.enqueue(e.to)
            }
          }
        }
      }

      // Compute reverse non-unwind adjacency inside `curLoops` (excluding edges
      // into `strippedHeaders`) to form exact SCCs for candidate outer headers.
      val revInLoops = mutable.HashMap.empty[Block, mutable.ArrayBuffer[Block]]
      curLoops.foreach { b =>
        b.outEdges.foreach { e =>
          if (!e.next.isInstanceOf[nir.Next.Unwind] &&
              !strippedHeaders.contains(e.to) &&
              curLoops.contains(e.to)) {
            revInLoops.getOrElseUpdate(e.to, mutable.ArrayBuffer.empty) += b
          }
        }
      }

      def sccOf(header: Block): mutable.HashSet[Block] = {
        val fwd = mutable.HashSet[Block](header)
        val fq = mutable.Queue[Block](header)
        while (fq.nonEmpty) {
          val u = fq.dequeue()
          u.outEdges.foreach { e =>
            if (!e.next.isInstanceOf[nir.Next.Unwind] &&
                !strippedHeaders.contains(e.to) &&
                curLoops.contains(e.to) &&
                fwd.add(e.to)) {
              fq.enqueue(e.to)
            }
          }
        }
        val bwd = mutable.HashSet[Block](header)
        val bq = mutable.Queue[Block](header)
        while (bq.nonEmpty) {
          val u = bq.dequeue()
          revInLoops.get(u).foreach { preds =>
            preds.foreach { p =>
              if (fwd.contains(p) && bwd.add(p)) bq.enqueue(p)
            }
          }
        }
        bwd
      }

      val newlyLockedKeys = mutable.HashSet.empty[Any]
      val newRetryHeaders = outerHeaders.filter { h =>
        if (strippedHeaders.contains(h)) false
        else {
          val scc = sccOf(h)
          val sccHasOwnLazyWitness = scc.exists(b =>
            b.insts.exists {
              case nir.Inst.Let(_, op, _) => isOwnLazyRetryWitnessOp(op)
              case _                      => false
            }
          )
          if (!sccHasOwnLazyWitness) {
            false
          } else {
            // Follow at most 2 pure unconditional `Jump`-only trampoline blocks
            // from `h` (NEVER stepping past a conditional `If`/`Switch` into a
            // user loop body) and require the header's own dispatch block to
            // execute a `LazyVals` op or atomic sync on `ownLazySlotPtrs`.
            var disp = h
            var hops = 0
            while (hops < 2 && !isOwnLazyHeaderBlock(disp) && isPureJumpTrampoline(disp)) {
              val nextOpt = disp.outEdges.collectFirst {
                case e if !e.next.isInstanceOf[nir.Next.Unwind] && scc.contains(e.to) => e.to
              }
              nextOpt match {
                case Some(nxt) if nxt != disp =>
                  disp = nxt
                  hops += 1
                case _ =>
                  hops = 2
              }
            }
            val matched = isOwnLazyHeaderBlock(disp)
            if (matched && lockedOwnSlotKey.isEmpty) {
              disp.insts.foreach {
                case nir.Inst.Let(_, op, _) => slotKeyOfOp(op).foreach(newlyLockedKeys.add)
                case _                      => ()
              }
            }
            matched
          }
        }
      }
      if (newRetryHeaders.nonEmpty) {
        if (lockedOwnSlotKey.isEmpty && newlyLockedKeys.size == 1) {
          lockedOwnSlotKey = newlyLockedKeys.headOption
        }
        strippedHeaders ++= newRetryHeaders
        curLoops = util.Cycles.members(graph.all.iterator)(b =>
          b.outEdges.iterator.map(_.to).filterNot(strippedHeaders.contains)
        )
        changed = true
      }
    }
    curLoops
  }

  /** Blocks of a method where an allocation keeps the call, as speed does not pay for the size of the fast path:
   *    - all paths from the block end with a throw, most allocate the exception and its message
   *    - the block runs once: initialization of a module, class, lazy val, or cold outlined slow path, outside of loops
   */
  final class ColdBlocks(defn: nir.Defn.Define, graph: Graph)(implicit analysis: ReachabilityAnalysis.Result) {
    def contains(block: Block): Boolean = neverReturns.contains(block) || (isInitializer && !inLoops.contains(block))

    private def isUnwind(edge: nir.ControlFlow.Edge) = edge.next.isInstanceOf[nir.Next.Unwind]

    // Computed for methods that allocate only
    private lazy val neverReturns: collection.Set[Block] = {
      val found = mutable.HashSet.empty[Block]
      var todo = graph.all
        .filter(_.insts.last match {
          case _: nir.Inst.Throw | _: nir.Inst.Unreachable => true
          case _                                           => false
        })
        .toList
      found ++= todo
      while (todo.nonEmpty) {
        val block = todo.head
        todo = todo.tail
        block.inEdges.foreach { edge =>
          val pred = edge.from
          if (!isUnwind(edge) && !found(pred) && pred.outEdges.forall(e => isUnwind(e) || found(e.to))) {
            found += pred
            todo ::= pred
          }
        }
      }
      found
    }

    private lazy val isInitializer = defn.name match {
      case nir.Global.Member(ClassRef(cls), sig) =>
        sig.isClinit || (cls.isModule && sig.isCtor) ||
          AllocationFastPath.isLazyInitSig(sig) ||
          HelixColdOutliner.isColdOutlinedName(defn.name)
      case nir.Global.Member(_, sig) =>
        AllocationFastPath.isLazyInitSig(sig) ||
          HelixColdOutliner.isColdOutlinedName(defn.name)
    }

    private lazy val inLoops = AllocationFastPath.computeHotLoopBlocks(defn, graph)
  }

  /** Binds `n` to `bytes` of zeroed memory from the allocator of the current mutator thread, `init` writes the header.
   *  A size that does not fit or is large calls `slowPath`.
   */
  def genAlloc(
      buf: nir.InstructionBuilder,
      fresh: nir.Fresh,
      n: nir.Local,
      ty: nir.Type.RefKind,
      bytes: nir.Val,
      slowPath: nir.Op,
      unwind: nir.Next
  )(init: nir.Val => Unit)(implicit meta: Metadata, srcPosition: nir.SourcePosition, scopeId: nir.ScopeId): Unit =
    genAllocWithSlow(buf, fresh, n, ty, bytes, None, unwind)(buf.let(slowPath, unwind))(init)

  def genAllocWithSlow(
      buf: nir.InstructionBuilder,
      fresh: nir.Fresh,
      n: nir.Local,
      ty: nir.Type.RefKind,
      bytes: nir.Val,
      precomputedSmall: Option[nir.Val],
      unwind: nir.Next
  )(genSlow: => nir.Val)(init: nir.Val => Unit)(implicit
      meta: Metadata,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    def field(base: nir.Val, offset: Long) =
      if (offset == 0) base else buf.elem(nir.Type.Byte, base, Seq(nir.Val.Long(offset)), none)

    val isHelix = meta.platform.useHelixGCBarriers
    val alignment: Long =
      if (isHelix) helixAlignment(meta.config).toLong
      else Alignment.toLong

    def bump(size: nir.Val, small: nir.Val): Unit = {
      val fastL, slowL, joinL = fresh()
      if (isHelix) {
        // PITFALL: `helixCurrentTlab_storage` is a pointer to `self->tlab` (or
        // `&helixEmptyTlabSentinel` with cursor == limit == 0 when unattached).
        // Atomic monotonic loads prevent LLVM from hoisting cursor/limit across
        // STW safepoints (which retire TLABs to 0/0) and avoid load-pair
        // store-forwarding stalls against the previous cursor store.
        val tlabAddr =
          if (meta.platform.isMultithreadingEnabled)
            buf.call(ThreadLocalAddressSig, ThreadLocalAddress, Seq(HelixCurrentTlab), none)
          else HelixCurrentTlab
        val tlab = buf.load(nir.Type.Ptr, tlabAddr, none)
        val cursorField = field(tlab, HelixCursorOffset)
        val start = buf.load(nir.Type.Ptr, cursorField, none, Some(nir.MemoryOrder.Monotonic))
        val limit = buf.load(nir.Type.Ptr, field(tlab, HelixLimitOffset), none, Some(nir.MemoryOrder.Monotonic))
        val end = buf.elem(nir.Type.Byte, start, Seq(size), none)
        val inLimit = buf.comp(nir.Comp.Ule, nir.Type.Ptr, end, limit, none)
        val fits = if (small == nir.Val.True) inLimit else buf.bin(nir.Bin.And, nir.Type.Bool, small, inLimit, none)
        val likely = buf.call(ExpectSig, Expect, Seq(fits, nir.Val.True), none)
        buf.branch(likely, nir.Next(fastL), nir.Next(slowL))

        buf.label(fastL)
        // Atomic monotonic store matches HelixGC.c's relaxed atomic cursor store
        // so concurrent heap-metric readers stay TSan-clean at zero extra cost.
        buf.store(nir.Type.Ptr, cursorField, end, none, Some(nir.MemoryOrder.Monotonic))
        // Prefetch ahead (288B = 36 words, matching HelixGC.c); zero allocBitmap RMWs.
        val ahead = field(start, PrefetchDistance)
        buf.call(PrefetchSig, Prefetch, Seq(ahead, nir.Val.Int(0), nir.Val.Int(3), nir.Val.Int(1)), none)
        init(start)
        buf.jump(joinL, Seq(buf.conv(nir.Conv.Bitcast, ty, start, none)))
      } else {
        val mutatorThread =
          if (meta.platform.isMultithreadingEnabled)
            buf.call(ThreadLocalAddressSig, ThreadLocalAddress, Seq(CurrentMutatorThread), none)
          else CurrentMutatorThread
        val allocator = buf.load(nir.Type.Ptr, field(mutatorThread, AllocatorOffset), none)
        val cursorField = field(allocator, CursorOffset)
        /* The collector clears the allocator of a thread stopped at a safepoint poll, which LLVM sees as touching no
         * memory: atomic loads keep it from reusing a cursor or limit read before the poll. They also keep it from
         * loading both as a pair, which would overlap the store of the previous allocation and wait for it.
         */
        val start = buf.load(nir.Type.Ptr, cursorField, none, Some(nir.MemoryOrder.Monotonic))
        val limit = buf.load(nir.Type.Ptr, field(allocator, LimitOffset), none, Some(nir.MemoryOrder.Monotonic))
        // Without a block both are null, no size fits
        val end = buf.elem(nir.Type.Byte, start, Seq(size), none)
        val inLimit = buf.comp(nir.Comp.Ule, nir.Type.Ptr, end, limit, none)
        val fits = if (small == nir.Val.True) inLimit else buf.bin(nir.Bin.And, nir.Type.Bool, small, inLimit, none)
        val likely = buf.call(ExpectSig, Expect, Seq(fits, nir.Val.True), none)
        buf.branch(likely, nir.Next(fastL), nir.Next(slowL))

        buf.label(fastL)
        buf.store(nir.Type.Ptr, cursorField, end, none)
        val objectMetaBase = buf.load(nir.Type.Ptr, field(allocator, ObjectMetaBaseOffset), none)
        val address = buf.conv(nir.Conv.Ptrtoint, nir.Type.Long, start, none)
        val index = buf.bin(nir.Bin.Lshr, nir.Type.Long, address, nir.Val.Long(AlignmentShift), none)
        val objectMeta = buf.elem(nir.Type.Byte, objectMetaBase, Seq(index), none)
        buf.store(nir.Type.Byte, objectMeta, nir.Val.Byte(Allocated.toByte), none)
        // Prefetch for reading, high locality, data
        val ahead = field(start, PrefetchDistance)
        buf.call(PrefetchSig, Prefetch, Seq(ahead, nir.Val.Int(0), nir.Val.Int(3), nir.Val.Int(1)), none)
        init(start)
        buf.jump(joinL, Seq(buf.conv(nir.Conv.Bitcast, ty, start, none)))
      }

      buf.label(slowL)
      buf.jump(joinL, Seq(genSlow))
      buf.label(joinL, Seq(nir.Val.Local(n, ty)))
    }

    precomputedSmall match {
      case Some(small) =>
        bump(bytes, small)
      case None =>
        bytes match {
          case nir.Val.Size(bytes) =>
            val size = math.max(alignment, MemoryLayout.align(bytes, alignment))
            if (size < MaxSize) bump(nir.Val.Size(size), nir.Val.True)
            else buf.let(n, nir.Op.Copy(genSlow), none)
          case _ =>
            val unaligned = buf.bin(nir.Bin.Iadd, nir.Type.Size, bytes, nir.Val.Size(alignment - 1), none)
            val size = buf.bin(nir.Bin.And, nir.Type.Size, unaligned, nir.Val.Size(-alignment), none)
            bump(size, buf.comp(nir.Comp.Ult, nir.Type.Size, size, nir.Val.Size(MaxSize), none))
        }
    }
  }
}
