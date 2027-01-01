// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.linker._
import scalanative.nir.ControlFlow.{Block, Graph}

/** Independent post-lowering NIR translation validator for Helix GC barriers.
 *
 *  Invoked automatically at the end of [[Lower]] on every lowered [[nir.Defn.Define]] whenever `platform.useHelixGCBarriers` is active, without sharing mutable
 *  dataflow state with [[HelixLowering]]. Mechanically enforces the six compiler-to-runtime soundness invariants proven sufficient in
 *  `nativelib/src/test/formal/helix/HelixBarrierSoundness.lean` (`verified_program_sound`, `cfg_fixpoint_implies_all_paths_sound`,
 *  `lvb_phi_merge_closed_sound`):
 *    - `V1`: Zero unlowered high-level heap/reference NIR ops or raw `atomic_compare_exchange_*_{intptr,ref}` calls survive lowering, and small
 *      conservative-field classes (`BoxedPtr`, `CStruct*`, `CArray`) never bypass dedicated region isolation via `scalanative_GC_alloc_small`.
 *    - `V2`: Post-load & raw-to-reference (`Bitcast` / `Inttoptr` / `atomic_{load,exchange}`) Loaded Value Barrier (LVB) completeness with per-block
 *      `evacActive != 0` Must-dominance, closed universal `.forall` `doneL` merge verification, and zero `rawTainted` non-LVB use-site escapes.
 *    - `V3`: Pre-write Yuasa-SATB barrier completeness on non-fresh heap reference/pointer/`Ptrtoint`/atomic overwrites via monotone CFG fixed-point dataflow.
 *    - `V4`: Post-write generational card-mark completeness (`cardTableBias`, bounds-checked `cardTable`, or `scalanative_GC_helix_card_fast`) and atomic
 *      tearing freedom (`memoryOrder.isDefined`) on non-fresh heap reference/`Ptrtoint`/atomic stores across all CFG paths.
 *    - `V5`: Per-SSA-value `BoxedPtr` (`scala.scalanative.unsafe.Ptr`) escape-site owner registration dominance
 *      (`scalanative_GC_helix_register_raw_ptr_owner`).
 *    - `V6`: Post-safepoint fresh-allocation & cached-flag invalidation across arbitrary CFG paths, loops, and `Unwind` edges.
 */
private[scalanative] final class HelixBarrierVerificationException(
    val defnName: nir.Global,
    val rule: String,
    val detail: String
) extends IllegalStateException(s"[HelixBarrierVerifier:$rule] ${defnName.show}: $detail")

private[scalanative] object HelixBarrierVerifier {
  import HelixBarriers._

  private val LoadBarrierExterns: Set[String] = Set(
    "scalanative_GC_helix_load_barrier",
    "scalanative_GC_helix_load_barrier_fast",
    "scalanative_GC_helix_load_barrier_wide",
    "scalanative_GC_helix_load_barrier_wide_fast"
  )

  private val FastLoadBarrierExterns: Set[String] = Set(
    "scalanative_GC_helix_load_barrier_fast",
    "scalanative_GC_helix_load_barrier_wide_fast"
  )

  private val WeakRefBarrierExterns: Set[String] = Set(
    GCHelixWeakRefGetName,
    GCHelixWeakRefRefersToName
  )

  private val SatbBarrierExterns: Set[String] = Set(
    "scalanative_GC_helix_satb_barrier",
    "scalanative_GC_helix_satb_fast",
    "scalanative_GC_helix_satb_barrier_wide",
    "scalanative_GC_helix_satb_wide_fast"
  )

  private val HelixResolvedAtomicRefLoadExterns: Set[String] = Set(
    "scalanative_GC_helix_atomic_load_ref",
    "scalanative_GC_helix_atomic_exchange_ref",
    "scalanative_GC_helix_load_ref_compressed_cold"
  )

  private val RawAtomicLoadOrExchangeExterns: Set[String] =
    HelixAtomicLoadNames ++
      HelixAtomicExchangeNames ++
      HelixAtomicRefLoadNames ++
      HelixAtomicRefExchangeNames

  private val RawAtomicStoreOrExchangeExterns: Set[String] =
    HelixAtomicStoreNames ++
      HelixAtomicExchangeNames ++
      HelixAtomicRefStoreNames ++
      HelixAtomicRefExchangeNames

  private val RawAtomicCasExterns: Set[String] =
    HelixAtomicCasNames ++ HelixAtomicRefCasNames

  private val PinRefRegExterns: Set[String] = Set(
    "scalanative_GC_helix_pin_ref_reg",
    "scalanative_GC_helix_pin_ref_reg_nonnull"
  )

  private val CardFastExternName = "scalanative_GC_helix_card_fast"
  private val RegisterRawPtrOwnerExternName =
    "scalanative_GC_helix_register_raw_ptr_owner"

  /** `HelixCompressedLowering`'s out-of-line decode and encode helpers of precise-stack builds: one call stands for the whole inline sequence. They never
   *  reach a safepoint, and the decoded or encoded reference is their only argument.
   */
  private val LateDecodeExterns: Set[String] =
    LateRefHelper.all.filter(_.isDecode).flatMap(h => externName(h.name)).toSet

  private val LateEncodeExterns: Set[String] =
    LateRefHelper.all.filterNot(_.isDecode).flatMap(h => externName(h.name)).toSet

  private val DecodeExterns: Set[String] =
    LateDecodeExterns + "scalanative_GC_helix_decompress_offheap"

  private val EncodeExterns: Set[String] =
    LateEncodeExterns + "scalanative_GC_helix_compress_offheap"

  // Method-entry prologue safepoints emitted before any constructor body
  // instructions: while `this` is still completely untouched (`ctorThisState == 2`),
  // all reference fields of `this` remain null across these calls.
  private val PrologueSafepointExterns: Set[String] = Set(
    "scalanative_GC_helix_yield_slow",
    "scalanative_GC_yield",
    "scalanative_StackOverflowGuards_check",
    "scalanative_StackOverflowGuards_poll"
  )

  private val SafepointFreeHelixExterns: Set[String] =
    LoadBarrierExterns ++
      DecodeExterns ++
      EncodeExterns ++
      SatbBarrierExterns ++
      WeakRefBarrierExterns ++
      RawAtomicLoadOrExchangeExterns ++
      RawAtomicStoreOrExchangeExterns ++
      PinRefRegExterns ++
      HelixResolvedAtomicRefLoadExterns ++
      Set(
        CardFastExternName,
        RegisterRawPtrOwnerExternName,
        "scalanative_GC_helix_pin",
        "scalanative_GC_helix_pin_raw_ptr",
        "scalanative_GC_helix_atomic_cas_intptr",
        "scalanative_GC_helix_atomic_store_ref",
        "scalanative_GC_helix_atomic_cas_ref",
        "scalanative_GC_helix_store_ref_compressed_cold"
      )

  private val HeapArrayAllocMethods: Set[nir.Global] =
    Lower.allArrayHeapAlloc.toSet + Lower.typedArrayHeapAlloc

  // `Global.Member.sig` stores mangled `nir.Sig`, never `Sig.Unmangled`.
  private val TypeGeneratedSig: nir.Sig =
    nir.Sig.Generated("type").mangled

  private def fail(defnName: nir.Global, rule: String, msg: String): Nothing =
    throw new HelixBarrierVerificationException(defnName, rule, msg)

  private def isPointerSizedIntType(
      ty: nir.Type,
      is32Bit: Boolean
  ): Boolean = ty match {
    case nir.Type.Size => true
    case nir.Type.Long => !is32Bit
    case nir.Type.Int  => is32Bit
    case _             => false
  }

  private def isBoxedPtrType(ty: nir.Type): Boolean = ty match {
    case nir.Type.Ref(name, _, _) => name == nir.Rt.BoxedPtr.name
    case _                        => false
  }

  private def isBoxedPtrVal(v: nir.Val): Boolean =
    v != nir.Val.Null && !v.isInstanceOf[nir.Val.Zero] && isBoxedPtrType(v.ty)

  def verify(
      defn: nir.Defn.Define,
      origInsts: Seq[nir.Inst],
      loweredInsts: Seq[nir.Inst],
      versionedInsts: Seq[nir.Inst] = Nil
  )(implicit meta: Metadata): Unit = {
    if (!meta.platform.useHelixGCBarriers || loweredInsts.isEmpty) return

    implicit val analysis: ReachabilityAnalysis.Result = meta.analysis
    val progAnalysis = meta.helixLoweringAnalysis
    val defnName = defn.name
    val is32Bit = meta.platform.is32Bit

    // -------------------------------------------------------------------------
    // V1: Zero unlowered high-level NIR ops, zero raw atomic CAS, & raw-ptr box isolation
    // -------------------------------------------------------------------------
    loweredInsts.foreach {
      case nir.Inst.Let(_, op, _) =>
        op match {
          case _: nir.Op.Fieldload | _: nir.Op.Fieldstore | _: nir.Op.Field | _: nir.Op.Arrayload | _: nir.Op.Arraystore | _: nir.Op.Arraylength |
              _: nir.Op.Arrayalloc | _: nir.Op.Classalloc | _: nir.Op.Box | _: nir.Op.Unbox | _: nir.Op.Module | _: nir.Op.Lambda | _: nir.Op.Var |
              _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Method | _: nir.Op.Dynmethod | _: nir.Op.Is | _: nir.Op.As | _: nir.Op.SizeOf |
              _: nir.Op.AlignmentOf =>
            fail(defnName, "V1", s"Unlowered high-level NIR op survived lowering: ${op.show}")

          case nir.Op.Call(_, nir.Val.Global(callee, _), _) if externName(callee).exists(RawAtomicCasExterns.contains) =>
            fail(
              defnName,
              "V1",
              s"Unlowered raw pointer/reference CAS ${callee.show} survived lowering without scalanative_GC_helix_atomic_cas_{intptr,ref}"
            )

          // Note: reference/pointer/compressed NIR `Op.CmpXchg` is verified in the
          // flow-aware V1/V4/V5 pass below (allowed strictly when dominated by
          // `(evacActive | markingActive) == 0` with post-write card mark on success).

          case nir.Op.Call(_, nir.Val.Global(callee, _), args)
              if externName(callee).exists(nm =>
                nm == "scalanative_GC_alloc_small" ||
                  HelixBarriers.isHelixSizeSpecializedSmallAlloc(nm) ||
                  HelixBarriers.isHelixSmallArrayAlloc(nm) ||
                  HelixBarriers.isHelixStrideSpecializedArrayAlloc(nm)
              ) =>
            if (externName(callee).exists(nm =>
                  HelixBarriers.isHelixSmallArrayAlloc(nm) ||
                    HelixBarriers.isHelixStrideSpecializedArrayAlloc(nm)
                )) {
              args.headOption match {
                case Some(nir.Val.Global(nir.Global.Member(clsName, sig), _))
                    if sig == TypeGeneratedSig &&
                      clsName == nir.Rt.BlobArray.name =>
                  fail(
                    defnName,
                    "V1",
                    "BlobArray allocated via scalanative_GC_helix_alloc_small_array instead of scalanative_GC_helix_alloc_blob_array"
                  )
                case _ => ()
              }
            }
            args.headOption match {
              case Some(nir.Val.Global(nir.Global.Member(clsName, sig), _)) if sig == TypeGeneratedSig =>
                meta.analysis.infos.get(clsName) match {
                  case Some(cls: Class)
                      if meta.layout(cls).hasConservativeFields &&
                        !HelixLoweringAnalysis.isModuleLoadClassAlloc(cls, defnName) =>
                    fail(
                      defnName,
                      "V1",
                      s"Conservative-field class ${clsName.show} allocated via scalanative_GC_alloc_small instead of scalanative_GC_helix_alloc_raw_ptr_box"
                    )
                  case _ => ()
                }
              case _ => ()
            }

          case _ => ()
        }
      case _ => ()
    }

    val loweredCfg = Graph(loweredInsts)
    val reachableBlocks = loweredCfg.all
    if (reachableBlocks.isEmpty) return

    val expectedModuleSlotOpt: Option[nir.Global] = defnName match {
      case nir.Global.Member(owner, sig) if sig.unmangled == nir.Sig.Generated("load") =>
        Some(owner.member(nir.Sig.Generated("slot")))
      case _ => None
    }

    // -------------------------------------------------------------------------
    // Pass 1: Independent SSA Provenance over Reachable Lowered Blocks
    // -------------------------------------------------------------------------
    val defOps = mutable.LongMap.empty[nir.Op]
    val aliasRoot = mutable.LongMap.empty[Long]
    val stackDerived = mutable.Set.empty[Long]
    val moduleSlotPtrs = mutable.Set.empty[Long]
    val helixStateElemIdx = mutable.LongMap.empty[Int]
    val loadedStateFieldIdx = mutable.LongMap.empty[Int]
    val cardTablePtrIds = mutable.Set.empty[Long]
    val csetTablePtrIds = mutable.Set.empty[Long]
    val regionShiftValIds = mutable.Set.empty[Long]
    val heapSizeValIds = mutable.Set.empty[Long]
    val heapBaseValIds = mutable.Set.empty[Long]
    val directDecodedFromEnc = mutable.LongMap.empty[Long]
    val directDecodedRootEncSets = mutable.LongMap.empty[Set[Long]]
    val encDerivedRootSets = mutable.LongMap.empty[Set[Long]]
    val directNullCheckZextInttoptrs = mutable.Set.empty[Long]
    // Casts from an integer to a raw pointer that the program itself makes, such
    // as a socket handle kept in a boxed Int. References are never integers
    // before lowering, and lowering gives every decode a fresh id, so the integer
    // cannot be a compressed reference, whatever field it was loaded from. Loop
    // versioning copies such casts under ids of their own (`versionedInsts`).
    val programIntToRawPtrCasts = mutable.Set.empty[Long]
    // The other way round, the low half of a raw pointer that the program takes
    // is no encoded reference.
    val programRawPtrToIntCasts = mutable.Set.empty[Long]
    if (meta.usesCompressedRefs) (origInsts.iterator ++ versionedInsts.iterator).foreach {
      case nir.Inst.Let(id, nir.Op.Conv(nir.Conv.Inttoptr, nir.Type.Ptr, _), _) =>
        programIntToRawPtrCasts += id.id
      case nir.Inst.Let(id, nir.Op.Conv(nir.Conv.Ptrtoint, _, src), _) if src.ty == nir.Type.Ptr =>
        programRawPtrToIntCasts += id.id
      case _ => ()
    }
    val decodedFromEnc = mutable.LongMap.empty[Long]
    val decodedTargetTypes = mutable.LongMap.empty[nir.Type]
    val encodedOrigSources = mutable.LongMap.empty[Set[nir.Val]]
    val ptrtointTainted = mutable.Set.empty[Long]
    val elemBaseAndField = mutable.LongMap.empty[(nir.Val, Option[Field], Boolean)]
    val slotKeyMap = mutable.LongMap.empty[(Long, Seq[Long])]
    val helixTlabAddrIds = mutable.Set.empty[Long]
    val helixTlabPtrIds = mutable.Set.empty[Long]
    val helixTlabCursorValIds = mutable.Set.empty[Long]

    def canonId(id: Long): Long = {
      var cur = id
      var steps = 0
      val maxSteps = aliasRoot.size
      var next = aliasRoot.getOrElse(cur, -1L)
      while (next != -1L && steps <= maxSteps) {
        cur = next
        next = aliasRoot.getOrElse(cur, -1L)
        steps += 1
      }
      cur
    }

    def canonValId(v: nir.Val): Option[Long] = v match {
      case nir.Val.Local(id, _) => Some(canonId(id.id))
      case _                    => None
    }

    def isHelixTlabGlobal(v: nir.Val): Boolean = v match {
      case nir.Val.Global(g, _) => g == AllocationFastPath.HelixCurrentTlabName
      case _                    => false
    }

    def isHelixTlabAddrVal(v: nir.Val): Boolean =
      isHelixTlabGlobal(v) || (v match {
        case nir.Val.Local(id, _) => helixTlabAddrIds.contains(canonId(id.id))
        case _                    => false
      })

    def isHelixTlabPtrVal(v: nir.Val): Boolean = v match {
      case nir.Val.Local(id, _) => helixTlabPtrIds.contains(canonId(id.id))
      case _                    => false
    }

    def helixTlabBumpStartId(
        slotPtr: nir.Val,
        storeVal: nir.Val
    ): Option[Long] = {
      if (!isHelixTlabPtrVal(slotPtr)) return None
      canonValId(storeVal).flatMap(defOps.get) match {
        case Some(nir.Op.Elem(nir.Type.Byte, startPtr, Seq(_))) =>
          canonValId(startPtr).filter(helixTlabCursorValIds.contains)
        case _ => None
      }
    }

    // The finished instance of a module: any function reads it, only the
    // `load` function of the module writes it
    def isModuleReadyVal(v: nir.Val): Boolean = v match {
      case nir.Val.Global(nir.Global.Member(_, sig), _) =>
        sig.unmangled == nir.Sig.Generated("ready")
      case _ => false
    }
    def isOwnModuleReadyVariable(g: nir.Global): Boolean =
      expectedModuleSlotOpt.exists { slot =>
        g == slot.top.member(nir.Sig.Generated("ready"))
      }

    def isModuleSlotVal(v: nir.Val): Boolean = v match {
      case nir.Val.Global(g, _) =>
        expectedModuleSlotOpt.contains(g) || isOwnModuleReadyVariable(g)
      case nir.Val.Local(id, _) => moduleSlotPtrs.contains(canonId(id.id))
      case _                    => false
    }

    def isStackVal(v: nir.Val): Boolean = v match {
      case nir.Val.Local(id, _) => stackDerived.contains(canonId(id.id))
      case _                    => false
    }

    def lookupFieldMatchingStruct(
        cls0: Class,
        structTy: nir.Type.StructValue,
        idx: Int
    ): Option[Field] = {
      var curOpt: Option[Class] = Some(cls0)
      while (curOpt.isDefined) {
        val cur = curOpt.get
        val fl = meta.layout(cur)
        if (fl.struct == structTy) {
          return fl.entries.find(fld => fl.index(fld) == idx)
        }
        curOpt = cur.parent
      }
      None
    }

    def encodePathKey(indexes: Seq[nir.Val]): Seq[Long] =
      indexes.map {
        case nir.Val.Int(i)       => i.toLong
        case nir.Val.Long(l)      => l
        case nir.Val.Size(s)      => s
        case nir.Val.Local(id, _) => (1L << 60) | canonId(id.id)
        case other                => other.hashCode().toLong
      }

    def slotIdentityKey(v: nir.Val): (Long, Seq[Long]) = v match {
      case nir.Val.Local(id, _) =>
        val cid = canonId(id.id)
        slotKeyMap.getOrElse(cid, (cid, Nil))
      case other =>
        (other.hashCode().toLong | (1L << 61), Nil)
    }

    reachableBlocks.foreach { blk =>
      blk.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          val lid = id.id
          defOps(lid) = op
          op match {
            case _: nir.Op.Stackalloc =>
              stackDerived += lid
            case nir.Op.Copy(v) =>
              if (isModuleSlotVal(v)) moduleSlotPtrs += lid
              v match {
                case nir.Val.Local(src, _) =>
                  aliasRoot(lid) = canonId(src.id)
                case _ => ()
              }
            case nir.Op.Conv(nir.Conv.Bitcast, _, v) =>
              v match {
                case nir.Val.Local(src, _) =>
                  aliasRoot(lid) = canonId(src.id)
                case _ => ()
              }
            case nir.Op.Call(_, nir.Val.Global(callee, _), Seq(arg)) if externName(callee).exists(PinRefRegExterns.contains) =>
              arg match {
                case nir.Val.Local(src, _) =>
                  aliasRoot(lid) = canonId(src.id)
                case _ => ()
              }
            case nir.Op.Elem(elemTy, ptr, indexes) =>
              ptr match {
                case nir.Val.Global(GCHelixStateName, _) =>
                  indexes match {
                    case Seq(_, nir.Val.Int(idx)) =>
                      helixStateElemIdx(lid) = idx
                    case _ => ()
                  }
                case _ =>
                  if (isStackVal(ptr)) {
                    stackDerived += lid
                  }
                  val baseKey = slotIdentityKey(ptr)
                  slotKeyMap(lid) = (baseKey._1, baseKey._2 ++ encodePathKey(indexes))
                  val fieldOpt: Option[Field] = (elemTy, ptr.ty, indexes) match {
                    case (structTy: nir.Type.StructValue, ClassRef(cls), Seq(nir.Val.Int(0), nir.Val.Int(fIdx))) =>
                      lookupFieldMatchingStruct(cls, structTy, fIdx)
                    case _ => None
                  }
                  val parentIsRefArrayElem: Boolean = ptr match {
                    case nir.Val.Local(pId, _) =>
                      elemBaseAndField.get(canonId(pId.id)).exists(_._3)
                    case _ => false
                  }
                  val baseIsRefArray: Boolean =
                    parentIsRefArrayElem || (ptr.ty match {
                      case nir.Type.Array(et, _) =>
                        isHelixReferenceType(et) && !progAnalysis
                          .isOffHeapOnlyType(et)
                      case ClassRef(cls) =>
                        cls.name == nir.Rt.ObjectArray.name ||
                          (cls.isSyntheticArray &&
                          cls.parent.exists(_.name == nir.Rt.ObjectArray.name))
                      case _ => false
                    })
                  val arrayHdrBytes = meta.layouts.ArrayHeader.size.toLong
                  val isArrayOrObjectHeaderGep: Boolean =
                    elemTy == meta.layouts.ArrayHeader.layout ||
                      elemTy == meta.layouts.ObjectHeader.layout ||
                      (elemTy match {
                        case nir.Type.StructValue(
                              Seq(hdrTy, _: nir.Type.ArrayValue)
                            ) if hdrTy == meta.layouts.ArrayHeader.layout =>
                          indexes match {
                            case Seq(nir.Val.Int(0), nir.Val.Int(0), _*) => true
                            case _                                       => false
                          }
                        case _ => false
                      }) ||
                      (elemTy == nir.Type.Byte && !parentIsRefArrayElem && (indexes match {
                        case Seq(nir.Val.Int(off)) =>
                          off.toLong >= 0L && off.toLong < arrayHdrBytes
                        case Seq(nir.Val.Long(off)) =>
                          off >= 0L && off < arrayHdrBytes
                        case Seq(nir.Val.Size(off)) =>
                          off >= 0L && off < arrayHdrBytes
                        case _ => false
                      }))
                  val isRefArrayElem: Boolean =
                    baseIsRefArray && !isArrayOrObjectHeaderGep
                  val rootBase = ptr match {
                    case nir.Val.Local(pId, _) =>
                      elemBaseAndField
                        .get(canonId(pId.id))
                        .map(_._1)
                        .getOrElse(ptr)
                    case _ => ptr
                  }
                  elemBaseAndField(lid) = (rootBase, fieldOpt, isRefArrayElem)
              }
            case _ => ()
          }
        case _ => ()
      }
    }

    // Convergent fixed-point pass for state loads, compressed encode/decode, and Ptrtoint taint
    val heapDecBaseVals = mutable.Set.empty[Long]
    val staticDecBaseVals = mutable.Set.empty[Long]
    val encDerivedInts = mutable.LongMap.empty[Long]
    val encodeAddrSource = mutable.LongMap.empty[nir.Val]

    def isSmallTagMask(v: nir.Val): Boolean = {
      def isLowMask(c: Long): Boolean =
        c >= 0L && c <= 0xffffL && ((c & (c + 1L)) == 0L)
      v match {
        case nir.Val.Int(c)  => isLowMask(c.toLong)
        case nir.Val.Long(c) => isLowMask(c)
        case nir.Val.Size(c) => isLowMask(c)
        case _               => false
      }
    }

    // Peel raw-pointer encoding glue (`PinRefReg`, `Bitcast[ptr]`, `Copy` of `ptr`)
    // without stripping past an already-typed `RefKind` (e.g. a narrowed immortal
    // subtype or `BoxedPtr` whose lowered `Op.Copy` points back to `java.lang.Object`).
    def unwrapEncodeSource(v0: nir.Val): nir.Val = {
      var cur = v0
      var steps = 0
      val maxSteps = defOps.size
      var done = false
      while (!done && steps <= maxSteps && cur.ty == nir.Type.Ptr) {
        cur match {
          case nir.Val.Local(sid, _) =>
            defOps.get(sid.id) match {
              case Some(nir.Op.Conv(nir.Conv.Bitcast, _, inner)) =>
                cur = inner
                steps += 1
              case Some(nir.Op.Copy(inner)) =>
                cur = inner
                steps += 1
              case Some(nir.Op.Call(_, nir.Val.Global(c, _), Seq(inner))) if externName(c).exists(PinRefRegExterns.contains) =>
                cur = inner
                steps += 1
              case _ =>
                done = true
            }
          case _ =>
            done = true
        }
      }
      cur
    }

    // A late encode takes a `java.lang.Object`, so the value it stores can sit
    // behind one widening `Bitcast` that would hide a `BoxedPtr` or immortal type.
    def unwrapLateEncodeSource(v: nir.Val): nir.Val = v match {
      case nir.Val.Local(id, _) =>
        defOps.get(id.id) match {
          case Some(nir.Op.Conv(nir.Conv.Bitcast, nir.Rt.Object, inner)) => unwrapEncodeSource(inner)
          case _                                                         => v
        }
      case _ => v
    }

    var changed = true
    while (changed) {
      changed = false
      reachableBlocks.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val param = blk.params(pIdx)
            val pid = param.id.id
            val allStack = blk.inEdges.forall { e =>
              e.next match {
                case nir.Next.Label(_, args) if pIdx < args.size =>
                  isStackVal(args(pIdx))
                case _ => false
              }
            }
            if (allStack && stackDerived.add(pid)) changed = true
            if (!decodedFromEnc.contains(pid)) {
              var commonEncOpt: Option[Long] = None
              val allSameEnc = blk.inEdges.forall { e =>
                e.next match {
                  case nir.Next.Label(_, args) if pIdx < args.size =>
                    canonValId(args(pIdx)).flatMap(decodedFromEnc.get) match {
                      case Some(enc) =>
                        commonEncOpt match {
                          case None      => commonEncOpt = Some(enc); true
                          case Some(cur) => cur == enc
                        }
                      case None => false
                    }
                  case _ => false
                }
              }
              if (allSameEnc) {
                commonEncOpt.foreach { enc =>
                  decodedFromEnc(pid) = enc
                  changed = true
                }
              }
            }
            blk.inEdges.foreach { e =>
              e.next match {
                case nir.Next.Label(_, args) if pIdx < args.size =>
                  args(pIdx) match {
                    case nir.Val.Local(aid, _) =>
                      val caid = canonId(aid.id)
                      encodedOrigSources.get(caid).foreach { srcs =>
                        val prev = encodedOrigSources.getOrElse(pid, Set.empty)
                        if (!srcs.subsetOf(prev)) {
                          encodedOrigSources(pid) = prev ++ srcs
                          changed = true
                        }
                      }
                      encDerivedRootSets.get(caid).foreach { roots =>
                        val prev = encDerivedRootSets.getOrElse(pid, Set.empty)
                        if (!roots.subsetOf(prev)) {
                          encDerivedRootSets(pid) = prev ++ roots
                          changed = true
                        }
                      }
                      if (ptrtointTainted.contains(caid) &&
                          isPointerSizedIntType(param.ty, is32Bit) &&
                          ptrtointTainted.add(pid)) {
                        changed = true
                      }
                    case _ => ()
                  }
                case _ => ()
              }
            }
            pIdx += 1
          }
        }

        blk.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            val lid = id.id
            op match {
              case nir.Op.Elem(_, ptr, _) =>
                if (isStackVal(ptr) && stackDerived.add(lid)) changed = true

              case nir.Op.Call(_, nir.Val.Global(callee, _), Seq(arg))
                  if callee == AllocationFastPath.ThreadLocalAddressName &&
                    isHelixTlabGlobal(arg) =>
                if (helixTlabAddrIds.add(lid)) changed = true

              case nir.Op.Load(ty, ptr, memOrder, _, _) =>
                if (ty == nir.Type.Ptr && isHelixTlabAddrVal(ptr)) {
                  if (helixTlabPtrIds.add(lid)) changed = true
                } else if (ty == nir.Type.Ptr &&
                    memOrder.contains(nir.MemoryOrder.Monotonic) &&
                    isHelixTlabPtrVal(ptr)) {
                  if (helixTlabCursorValIds.add(lid)) changed = true
                }
                ptr match {
                  case nir.Val.Global(GCHelixStateName, _) if ty == nir.Type.Int =>
                    loadedStateFieldIdx(lid) = -100
                  case nir.Val.Local(p, _) =>
                    val cp = canonId(p.id)
                    helixStateElemIdx.get(cp).foreach { idx =>
                      loadedStateFieldIdx(lid) = idx
                      if (idx == GCHelixStateCardTableIdx.value ||
                          idx == GCHelixStateCardTableBiasIdx.value) {
                        cardTablePtrIds += lid
                      } else if (idx == GCHelixStateCSetTableIdx.value) {
                        csetTablePtrIds += lid
                      } else if (idx == GCHelixStateRegionShiftIdx.value) {
                        regionShiftValIds += lid
                      } else if (idx == GCHelixStateHeapSizeIdx.value) {
                        heapSizeValIds += lid
                      } else if (idx == GCHelixStateHeapBaseIdx.value) {
                        heapBaseValIds += lid
                      } else if (idx == GCHelixStateHeapDecodeBaseIdx.value) {
                        heapDecBaseVals += lid
                      } else if (idx == GCHelixStateStaticDecodeBaseIdx.value) {
                        staticDecBaseVals += lid
                      }
                    }
                    if (ty == nir.Type.Int && !isStackVal(ptr) && !isModuleSlotVal(ptr)) {
                      if (!encDerivedInts.contains(lid)) {
                        encDerivedInts(lid) = lid
                        changed = true
                      }
                      if (!encDerivedRootSets.contains(lid)) {
                        encDerivedRootSets(lid) = Set(lid)
                        changed = true
                      }
                    }
                  case _ => ()
                }

              case nir.Op.AtomicLoad(nir.Type.Int, ptr, _) if !isStackVal(ptr) && !isModuleSlotVal(ptr) =>
                if (!encDerivedInts.contains(lid)) {
                  encDerivedInts(lid) = lid
                  changed = true
                }
                if (!encDerivedRootSets.contains(lid)) {
                  encDerivedRootSets(lid) = Set(lid)
                  changed = true
                }

              case nir.Op.Bin(nir.Bin.And, nir.Type.Int, nir.Val.Local(l, _), nir.Val.Int(mask))
                  if loadedStateFieldIdx.get(canonId(l.id)).contains(-100) &&
                    (mask == 0x00ffffff || mask == 0x00ff00ff || mask == 0x0000ffff) =>
                loadedStateFieldIdx(lid) =
                  if (mask == 0x0000ffff) -103 else -101

              case nir.Op.Bin(nir.Bin.Or, nir.Type.Byte, nir.Val.Local(l, _), nir.Val.Local(r, _)) =>
                val li = loadedStateFieldIdx.get(canonId(l.id))
                val ri = loadedStateFieldIdx.get(canonId(r.id))
                if ((li.contains(GCHelixStateEvacIdx.value) && ri.contains(GCHelixStateMarkingIdx.value)) ||
                    (li.contains(GCHelixStateMarkingIdx.value) && ri.contains(GCHelixStateEvacIdx.value))) {
                  loadedStateFieldIdx(lid) = -103
                } else if (li.exists(i => i == GCHelixStateEvacIdx.value || i == GCHelixStateWeakProcFlagsIdx.value || i == -102 || i == -103) &&
                    ri.exists(i =>
                      i == GCHelixStateEvacIdx.value || i == GCHelixStateMarkingIdx.value || i == GCHelixStateWeakProcFlagsIdx.value || i == -102 || i == -103
                    )) {
                  loadedStateFieldIdx(lid) = -102
                }

              case nir.Op.Conv(nir.Conv.Zext, _, nir.Val.Local(s, _)) =>
                val cs = canonId(s.id)
                if (regionShiftValIds.contains(cs)) {
                  regionShiftValIds += lid
                }
                encDerivedInts.get(cs).foreach { rootEnc =>
                  if (!encDerivedInts.contains(lid)) {
                    encDerivedInts(lid) = rootEnc
                    changed = true
                  }
                }
                encDerivedRootSets.get(cs).foreach { roots =>
                  val prev = encDerivedRootSets.getOrElse(lid, Set.empty)
                  if (!roots.subsetOf(prev)) {
                    encDerivedRootSets(lid) = prev ++ roots
                    changed = true
                  }
                }
                if (ptrtointTainted.contains(cs) &&
                    isPointerSizedIntType(op.resty, is32Bit) &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Conv(
                    nir.Conv.Sext | nir.Conv.Trunc | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                    dstTy,
                    nir.Val.Local(s, _)
                  ) =>
                val cs = canonId(s.id)
                encodeAddrSource.get(cs).foreach { origSrc =>
                  if (dstTy == nir.Type.Int) {
                    val prev = encodedOrigSources.getOrElse(lid, Set.empty)
                    if (!prev.contains(origSrc)) {
                      encodedOrigSources(lid) = prev + origSrc
                      changed = true
                    }
                  }
                }
                encDerivedRootSets.get(cs).foreach { roots =>
                  val prev = encDerivedRootSets.getOrElse(lid, Set.empty)
                  if (!roots.subsetOf(prev)) {
                    encDerivedRootSets(lid) = prev ++ roots
                    changed = true
                  }
                }
                if (ptrtointTainted.contains(cs) &&
                    isPointerSizedIntType(dstTy, is32Bit) &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Bin(nir.Bin.Shl, _, nir.Val.Local(l, _), _) =>
                val cl = canonId(l.id)
                encDerivedInts.get(cl).foreach { rootEnc =>
                  if (!encDerivedInts.contains(lid)) {
                    encDerivedInts(lid) = rootEnc
                    changed = true
                  }
                }
                encDerivedRootSets.get(cl).foreach { roots =>
                  val prev = encDerivedRootSets.getOrElse(lid, Set.empty)
                  if (!roots.subsetOf(prev)) {
                    encDerivedRootSets(lid) = prev ++ roots
                    changed = true
                  }
                }

              case nir.Op.Bin(nir.Bin.Iadd, dstTy, lhs, rhs) =>
                val lId = canonValId(lhs)
                val rId = canonValId(rhs)
                val encOpt =
                  if (lId.exists(id0 => heapDecBaseVals.contains(id0) || staticDecBaseVals.contains(id0)))
                    rId.flatMap(encDerivedInts.get)
                  else if (rId.exists(id0 => heapDecBaseVals.contains(id0) || staticDecBaseVals.contains(id0)))
                    lId.flatMap(encDerivedInts.get)
                  else
                    lId.flatMap(encDerivedInts.get).orElse(rId.flatMap(encDerivedInts.get)).filter { _ =>
                      def usesHeapDec(v: nir.Val): Boolean = canonValId(v).exists { x =>
                        heapDecBaseVals.contains(x) || (defOps.get(x) match {
                          case Some(nir.Op.Bin(nir.Bin.Xor, _, a, b)) =>
                            canonValId(a).exists(heapDecBaseVals.contains) ||
                              canonValId(b).exists(heapDecBaseVals.contains)
                          case _ => false
                        })
                      }
                      usesHeapDec(lhs) || usesHeapDec(rhs)
                    }
                encOpt.foreach { rootEnc =>
                  if (!encDerivedInts.contains(lid)) {
                    encDerivedInts(lid) = rootEnc
                    changed = true
                  }
                }
                val rootSetOpt =
                  if (lId.exists(id0 => heapDecBaseVals.contains(id0) || staticDecBaseVals.contains(id0)))
                    rId.flatMap(encDerivedRootSets.get)
                  else if (rId.exists(id0 => heapDecBaseVals.contains(id0) || staticDecBaseVals.contains(id0)))
                    lId.flatMap(encDerivedRootSets.get)
                  else
                    lId.flatMap(encDerivedRootSets.get).orElse(rId.flatMap(encDerivedRootSets.get)).filter { _ =>
                      def usesHeapDec(v: nir.Val): Boolean = canonValId(v).exists { x =>
                        heapDecBaseVals.contains(x) || (defOps.get(x) match {
                          case Some(nir.Op.Bin(nir.Bin.Xor, _, a, b)) =>
                            canonValId(a).exists(heapDecBaseVals.contains) ||
                              canonValId(b).exists(heapDecBaseVals.contains)
                          case _ => false
                        })
                      }
                      usesHeapDec(lhs) || usesHeapDec(rhs)
                    }
                rootSetOpt.foreach { roots =>
                  val prev = encDerivedRootSets.getOrElse(lid, Set.empty)
                  if (!roots.subsetOf(prev)) {
                    encDerivedRootSets(lid) = prev ++ roots
                    changed = true
                  }
                }
                val lTaint = lId.exists(ptrtointTainted.contains)
                val rTaint = rId.exists(ptrtointTainted.contains)
                if (isPointerSizedIntType(dstTy, is32Bit) && (lTaint != rTaint) &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Bin(nir.Bin.And, dstTy, lhs, rhs) =>
                val lId = canonValId(lhs)
                val rId = canonValId(rhs)
                lId.flatMap(encDerivedInts.get).orElse(rId.flatMap(encDerivedInts.get)).foreach { rootEnc =>
                  if (!encDerivedInts.contains(lid)) {
                    encDerivedInts(lid) = rootEnc
                    changed = true
                  }
                }
                val andRoots =
                  lId.flatMap(encDerivedRootSets.get).getOrElse(Set.empty) ++
                    rId.flatMap(encDerivedRootSets.get).getOrElse(Set.empty)
                if (andRoots.nonEmpty) {
                  val prev = encDerivedRootSets.getOrElse(lid, Set.empty)
                  if (!andRoots.subsetOf(prev)) {
                    encDerivedRootSets(lid) = prev ++ andRoots
                    changed = true
                  }
                }
                if (dstTy == nir.Type.Int) {
                  val lSrcs = lId.flatMap(encodedOrigSources.get)
                  val rSrcs = rId.flatMap(encodedOrigSources.get)
                  if (lSrcs.isDefined || rSrcs.isDefined) {
                    val prev = encodedOrigSources.getOrElse(lid, Set.empty)
                    val lMissing = lSrcs.exists(s => !s.subsetOf(prev))
                    val rMissing = rSrcs.exists(s => !s.subsetOf(prev))
                    if (lMissing || rMissing) {
                      encodedOrigSources(lid) = prev ++ lSrcs.getOrElse(Set.empty) ++ rSrcs.getOrElse(Set.empty)
                      changed = true
                    }
                  }
                }
                val lTaint = lId.exists(ptrtointTainted.contains) && !isSmallTagMask(rhs)
                val rTaint = rId.exists(ptrtointTainted.contains) && !isSmallTagMask(lhs)
                if (isPointerSizedIntType(dstTy, is32Bit) && (lTaint || rTaint) &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Bin(nir.Bin.Or | nir.Bin.Xor, dstTy, lhs, rhs) =>
                val lId = canonValId(lhs)
                val rId = canonValId(rhs)
                if (isPointerSizedIntType(dstTy, is32Bit)) {
                  lId.flatMap(encDerivedInts.get).orElse(rId.flatMap(encDerivedInts.get)).foreach { rootEnc =>
                    if (!encDerivedInts.contains(lid)) {
                      encDerivedInts(lid) = rootEnc
                      changed = true
                    }
                  }
                  val xorRoots =
                    lId.flatMap(encDerivedRootSets.get).getOrElse(Set.empty) ++
                      rId.flatMap(encDerivedRootSets.get).getOrElse(Set.empty)
                  if (xorRoots.nonEmpty) {
                    val prev = encDerivedRootSets.getOrElse(lid, Set.empty)
                    if (!xorRoots.subsetOf(prev)) {
                      encDerivedRootSets(lid) = prev ++ xorRoots
                      changed = true
                    }
                  }
                }
                val lTaint = lId.exists(ptrtointTainted.contains)
                val rTaint = rId.exists(ptrtointTainted.contains)
                if (isPointerSizedIntType(dstTy, is32Bit) && (lTaint != rTaint) &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Bin(nir.Bin.Isub, dstTy, lhs, rhs) =>
                val lId = canonValId(lhs)
                val rId = canonValId(rhs)
                // PITFALL: Compact class-reference header initialization computes
                // `trunc(ptrtoint(@cls.type) - ptrtoint(@__scalanative_class_base))`
                // (see Lower.genStoreHeader). That 32-bit RTTI offset is an object
                // header classRef, NOT a compressed managed reference field store.
                val isClassBaseSub = rId.exists(id0 => encodeAddrSource.get(id0).contains(ClassReference.Base))
                if (!isClassBaseSub) {
                  lId.flatMap(encodeAddrSource.get).foreach { origSrc =>
                    if (!encodeAddrSource.contains(lid)) {
                      encodeAddrSource(lid) = origSrc
                      changed = true
                    }
                  }
                }
                val lTaint = lId.exists(ptrtointTainted.contains)
                val rTaint = rId.exists(ptrtointTainted.contains)
                if (isPointerSizedIntType(dstTy, is32Bit) && lTaint && !rTaint &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Bin(nir.Bin.Lshr, _, nir.Val.Local(l, _), _) =>
                encodeAddrSource.get(canonId(l.id)).foreach { origSrc =>
                  if (!encodeAddrSource.contains(lid)) {
                    encodeAddrSource(lid) = origSrc
                    changed = true
                  }
                }

              case nir.Op.Conv(nir.Conv.Inttoptr, dstTy, src) if dstTy != nir.Type.Ptr || !programIntToRawPtrCasts.contains(lid) =>
                val srcRoots =
                  canonValId(src).flatMap(encDerivedRootSets.get).getOrElse(Set.empty)
                val isDirectNullCheckZext = canonValId(src).exists { sid =>
                  defOps.get(sid).exists {
                    case nir.Op.Conv(nir.Conv.Zext, _, nir.Val.Local(e, _)) =>
                      val ce = canonId(e.id)
                      encDerivedInts.get(sid).contains(ce) ||
                        (srcRoots.nonEmpty && encDerivedRootSets.get(ce).exists(_.nonEmpty))
                    case _ => false
                  }
                }
                if (isDirectNullCheckZext) {
                  directNullCheckZextInttoptrs += lid
                } else {
                  if (srcRoots.nonEmpty) {
                    val prev = directDecodedRootEncSets.getOrElse(lid, Set.empty)
                    if (!srcRoots.subsetOf(prev)) {
                      directDecodedRootEncSets(lid) = prev ++ srcRoots
                      changed = true
                    }
                    if (isHelixReferenceType(dstTy)) {
                      srcRoots.foreach { r =>
                        if (!decodedTargetTypes.contains(r)) {
                          decodedTargetTypes(r) = dstTy
                          changed = true
                        }
                      }
                    }
                  }
                  canonValId(src).flatMap(encDerivedInts.get).foreach { rootEnc =>
                    if (!decodedFromEnc.contains(lid)) {
                      directDecodedFromEnc(lid) = rootEnc
                      decodedFromEnc(lid) = rootEnc
                      if (isHelixReferenceType(dstTy) && !decodedTargetTypes.contains(rootEnc)) {
                        decodedTargetTypes(rootEnc) = dstTy
                      }
                      changed = true
                    }
                  }
                }

              case nir.Op.Conv(nir.Conv.Bitcast, dstTy, src) =>
                val srcEncOpt = src match {
                  case nir.Val.Local(sid, _) =>
                    decodedFromEnc.get(sid.id).orElse(decodedFromEnc.get(canonId(sid.id)))
                  case _ => None
                }
                srcEncOpt.foreach { rootEnc =>
                  val cLid = canonId(lid)
                  if (!decodedFromEnc.contains(lid)) {
                    decodedFromEnc(lid) = rootEnc
                    changed = true
                  }
                  if (!decodedFromEnc.contains(cLid)) {
                    decodedFromEnc(cLid) = rootEnc
                    changed = true
                  }
                  if ((isHelixReferenceType(dstTy) || dstTy == nir.Type.Unit) &&
                      (!decodedTargetTypes.contains(rootEnc) ||
                      (!progAnalysis.isImmortalOrOffHeapType(decodedTargetTypes(rootEnc)) &&
                      progAnalysis.isImmortalOrOffHeapType(dstTy)))) {
                    decodedTargetTypes(rootEnc) = dstTy
                    changed = true
                  }
                }

              case nir.Op.Conv(nir.Conv.Ptrtoint, dstTy, src) =>
                val origSrc = unwrapEncodeSource(src)
                if (!encodeAddrSource.contains(lid) && !programRawPtrToIntCasts.contains(lid)) {
                  encodeAddrSource(lid) = origSrc
                  changed = true
                }
                val srcIsManagedRef =
                  isHelixReferenceType(origSrc.ty) &&
                    !isBoxedPtrType(origSrc.ty) &&
                    !isHelixConstantNonHeap(origSrc) &&
                    !progAnalysis.isImmortalOrOffHeapType(origSrc.ty)
                if (isPointerSizedIntType(dstTy, is32Bit) && srcIsManagedRef &&
                    ptrtointTainted.add(lid)) {
                  changed = true
                }

              case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                externName(callee) match {
                  case Some(ext) if DecodeExterns.contains(ext) && args.nonEmpty =>
                    canonValId(args.head).foreach { encId =>
                      val roots = encDerivedRootSets.getOrElse(encId, Set(encId))
                      val prev = directDecodedRootEncSets.getOrElse(lid, Set.empty)
                      if (!roots.subsetOf(prev)) {
                        directDecodedRootEncSets(lid) = prev ++ roots
                        changed = true
                      }
                      if (!decodedFromEnc.contains(lid)) {
                        directDecodedFromEnc(lid) = encId
                        decodedFromEnc(lid) = encId
                        changed = true
                      }
                    }
                  case Some(ext) if EncodeExterns.contains(ext) && args.nonEmpty =>
                    val origSrc =
                      if (LateEncodeExterns.contains(ext)) unwrapLateEncodeSource(args.head)
                      else
                        encodeAddrSource
                          .get(canonValId(args.head).getOrElse(-1L))
                          .getOrElse(unwrapEncodeSource(args.head))
                    val prev = encodedOrigSources.getOrElse(lid, Set.empty)
                    if (!prev.contains(origSrc)) {
                      encodedOrigSources(lid) = prev + origSrc
                      changed = true
                    }
                  case _ => ()
                }

              case _ => ()
            }
          case _ => ()
        }
      }
    }

    // Mark any compressed-ref value that can carry untracked/modified bits:
    //  - an Int phi parameter with a non-zero edge lacking tracked provenance,
    //  - a `Bin.And` on a tracked compressed ref with anything other than a
    //    value-preserving `0 / -1` null-mask (`Val.Int(0 | -1)` or `Sext[Int](Bool)`),
    //  - or any Conv / compress_offheap consuming an already-tainted value.
    // Ensures card-mark elision never trusts a partially-tracked or bit-masked value.
    def isNullMaskInt(v: nir.Val): Boolean = v match {
      case nir.Val.Int(0) | nir.Val.Zero(_) | nir.Val.Int(-1) => true
      case _                                                  =>
        canonValId(v).flatMap(defOps.get).exists {
          case nir.Op.Conv(nir.Conv.Sext, nir.Type.Int, cond) =>
            cond.ty == nir.Type.Bool
          case _ => false
        }
    }

    val encodedHasUnknownNonZeroSource = mutable.Set.empty[Long]
    var encUnknownChanged = true
    while (encUnknownChanged) {
      encUnknownChanged = false
      reachableBlocks.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val pid = blk.params(pIdx).id.id
            if (encodedOrigSources.contains(pid) && !encodedHasUnknownNonZeroSource.contains(pid)) {
              val hasUnknown = blk.inEdges.exists { e =>
                e.next match {
                  case nir.Next.Label(_, args) if pIdx < args.size =>
                    args(pIdx) match {
                      case nir.Val.Int(0) | nir.Val.Zero(_) => false
                      case nir.Val.Local(aid, _)            =>
                        val caid = canonId(aid.id)
                        !encodedOrigSources.contains(caid) || encodedHasUnknownNonZeroSource.contains(caid)
                      case _ => true
                    }
                  case _ => true
                }
              }
              if (hasUnknown && encodedHasUnknownNonZeroSource.add(pid)) {
                encUnknownChanged = true
              }
            }
            pIdx += 1
          }
        }
        blk.insts.foreach {
          case nir.Inst.Let(id, nir.Op.Bin(nir.Bin.And, nir.Type.Int, lhs, rhs), _) =>
            val lid = id.id
            if (encodedOrigSources.contains(lid) && !encodedHasUnknownNonZeroSource.contains(lid)) {
              val lHasEnc = canonValId(lhs).exists(encodedOrigSources.contains)
              val rHasEnc = canonValId(rhs).exists(encodedOrigSources.contains)
              val lUnknown = canonValId(lhs).exists(encodedHasUnknownNonZeroSource.contains)
              val rUnknown = canonValId(rhs).exists(encodedHasUnknownNonZeroSource.contains)
              val isCleanNullMask =
                (lHasEnc && !rHasEnc && !lUnknown && isNullMaskInt(rhs)) ||
                  (rHasEnc && !lHasEnc && !rUnknown && isNullMaskInt(lhs))
              if (!isCleanNullMask && encodedHasUnknownNonZeroSource.add(lid)) {
                encUnknownChanged = true
              }
            }
          case nir.Inst.Let(
                id,
                nir.Op.Conv(
                  nir.Conv.Sext | nir.Conv.Trunc | nir.Conv.ZSizeCast | nir.Conv.SSizeCast,
                  nir.Type.Int,
                  nir.Val.Local(s, _)
                ),
                _
              ) =>
            val lid = id.id
            if (encodedOrigSources.contains(lid) && !encodedHasUnknownNonZeroSource.contains(lid) &&
                encodedHasUnknownNonZeroSource.contains(canonId(s.id))) {
              if (encodedHasUnknownNonZeroSource.add(lid)) {
                encUnknownChanged = true
              }
            }
          case nir.Inst.Let(id, nir.Op.Call(_, nir.Val.Global(callee, _), args), _)
              if externName(callee).exists(EncodeExterns.contains) && args.nonEmpty =>
            val lid = id.id
            if (encodedOrigSources.contains(lid) && !encodedHasUnknownNonZeroSource.contains(lid) &&
                canonValId(args.head).exists(encodedHasUnknownNonZeroSource.contains)) {
              if (encodedHasUnknownNonZeroSource.add(lid)) {
                encUnknownChanged = true
              }
            }
          case _ => ()
        }
      }
    }

    // -------------------------------------------------------------------------
    // Edge Certificates for Card Bounds, CSet Pre-Filters, & BoxedPtr Guards
    // -------------------------------------------------------------------------
    val outOfHeapCardFalseEdgeDischarges =
      mutable.Map.empty[(Block, Block), Set[(Long, Seq[Long])]]
    val edgeOutOfHeapPtrCanonIds =
      mutable.Map.empty[(Block, Block), Set[Long]]
    val edgeNotInCsetPtrCanonIds =
      mutable.Map.empty[(Block, Block), Set[Long]]
    val edgeBoxedPtrNullOrOutHeapGrants =
      mutable.Map.empty[(Block, Block), Set[Long]]
    // Track `Ptrtoint` IDs used strictly as `Isub(ptrInt, heapBase)` for `inHeap` / `inCset`
    val inHeapFilterOnlyPtrtointIds = mutable.Set.empty[Long]

    def extractPtrArgFromPtrtoint(v: nir.Val): Option[(Long, nir.Val)] =
      canonValId(v).flatMap { pid =>
        defOps.get(pid) match {
          case Some(nir.Op.Conv(nir.Conv.Ptrtoint, _, ptrArg)) =>
            Some((pid, ptrArg))
          case _ => None
        }
      }

    def extractHeapOffsetTarget(offVal: nir.Val): Option[(Long, nir.Val)] =
      canonValId(offVal).flatMap(defOps.get) match {
        case Some(nir.Op.Bin(nir.Bin.Isub, _, pInt, hbVal)) if canonValId(hbVal).exists(heapBaseValIds.contains) =>
          extractPtrArgFromPtrtoint(pInt)
        case _ => None
      }

    reachableBlocks.foreach { blk =>
      blk.insts.lastOption.foreach {
        case nir.Inst.If(nir.Val.Local(cond, _), thenNext, elseNext) if thenNext.id != elseNext.id =>
          val cCond = canonId(cond.id)
          val thenBlkOpt = loweredCfg.blockOption(thenNext.id)
          val elseBlkOpt = loweredCfg.blockOption(elseNext.id)
          defOps.get(cCond) match {
            // 1. Null-comparison guard (`box == null` or `box != null`)
            case Some(nir.Op.Comp(comp @ (nir.Comp.Ieq | nir.Comp.Ine), _, lhs, rhs)) if lhs == nir.Val.Null || rhs == nir.Val.Null =>
              val checkedVal = if (lhs == nir.Val.Null) rhs else lhs
              canonValId(checkedVal).foreach { cid =>
                val nullEdgeBlkOpt =
                  if (comp == nir.Comp.Ieq) thenBlkOpt else elseBlkOpt
                nullEdgeBlkOpt.foreach { nb =>
                  val prev = edgeBoxedPtrNullOrOutHeapGrants.getOrElse((blk, nb), Set.empty)
                  edgeBoxedPtrNullOrOutHeapGrants((blk, nb)) = prev + cid
                }
              }

            // 2. `inHeap = Ult(Isub(Ptrtoint(x), heapBase), heapSize)`
            case Some(nir.Op.Comp(nir.Comp.Ult, _, offVal, szVal)) if canonValId(szVal).exists(heapSizeValIds.contains) =>
              extractHeapOffsetTarget(offVal).foreach {
                case (pIntId, ptrArg) =>
                  inHeapFilterOnlyPtrtointIds += pIntId
                  elseBlkOpt.foreach { falseBlk =>
                    val sKey = slotIdentityKey(ptrArg)
                    val prevCard = outOfHeapCardFalseEdgeDischarges.getOrElse((blk, falseBlk), Set.empty)
                    outOfHeapCardFalseEdgeDischarges((blk, falseBlk)) = prevCard + sKey

                    canonValId(ptrArg).foreach { ptrCid =>
                      val prevPtr = edgeOutOfHeapPtrCanonIds.getOrElse((blk, falseBlk), Set.empty)
                      edgeOutOfHeapPtrCanonIds((blk, falseBlk)) = prevPtr + ptrCid

                      // If `ptrArg` was loaded from `Elem(_, boxObj, ...)` (`boxObj.rawptr`),
                      // false-edge proves `boxObj`'s raw target lies outside the GC heap.
                      defOps.get(ptrCid) match {
                        case Some(nir.Op.Load(nir.Type.Ptr, fieldPtr, _, _, _)) =>
                          canonValId(fieldPtr).flatMap(defOps.get) match {
                            case Some(nir.Op.Elem(_, boxPtr, _)) =>
                              canonValId(boxPtr).foreach { boxCid =>
                                val prevBox = edgeBoxedPtrNullOrOutHeapGrants.getOrElse((blk, falseBlk), Set.empty)
                                edgeBoxedPtrNullOrOutHeapGrants((blk, falseBlk)) = prevBox + boxCid
                              }
                            case _ => ()
                          }
                        case _ => ()
                      }
                    }
                  }
              }

            // 3. `inCset = Comp(Ine | Ieq, Byte, Load(Byte, Elem(Byte, csetTable, Seq(Lshr(Isub(Ptrtoint(x), heapBase), shift)))), Byte(0))`
            case Some(nir.Op.Comp(comp @ (nir.Comp.Ine | nir.Comp.Ieq), nir.Type.Byte, lhs, rhs)) if lhs == nir.Val.Byte(0) || rhs == nir.Val.Byte(0) =>
              val byteVal = if (lhs == nir.Val.Byte(0)) rhs else lhs
              canonValId(byteVal).flatMap(defOps.get) match {
                case Some(nir.Op.Load(nir.Type.Byte, slotVal, _, _, _)) =>
                  canonValId(slotVal).flatMap(defOps.get) match {
                    case Some(nir.Op.Elem(nir.Type.Byte, tblVal, Seq(rIdxVal))) if canonValId(tblVal).exists(csetTablePtrIds.contains) =>
                      canonValId(rIdxVal).flatMap(defOps.get) match {
                        case Some(nir.Op.Bin(nir.Bin.Lshr, _, offVal, shVal)) if canonValId(shVal).exists(regionShiftValIds.contains) =>
                          extractHeapOffsetTarget(offVal).foreach {
                            case (pIntId, ptrArg) =>
                              inHeapFilterOnlyPtrtointIds += pIntId
                              val notCsetBlkOpt =
                                if (comp == nir.Comp.Ine) elseBlkOpt else thenBlkOpt
                              notCsetBlkOpt.foreach { ncBlk =>
                                canonValId(ptrArg).foreach { ptrCid =>
                                  val prev = edgeNotInCsetPtrCanonIds.getOrElse((blk, ncBlk), Set.empty)
                                  edgeNotInCsetPtrCanonIds((blk, ncBlk)) = prev + ptrCid
                                }
                              }
                          }
                        case _ => ()
                      }
                    case _ => ()
                  }
                case _ => ()
              }

            // 4. `ok = Extract(CmpXchg(_, slotPtr, ...), Seq(1))` — on the
            // false edge, CAS did not write `*slotPtr`, so discharge the
            // pending card mark for `slotPtr` while keeping it mandatory on
            // the true edge!
            case Some(nir.Op.Extract(casVal, Seq(1))) =>
              canonValId(casVal).flatMap(defOps.get) match {
                case Some(nir.Op.CmpXchg(_, slotPtr, _, _, _, _, _)) =>
                  elseBlkOpt.foreach { falseBlk =>
                    val sKey = slotIdentityKey(slotPtr)
                    val prevCard = outOfHeapCardFalseEdgeDischarges.getOrElse((blk, falseBlk), Set.empty)
                    outOfHeapCardFalseEdgeDischarges((blk, falseBlk)) = prevCard + sKey
                  }
                case _ => ()
              }

            case _ => ()
          }
        case _ => ()
      }
    }

    // Disqualify any `inHeapFilterOnlyPtrtointIds` member if it is used in ANY
    // instruction other than `Bin.Isub(..., heapBase)`!
    val ptrtointOtherUses = mutable.Set.empty[Long]
    if (inHeapFilterOnlyPtrtointIds.nonEmpty) reachableBlocks.foreach { blk =>
      blk.insts.foreach {
        case nir.Inst.Let(_, nir.Op.Bin(nir.Bin.Isub, _, lhs, hb), nir.Next.None)
            if canonValId(hb).exists(heapBaseValIds.contains) &&
              canonValId(lhs).exists(inHeapFilterOnlyPtrtointIds.contains) =>
          ()
        case inst =>
          val sc = new nir.Traverse {
            override def onVal(v: nir.Val): Unit = v match {
              case nir.Val.Local(id, _) =>
                val cid = canonId(id.id)
                if (inHeapFilterOnlyPtrtointIds.contains(cid)) {
                  ptrtointOtherUses += cid
                }
              case _ => super.onVal(v)
            }
            override def onInst(i: nir.Inst): Unit = i match {
              case _: nir.Inst.Label           => ()
              case nir.Inst.Let(_, op, unwind) => onOp(op); onNext(unwind)
              case other                       => super.onInst(other)
            }
          }
          sc.onInst(inst)
      }
    }
    inHeapFilterOnlyPtrtointIds --= ptrtointOtherUses

    // -------------------------------------------------------------------------
    // Monotone Worklist Fixed-Point CFG Dataflow (V2 / V3 / V4 / V5 / V6)
    // -------------------------------------------------------------------------
    def isLoweredCallSafepointFree(callee: nir.Global): Boolean =
      HelixLoweringAnalysis.isSafepointFreeIntrinsic(callee) ||
        progAnalysis.safepointFreeMethods.contains(callee) ||
        externName(callee).exists(SafepointFreeHelixExterns.contains)

    def isZeroInitDirectAlloc(callee: nir.Global): Boolean = {
      val extZeroInit = externName(callee).exists { nm =>
        nm == "scalanative_GC_alloc_small" ||
        nm == "scalanative_GC_alloc" ||
        nm == "scalanative_GC_alloc_array" ||
        nm == "scalanative_GC_alloc_large" ||
        nm == "scalanative_GC_helix_alloc_raw_ptr_box" ||
        nm == "scalanative_GC_helix_alloc_immortal" ||
        nm == "scalanative_GC_helix_alloc_pinned" ||
        HelixBarriers.isHelixSizeSpecializedSmallAlloc(nm) ||
        HelixBarriers.isHelixSmallArrayAlloc(nm) ||
        HelixBarriers.isHelixStrideSpecializedArrayAlloc(nm)
      }
      extZeroInit || HeapArrayAllocMethods.contains(callee)
    }

    def isAllConstElemPath(slotPtr: nir.Val): Boolean = {
      var cur: nir.Val = slotPtr
      var sawElem = false
      var steps = 0
      var ok = true
      while (ok && steps < 16) {
        steps += 1
        cur match {
          case nir.Val.Local(id, _) =>
            defOps.get(id.id) match {
              case Some(nir.Op.Elem(_, ptr, indexes)) =>
                if (indexes.isEmpty || !indexes.forall {
                      case _: nir.Val.Int | _: nir.Val.Long | _: nir.Val.Size => true
                      case _                                                  => false
                    }) {
                  ok = false
                } else {
                  sawElem = true
                  cur = ptr
                }
              case Some(nir.Op.Copy(v))                                                                                    => cur = v
              case Some(nir.Op.Conv(nir.Conv.Bitcast, _, v))                                                               => cur = v
              case Some(nir.Op.Call(_, nir.Val.Global(c, _), Seq(arg))) if externName(c).exists(PinRefRegExterns.contains) =>
                cur = arg
              case _ =>
                steps = 16
            }
          case _ =>
            steps = 16
        }
      }
      ok && sawElem
    }

    // Precompute `Ptrtoint` instructions used strictly for inline card-table
    // indexing / heap-bounds checks or straight-line compressed-ref store
    // encoding (never stored as raw ints, passed to calls, or returned; encoded
    // `Int`s feed only `Store`/`AtomicStore`/`AtomicUpdate`/`CmpXchg` `storeVal`
    // where `killUnescapedVal` kills their `encodedOrigSources` after the write).
    // A late encode call is one more way to write that encoding.
    val nonEscapingBarrierAddrIds: Set[Long] = {
      val useOps = mutable.LongMap.empty[mutable.ArrayBuffer[(Long, nir.Op)]]
      val usedInTerm = mutable.Set.empty[Long]
      def recUseVal(v: nir.Val, uid: Long, uop: nir.Op): Unit = v match {
        case nir.Val.Local(id, _) =>
          val c = canonId(id.id)
          val buf = useOps.getOrElseUpdate(c, mutable.ArrayBuffer.empty)
          buf += ((uid, uop))
        case _ => ()
      }
      def recTermVal(v: nir.Val): Unit = v match {
        case nir.Val.Local(id, _) => usedInTerm += canonId(id.id)
        case _                    => ()
      }
      def recNext(n: nir.Next): Unit = n match {
        case nir.Next.Label(_, args) => args.foreach(recTermVal)
        case nir.Next.Case(v, inner) => recTermVal(v); recNext(inner)
        case nir.Next.Unwind(e, in)  => recTermVal(e); recNext(in)
        case nir.Next.None           => ()
      }
      reachableBlocks.foreach { blk =>
        blk.insts.foreach {
          case nir.Inst.Let(id, op, unwind) =>
            recNext(unwind)
            val lid = id.id
            op match {
              case nir.Op.Call(_, ptr, args) =>
                recUseVal(ptr, lid, op)
                args.foreach(recUseVal(_, lid, op))
              case nir.Op.Load(_, ptr, _, _, _) =>
                recUseVal(ptr, lid, op)
              case nir.Op.Store(_, ptr, v, _, _, _) =>
                recUseVal(ptr, lid, op)
                recUseVal(v, lid, op)
              case nir.Op.Elem(_, ptr, idxs) =>
                recUseVal(ptr, lid, op)
                idxs.foreach(recUseVal(_, lid, op))
              case nir.Op.Bin(_, _, l, r) =>
                recUseVal(l, lid, op)
                recUseVal(r, lid, op)
              case nir.Op.Comp(_, _, l, r) =>
                recUseVal(l, lid, op)
                recUseVal(r, lid, op)
              case nir.Op.Conv(_, _, v) =>
                recUseVal(v, lid, op)
              case nir.Op.Copy(v) =>
                recUseVal(v, lid, op)
              case nir.Op.Insert(aggr, v, _) =>
                recUseVal(aggr, lid, op)
                recUseVal(v, lid, op)
              case nir.Op.Extract(aggr, _) =>
                recUseVal(aggr, lid, op)
              case nir.Op.AtomicLoad(_, ptr, _) =>
                recUseVal(ptr, lid, op)
              case nir.Op.AtomicStore(_, ptr, v, _) =>
                recUseVal(ptr, lid, op)
                recUseVal(v, lid, op)
              case nir.Op.AtomicUpdate(_, _, ptr, v, _) =>
                recUseVal(ptr, lid, op)
                recUseVal(v, lid, op)
              case nir.Op.CmpXchg(_, ptr, exp, des, _, _, _) =>
                recUseVal(ptr, lid, op)
                recUseVal(exp, lid, op)
                recUseVal(des, lid, op)
              case _ => ()
            }
          case nir.Inst.Jump(next)     => recNext(next)
          case nir.Inst.If(cond, t, e) =>
            recTermVal(cond); recNext(t); recNext(e)
          case nir.Inst.Switch(v, d, cs) =>
            recTermVal(v); recNext(d); cs.foreach(recNext)
          case nir.Inst.Ret(v)           => recTermVal(v)
          case nir.Inst.Throw(v, unwind) =>
            recTermVal(v); recNext(unwind)
          case _ => ()
        }
      }
      def isShiftFeedingCardElem(uid: Long): Boolean = {
        val c = canonId(uid)
        !usedInTerm.contains(c) && {
          val uses = useOps.getOrElse(c, mutable.ArrayBuffer.empty)
          uses.nonEmpty && uses.forall {
            case (_, nir.Op.Elem(nir.Type.Byte, basePtr, _)) =>
              canonValId(basePtr).exists(cardTablePtrIds.contains)
            case _ => false
          }
        }
      }
      def isCardRangeSub(uid: Long): Boolean = {
        val c = canonId(uid)
        !usedInTerm.contains(c) && {
          val uses = useOps.getOrElse(c, mutable.ArrayBuffer.empty)
          uses.nonEmpty && uses.forall {
            case (u2, nir.Op.Bin(nir.Bin.Lshr, _, _, nir.Val.Size(9) | nir.Val.Long(9) | nir.Val.Int(9))) =>
              isShiftFeedingCardElem(u2)
            case (_, nir.Op.Comp(nir.Comp.Ult, _, _, _)) => true
            case _                                       => false
          }
        }
      }
      def isCompressedEncodeValFeedingStore(uid: Long, depth: Int): Boolean = {
        val c = canonId(uid)
        !usedInTerm.contains(c) && encodedOrigSources.contains(c) && {
          val uses = useOps.getOrElse(c, mutable.ArrayBuffer.empty)
          uses.nonEmpty && uses.forall {
            case (_, nir.Op.Store(nir.Type.Int, _, storeVal, _, _, _)) =>
              canonValId(storeVal).contains(c)
            case (_, nir.Op.AtomicStore(nir.Type.Int, _, storeVal, _)) =>
              canonValId(storeVal).contains(c)
            case (_, nir.Op.AtomicUpdate(_, nir.Type.Int, _, storeVal, _)) =>
              canonValId(storeVal).contains(c)
            case (_, nir.Op.CmpXchg(nir.Type.Int, _, _, des, _, _, _)) =>
              canonValId(des).contains(c)
            case (u2, nir.Op.Bin(nir.Bin.And, nir.Type.Int, _, _)) if depth < 2 =>
              isCompressedEncodeValFeedingStore(u2, depth + 1)
            case _ => false
          }
        }
      }
      def isCompressedEncodeShift(uid: Long): Boolean = {
        val c = canonId(uid)
        !usedInTerm.contains(c) && {
          val uses = useOps.getOrElse(c, mutable.ArrayBuffer.empty)
          uses.nonEmpty && uses.forall {
            case (u2, nir.Op.Conv(nir.Conv.Trunc, nir.Type.Int, _)) =>
              isCompressedEncodeValFeedingStore(u2, 0)
            case _ => false
          }
        }
      }
      def isCompressedEncodeSub(uid: Long): Boolean = {
        val c = canonId(uid)
        !usedInTerm.contains(c) && {
          val uses = useOps.getOrElse(c, mutable.ArrayBuffer.empty)
          uses.nonEmpty && uses.forall {
            case (u2, nir.Op.Bin(nir.Bin.Lshr, _, _, nir.Val.Size(s))) if s.toInt == meta.compressedRefShift =>
              isCompressedEncodeShift(u2)
            case (u2, nir.Op.Bin(nir.Bin.Lshr, _, _, nir.Val.Long(s))) if s.toInt == meta.compressedRefShift =>
              isCompressedEncodeShift(u2)
            case (u2, nir.Op.Bin(nir.Bin.Lshr, _, _, nir.Val.Int(s))) if s == meta.compressedRefShift =>
              isCompressedEncodeShift(u2)
            case (_, nir.Op.Comp(nir.Comp.Uge | nir.Comp.Ult, _, _, _)) => true
            case _                                                      => false
          }
        }
      }
      val res = mutable.Set.empty[Long]
      defOps.foreach {
        case (lid, nir.Op.Conv(nir.Conv.Ptrtoint, _, _)) =>
          val c = canonId(lid)
          if (!usedInTerm.contains(c)) {
            val uses = useOps.getOrElse(c, mutable.ArrayBuffer.empty)
            if (uses.nonEmpty && uses.forall {
                  case (uid, nir.Op.Bin(nir.Bin.Lshr, _, _, nir.Val.Size(9) | nir.Val.Long(9) | nir.Val.Int(9))) =>
                    isShiftFeedingCardElem(uid)
                  case (uid, nir.Op.Bin(nir.Bin.Isub, _, _, _)) =>
                    isCardRangeSub(uid) || (meta.usesCompressedRefs && isCompressedEncodeSub(uid))
                  case _ => false
                }) {
              res += lid
            }
          }
        case (lid, nir.Op.Call(_, nir.Val.Global(callee, _), _)) if externName(callee).exists(EncodeExterns.contains) =>
          if (isCompressedEncodeValFeedingStore(lid, 0)) res += lid
        case _ => ()
      }
      res.toSet
    }

    def killUnescapedVal(
        cur: mutable.Map[Long, Set[Seq[Long]]],
        v: nir.Val
    ): Unit = {
      if (cur.nonEmpty) {
        canonValId(v).foreach { cid =>
          cur.remove(cid)
          encodedOrigSources.get(cid).foreach { srcs =>
            srcs.foreach(s => canonValId(s).foreach(cur.remove))
          }
        }
        baseObjIdOfSlot(v).foreach(cur.remove)
      }
    }

    def loweredAllocFreshness(
        callee: nir.Global,
        args: Seq[nir.Val]
    ): (Boolean, Boolean) = {
      val (allocSatb, allocYoung) = HelixLoweringAnalysis.allocCallFreshness(callee, args)
      if (allocSatb) (true, allocYoung)
      else if (externName(callee).exists(nm =>
            nm == "scalanative_GC_helix_alloc_immortal" ||
              nm == "scalanative_GC_helix_alloc_pinned" ||
              nm == "scalanative_GC_helix_alloc_blob_array"
          )) (true, false)
      else if (HeapArrayAllocMethods.contains(callee)) (true, true)
      else if (progAnalysis.freshSatbFreeReturnMethods.contains(callee))
        (true, progAnalysis.freshYoungReturnMethods.contains(callee))
      else (false, false)
    }

    def isCardTableByteStore(
        storeTy: nir.Type,
        cardPtr: nir.Val,
        storeVal: nir.Val,
        memOrder: Option[nir.MemoryOrder]
    ): Option[(Long, (Long, Seq[Long]))] = {
      if (storeTy != nir.Type.Byte || storeVal != nir.Val.Byte(1) || memOrder.isEmpty) {
        return None
      }
      canonValId(cardPtr).flatMap(defOps.get) match {
        case Some(nir.Op.Elem(nir.Type.Byte, basePtr, Seq(idxVal))) if canonValId(basePtr).exists(cardTablePtrIds.contains) =>
          val cardBaseCid = canonValId(basePtr).get
          canonValId(idxVal).flatMap(defOps.get) match {
            case Some(nir.Op.Bin(nir.Bin.Lshr, _, shiftedSrc, nir.Val.Size(9) | nir.Val.Long(9) | nir.Val.Int(9))) =>
              val slotOpt =
                extractPtrArgFromPtrtoint(shiftedSrc).map(p => slotIdentityKey(p._2)).orElse {
                  canonValId(shiftedSrc).flatMap(defOps.get) match {
                    case Some(nir.Op.Bin(nir.Bin.Isub, _, pInt, _)) =>
                      extractPtrArgFromPtrtoint(pInt).map(p => slotIdentityKey(p._2))
                    case _ => None
                  }
                }
              slotOpt.map(sk => (cardBaseCid, sk))
            case _ => None
          }
        case _ => None
      }
    }

    def isTrackedNonImmortalCompressedEncLoad(lid: Long, ptr: nir.Val): Boolean = {
      val targetTyOpt = decodedTargetTypes.get(lid)
      val slotInfoOpt = canonValId(ptr).flatMap(elemBaseAndField.get)
      val slotFieldTyOpt = slotInfoOpt.flatMap(_._2).map(_.ty)
      val slotArrayElemTyOpt = slotInfoOpt.map(_._1.ty).collect {
        case nir.Type.Array(et, _) => et
      }
      val slotIsTrackedRef =
        slotFieldTyOpt.exists(t => isHelixReferenceType(t) && !progAnalysis.isImmortalOrOffHeapType(t)) ||
          slotInfoOpt.exists(_._3)
      val isImmortalTarget =
        targetTyOpt.exists(progAnalysis.isImmortalOrOffHeapType) ||
          slotFieldTyOpt.exists(progAnalysis.isImmortalOrOffHeapType) ||
          slotArrayElemTyOpt.exists(progAnalysis.isImmortalOrOffHeapType)
      !isImmortalTarget && (slotIsTrackedRef || directDecodedFromEnc.valuesIterator.contains(lid) || directDecodedRootEncSets.valuesIterator.exists(
        _.contains(lid)
      ))
    }

    def baseObjIdOfSlot(slotPtr: nir.Val): Option[Long] = slotPtr match {
      case nir.Val.Local(id, _) =>
        val cid = canonId(id.id)
        elemBaseAndField.get(cid) match {
          case Some((baseVal, _, _)) => canonValId(baseVal)
          case None                  => Some(cid)
        }
      case _ => None
    }

    def isNonHeapOrImmortalStoredVal(
        storeTy: nir.Type,
        storeVal: nir.Val,
        isPtrtointStore: Boolean
    ): Boolean = {
      if (isPtrtointStore) return false
      def isImmortalValChain(v0: nir.Val): Boolean = {
        var cur = v0
        val maxSteps = defOps.size
        var steps = 0
        var done = false
        while (!done && steps <= maxSteps) {
          if (isHelixConstantNonHeap(cur) ||
              progAnalysis.isImmortalOrOffHeapType(cur.ty)) {
            return true
          }
          cur match {
            case nir.Val.Local(id, _) =>
              defOps.get(id.id) match {
                case Some(nir.Op.Copy(inner)) =>
                  cur = inner
                  steps += 1
                case Some(nir.Op.Conv(nir.Conv.Bitcast, dstTy, inner)) =>
                  if (progAnalysis.isImmortalOrOffHeapType(dstTy)) return true
                  cur = inner
                  steps += 1
                case Some(
                      nir.Op.Call(
                        _,
                        nir.Val.Global(nir.Global.Member(owner, sig), _),
                        _
                      )
                    )
                    if sig.unmangled == nir.Sig.Generated("load") &&
                      meta.analysis.infos.get(owner).exists {
                        case c: Class => c.isModule
                        case _        => false
                      } =>
                  return true
                case Some(nir.Op.Call(_, nir.Val.Global(callee, _), Seq(inner))) if externName(callee).exists(PinRefRegExterns.contains) =>
                  cur = inner
                  steps += 1
                case _ =>
                  done = true
              }
            case _ =>
              done = true
          }
        }
        false
      }
      if (meta.usesCompressedRefs && storeTy == nir.Type.Int) {
        storeVal match {
          case nir.Val.Int(0) | nir.Val.Zero(_) => true
          case nir.Val.Local(id, _)             =>
            val cid = canonId(id.id)
            !encodedHasUnknownNonZeroSource.contains(cid) &&
              encodedOrigSources.get(cid).exists(srcs => srcs.nonEmpty && srcs.forall(isImmortalValChain))
          case _ => false
        }
      } else {
        isImmortalValChain(storeVal)
      }
    }

    def isGcTrackedHeapRefStore(
        storeTy: nir.Type,
        slotPtr: nir.Val,
        storeVal: nir.Val,
        access: nir.MemoryAccess
    ): (Boolean, Boolean) = {
      val slotInfoOpt = canonValId(slotPtr).flatMap(elemBaseAndField.get)
      slotInfoOpt.flatMap(_._2) match {
        case Some(fld) =>
          val tracked =
            (isHelixReferenceType(fld.ty) && !progAnalysis.isOffHeapOnlyType(fld.ty)) ||
              fld.ty == nir.Type.Ptr
          return (tracked, false)
        case None => ()
      }
      if (access == nir.MemoryAccess.ArrayElement) {
        val isRefArr = slotInfoOpt.exists(_._3) ||
          (isHelixReferenceType(storeTy) && !progAnalysis.isOffHeapOnlyType(storeTy))
        return (isRefArr, false)
      }
      if (isHelixReferenceType(storeTy)) {
        return (!progAnalysis.isOffHeapOnlyType(storeTy), false)
      }
      if (storeTy == nir.Type.Ptr) {
        return (true, false)
      }
      if (meta.usesCompressedRefs && storeTy == nir.Type.Int) {
        if (canonValId(storeVal).exists(encodedOrigSources.contains)) {
          return (true, false)
        }
      }
      if (access == nir.MemoryAccess.Raw &&
          isPointerSizedIntType(storeTy, is32Bit) &&
          canonValId(storeVal).exists(ptrtointTainted.contains)) {
        return (true, true)
      }
      (false, false)
    }

    // Pre-collect all method-wide fresh allocation IDs for V6 vs V3/V4 diagnostic classification
    val everFreshSatbAllocated = mutable.Set.empty[Long]
    val everFreshYoungAllocated = mutable.Set.empty[Long]
    val inlineTlabBumpedStarts = mutable.Set.empty[Long]
    val allGuardedRegisteredBoxCanonIds = mutable.Set.empty[Long]
    reachableBlocks.foreach { blk =>
      blk.insts.foreach {
        case nir.Inst.Let(id, nir.Op.Call(_, nir.Val.Global(callee, _), args), _) =>
          val cid = canonId(id.id)
          val (allocSatb, allocYoung) = loweredAllocFreshness(callee, args)
          if (allocSatb) {
            everFreshSatbAllocated += cid
            if (allocYoung) everFreshYoungAllocated += cid
          }
        case nir.Inst.Let(
              _,
              nir.Op.Store(nir.Type.Ptr, slotPtr, storeVal, Some(nir.MemoryOrder.Monotonic), _, _),
              _
            ) =>
          helixTlabBumpStartId(slotPtr, storeVal).foreach { startCid =>
            inlineTlabBumpedStarts += startCid
            everFreshSatbAllocated += startCid
            everFreshYoungAllocated += startCid
          }
        case _ => ()
      }
    }
    if (inlineTlabBumpedStarts.nonEmpty) {
      val headerWordToClass: Map[Long, nir.Global.Top] =
        if (!meta.usesCompactClassRefs) Map.empty
        else {
          meta.classBase.members.flatMap { cls =>
            meta.classBase.offsetOf(meta.rtti(cls).name).map { off =>
              ClassReference.headerWord(off) -> cls.name
            }
          }.toMap
        }

      // Extract the RTTI class name from all 3 `Lower.genStoreHeader` shapes:
      // 1) Non-compact header: `Store(_, start, Val.Global(Member(cls, "type")))`
      // 2) Compact ClassBase header: `Store(Long, start, Val.Long(headerWord))`
      // 3) Compact out-of-ClassBase header:
      //    `Store(Int, Elem(Byte, start, Seq(Long(ReferenceOffset))),
      //           Trunc(Int, Isub(Long, Ptrtoint(Member(cls, "type")),
      //                                 Ptrtoint(ClassReference.Base))))`
      def extractHeaderStoreTargetAndClass(
          storeTy: nir.Type,
          slotPtr: nir.Val,
          storeVal: nir.Val
      ): Option[(Long, nir.Global.Top)] = {
        canonValId(slotPtr) match {
          case Some(startCid) if inlineTlabBumpedStarts.contains(startCid) =>
            storeVal match {
              case nir.Val.Global(nir.Global.Member(clsName, sig), _) if sig == TypeGeneratedSig =>
                Some((startCid, clsName))
              case nir.Val.Long(word) if storeTy == nir.Type.Long =>
                headerWordToClass.get(word).map(clsName => (startCid, clsName))
              case _ => None
            }
          case Some(ptrCid) if storeTy == nir.Type.Int =>
            defOps.get(ptrCid) match {
              case Some(
                    nir.Op.Elem(
                      nir.Type.Byte,
                      baseObj,
                      Seq(nir.Val.Long(off))
                    )
                  ) if off == ClassReference.ReferenceOffset.toLong =>
                canonValId(baseObj).filter(inlineTlabBumpedStarts.contains).flatMap { startCid =>
                  canonValId(storeVal).flatMap(defOps.get) match {
                    case Some(nir.Op.Conv(nir.Conv.Trunc, nir.Type.Int, diffVal)) =>
                      canonValId(diffVal).flatMap(defOps.get) match {
                        case Some(nir.Op.Bin(nir.Bin.Isub, nir.Type.Long, rttiIntVal, baseIntVal)) =>
                          val baseOk =
                            canonValId(baseIntVal).flatMap(defOps.get) match {
                              case Some(nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Long, baseGlobal)) if baseGlobal == ClassReference.Base =>
                                true
                              case _ => false
                            }
                          if (!baseOk) None
                          else {
                            canonValId(rttiIntVal).flatMap(defOps.get) match {
                              case Some(
                                    nir.Op.Conv(
                                      nir.Conv.Ptrtoint,
                                      nir.Type.Long,
                                      nir.Val.Global(nir.Global.Member(clsName, sig), _)
                                    )
                                  ) if sig == TypeGeneratedSig =>
                                Some((startCid, clsName))
                              case _ => None
                            }
                          }
                        case _ => None
                      }
                    case _ => None
                  }
                }
              case _ => None
            }
          case _ => None
        }
      }

      reachableBlocks.foreach { blk =>
        blk.insts.foreach {
          case nir.Inst.Let(_, nir.Op.Store(storeTy, slotPtr, storeVal, _, _, _), _) =>
            extractHeaderStoreTargetAndClass(storeTy, slotPtr, storeVal).foreach {
              case (_, clsName) =>
                if (clsName == nir.Rt.BlobArray.name) {
                  fail(
                    defnName,
                    "V1",
                    "BlobArray allocated via Helix inline TLAB instead of scalanative_GC_helix_alloc_blob_array"
                  )
                }
                meta.analysis.infos.get(clsName) match {
                  case Some(cls: Class)
                      if meta.layout(cls).hasConservativeFields &&
                        !HelixLoweringAnalysis.isModuleLoadClassAlloc(cls, defnName) =>
                    fail(
                      defnName,
                      "V1",
                      s"Conservative-field class ${clsName.show} allocated via Helix inline TLAB instead of scalanative_GC_helix_alloc_raw_ptr_box"
                    )
                  case _ => ()
                }
            }
          case _ => ()
        }
      }
    }

    val ctorFreshThisCidOpt: Option[Long] = defnName match {
      case nir.Global.Member(ClassRef(cls), sig)
          if sig.isCtor && !cls.isModule &&
            cls.parent.exists(_.name == nir.Rt.Object.name) =>
        loweredCfg.entry.params.headOption.map(p => canonId(p.id.id))
      case _ => None
    }

    def isCtorThisOrDerived(v: nir.Val): Boolean =
      ctorFreshThisCidOpt.exists { thisCid =>
        canonValId(v).contains(thisCid) ||
        baseObjIdOfSlot(v).contains(thisCid) ||
        (meta.usesCompressedRefs && v.ty == nir.Type.Int &&
        canonValId(v).flatMap(encodedOrigSources.get).exists(_.exists(s => canonValId(s).contains(thisCid))))
      }

    def isCtorFreshThisFieldSlot(slotPtr: nir.Val, access: nir.MemoryAccess): Boolean =
      access == nir.MemoryAccess.Field &&
        ctorFreshThisCidOpt.exists { thisCid =>
          canonValId(slotPtr).flatMap(elemBaseAndField.get).exists {
            case (baseVal, Some(_), false) => canonValId(baseVal).contains(thisCid)
            case _                         => false
          }
        }

    final case class BlockFlowState(
        freshSatbFree: Set[Long],
        freshYoung: Set[Long],
        ctorThisState: Int, // 2=Untouched (all ref fields null), 1=WrittenNoSafepoint, 0=Dead
        freshUnescaped: Map[Long, Set[Seq[Long]]], // zero-init unescaped allocCid -> written const slot paths
        satbGuarded: Set[(Long, Seq[Long])],
        mustNotMarking: Boolean,
        registeredBoxedPtrs: Set[Long],
        liveEvacLoads: Set[Long],
        liveEvacConds: Map[Long, Boolean], // condCanonId -> trueMeansEvacActive (Ine=true, Ieq=false)
        liveMarkingLoads: Set[Long],
        liveMarkingConds: Map[Long, Boolean],
        liveWeakLoads: Set[Long],
        liveWeakConds: Map[Long, Boolean], // condCanonId -> trueMeansAnySlow (Ine=true, Ieq=false)
        liveEvacMarkLoads: Set[Long],
        liveEvacMarkConds: Map[Long, Boolean], // condCanonId -> trueMeansEvacOrMarking (Ine=true, Ieq=false)
        liveCardTableLoads: Set[Long],
        liveSafeCompressedEncLoads: Set[Long],
        mustInEvac: Boolean,
        mustNotEvac: Boolean,
        pendingCards: Map[(Long, Seq[Long]), Boolean]
    )

    val emptyFlowState = BlockFlowState(
      freshSatbFree = Set.empty,
      freshYoung = Set.empty,
      ctorThisState = 0,
      freshUnescaped = Map.empty,
      satbGuarded = Set.empty,
      mustNotMarking = false,
      registeredBoxedPtrs = Set.empty,
      liveEvacLoads = Set.empty,
      liveEvacConds = Map.empty,
      liveMarkingLoads = Set.empty,
      liveMarkingConds = Map.empty,
      liveWeakLoads = Set.empty,
      liveWeakConds = Map.empty,
      liveEvacMarkLoads = Set.empty,
      liveEvacMarkConds = Map.empty,
      liveCardTableLoads = Set.empty,
      liveSafeCompressedEncLoads = Set.empty,
      mustInEvac = false,
      mustNotEvac = false,
      pendingCards = Map.empty
    )

    val entryFlowState =
      if (ctorFreshThisCidOpt.isDefined) emptyFlowState.copy(ctorThisState = 2)
      else emptyFlowState

    val inFlowMap = mutable.Map.empty[Block, BlockFlowState]
    val outFlowMap = mutable.Map.empty[Block, BlockFlowState]

    def edgeFlagsFromPred(
        pred: Block,
        predOut: BlockFlowState,
        target: Block
    ): (Boolean, Boolean, Boolean) = {
      var eInEvac = predOut.mustInEvac
      var eNotEvac = predOut.mustNotEvac
      var eNotMarking = predOut.mustNotMarking
      pred.insts.lastOption.foreach {
        case nir.Inst.If(nir.Val.Local(cond, _), thenNext, elseNext) if thenNext.id != elseNext.id =>
          val cCond = canonId(cond.id)
          val isThen = thenNext.id == target.id
          val isElse = elseNext.id == target.id
          predOut.liveEvacConds.get(cCond).foreach { trueMeansEvac =>
            if ((trueMeansEvac && isThen) || (!trueMeansEvac && isElse)) {
              eInEvac = true
              eNotEvac = false
            } else if ((trueMeansEvac && isElse) || (!trueMeansEvac && isThen)) {
              eNotEvac = true
              eInEvac = false
            }
          }
          predOut.liveMarkingConds.get(cCond).foreach { trueMeansMarking =>
            if ((trueMeansMarking && isElse) || (!trueMeansMarking && isThen)) {
              eNotMarking = true
            } else if ((trueMeansMarking && isThen) || (!trueMeansMarking && isElse)) {
              eNotMarking = false
            }
          }
          predOut.liveWeakConds.get(cCond).foreach { trueMeansSlow =>
            // `(evacActive | ...) == 0` implies `evacActive == 0`!
            if ((trueMeansSlow && isElse) || (!trueMeansSlow && isThen)) {
              eNotEvac = true
              eInEvac = false
            }
          }
          predOut.liveEvacMarkConds.get(cCond).foreach { trueMeansSlow =>
            // `(evacActive | markingActive) == 0` proves BOTH `evacActive == 0`
            // AND `markingActive == 0`!
            if ((trueMeansSlow && isElse) || (!trueMeansSlow && isThen)) {
              eNotEvac = true
              eInEvac = false
              eNotMarking = true
            }
          }
        case _ => ()
      }
      (eInEvac, eNotEvac, eNotMarking)
    }

    def computeBlockInFlow(blk: Block): BlockFlowState = {
      if (blk.isEntry) return entryFlowState
      if (blk.inEdges.isEmpty) return emptyFlowState

      var hasUnwindPred = false
      val visitedNonUnwind = mutable.ArrayBuffer.empty[(Block, BlockFlowState)]
      val visitedAll = mutable.ArrayBuffer.empty[(Block, BlockFlowState)]
      val mergedPending = mutable.Map.empty[(Long, Seq[Long]), Boolean]

      blk.inEdges.foreach { e =>
        val isUnw = e.next.isInstanceOf[nir.Next.Unwind]
        if (isUnw) hasUnwindPred = true
        outFlowMap.get(e.from).foreach { st =>
          visitedAll += ((e.from, st))
          if (!isUnw) {
            visitedNonUnwind += ((e.from, st))
            val discharged =
              outOfHeapCardFalseEdgeDischarges.getOrElse((e.from, blk), Set.empty)
            st.pendingCards.foreach {
              case (k, wasFresh) if !discharged.contains(k) =>
                mergedPending(k) = mergedPending.getOrElse(k, false) || wasFresh
              case _ => ()
            }
          }
        }
      }

      // `registeredBoxedPtrs` persists across safepoints/unwind once registered:
      // intersect over all visited incoming edges (adding per-edge null/out-of-heap grants).
      val mergedRegBoxes: Set[Long] =
        if (visitedAll.isEmpty) Set.empty
        else {
          def edgeBoxes(p: Block, st: BlockFlowState): Set[Long] =
            st.registeredBoxedPtrs ++
              edgeBoxedPtrNullOrOutHeapGrants.getOrElse((p, blk), Set.empty)
          var acc = edgeBoxes(visitedAll.head._1, visitedAll.head._2)
          var i = 1
          while (i < visitedAll.size && acc.nonEmpty) {
            acc = acc.intersect(edgeBoxes(visitedAll(i)._1, visitedAll(i)._2))
            i += 1
          }
          acc
        }

      if (hasUnwindPred || visitedNonUnwind.isEmpty) {
        emptyFlowState.copy(
          registeredBoxedPtrs = mergedRegBoxes,
          pendingCards = mergedPending.toMap
        )
      } else {
        val (p0, s0) = visitedNonUnwind.head
        var fSatb = s0.freshSatbFree
        var fYoung = s0.freshYoung
        var cThisState = s0.ctorThisState
        var fUnescaped = s0.freshUnescaped
        var lEvacLoads = s0.liveEvacLoads
        var lEvacConds = s0.liveEvacConds
        var lMarkLoads = s0.liveMarkingLoads
        var lMarkConds = s0.liveMarkingConds
        var lWeakLoads = s0.liveWeakLoads
        var lWeakConds = s0.liveWeakConds
        var lEvacMarkLoads = s0.liveEvacMarkLoads
        var lEvacMarkConds = s0.liveEvacMarkConds
        var lCardTableLoads = s0.liveCardTableLoads
        var lSafeEncLoads = s0.liveSafeCompressedEncLoads

        val (eIn0, eNot0, eNotM0) = edgeFlagsFromPred(p0, s0, blk)
        var allInEvac = eIn0
        var allNotEvac = eNot0
        var allNotMarking = eNotM0

        // For `satbGuarded`, an edge with `edgeNotMarking == true` acts as Top (all slots safe while markingActive == 0).
        var hasExplicitSatbSet = !eNotM0
        var fSatbGuarded = if (eNotM0) Set.empty[(Long, Seq[Long])] else s0.satbGuarded

        var i = 1
        while (i < visitedNonUnwind.size) {
          val (pi, si) = visitedNonUnwind(i)
          fSatb = fSatb.intersect(si.freshSatbFree)
          fYoung = fYoung.intersect(si.freshYoung)
          if (si.ctorThisState < cThisState) cThisState = si.ctorThisState
          if (fUnescaped.nonEmpty) {
            fUnescaped = fUnescaped.flatMap {
              case (k, wAcc) =>
                si.freshUnescaped.get(k).map(wi => k -> (wAcc ++ wi))
            }
          }
          lEvacLoads = lEvacLoads.intersect(si.liveEvacLoads)
          lEvacConds = lEvacConds.filter { case (k, v) => si.liveEvacConds.get(k).contains(v) }
          lMarkLoads = lMarkLoads.intersect(si.liveMarkingLoads)
          lMarkConds = lMarkConds.filter { case (k, v) => si.liveMarkingConds.get(k).contains(v) }
          lWeakLoads = lWeakLoads.intersect(si.liveWeakLoads)
          lWeakConds = lWeakConds.filter { case (k, v) => si.liveWeakConds.get(k).contains(v) }
          lEvacMarkLoads = lEvacMarkLoads.intersect(si.liveEvacMarkLoads)
          lEvacMarkConds = lEvacMarkConds.filter { case (k, v) => si.liveEvacMarkConds.get(k).contains(v) }
          lCardTableLoads = lCardTableLoads.intersect(si.liveCardTableLoads)
          lSafeEncLoads = lSafeEncLoads.intersect(si.liveSafeCompressedEncLoads)

          val (eIn, eNot, eNotM) = edgeFlagsFromPred(pi, si, blk)
          allInEvac = allInEvac && eIn
          allNotEvac = allNotEvac && eNot
          allNotMarking = allNotMarking && eNotM

          if (!eNotM) {
            if (!hasExplicitSatbSet) {
              fSatbGuarded = si.satbGuarded
              hasExplicitSatbSet = true
            } else {
              fSatbGuarded = fSatbGuarded.intersect(si.satbGuarded)
            }
          }
          i += 1
        }

        if (blk.params.nonEmpty) {
          // Kill any dominating unescaped ID that is passed as a block param arg
          // (creating a distinct SSA alias whose escapes wouldn't clear the base).
          val passedArgs = mutable.Set.empty[Long]
          visitedNonUnwind.foreach {
            case (pred, _) =>
              pred.outEdges.foreach { e =>
                if (e.to == blk && !e.next.isInstanceOf[nir.Next.Unwind]) {
                  e.next match {
                    case nir.Next.Label(_, args) =>
                      args.foreach { a =>
                        canonValId(a).foreach { cid =>
                          passedArgs += cid
                          encodedOrigSources.get(cid).foreach { srcs =>
                            srcs.foreach(s => canonValId(s).foreach(passedArgs += _))
                          }
                        }
                        baseObjIdOfSlot(a).foreach(passedArgs += _)
                      }
                    case _ => ()
                  }
                }
              }
          }
          val preKillUnescaped = fUnescaped
          if (passedArgs.nonEmpty && fUnescaped.nonEmpty) {
            fUnescaped = fUnescaped.filterNot { case (k, _) => passedArgs.contains(k) }
          }
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val paramCid = canonId(blk.params(pIdx).id.id)
            // Propagate zero-init unescaped state across inline TLAB fast/slow
            // allocation diamonds: every incoming edge passes an unescaped alloc
            // local that does NOT dominate `blk` (not in `preKillUnescaped`).
            var allUnescapedDiamond = visitedNonUnwind.nonEmpty
            var mergedDiamondPaths = Set.empty[Seq[Long]]
            var ui = 0
            while (ui < visitedNonUnwind.size && allUnescapedDiamond) {
              val (pred, predOut) = visitedNonUnwind(ui)
              val edgesToBlk = pred.outEdges.filter(e => e.to == blk && !e.next.isInstanceOf[nir.Next.Unwind])
              if (edgesToBlk.isEmpty) {
                allUnescapedDiamond = false
              } else {
                edgesToBlk.foreach { e =>
                  e.next match {
                    case nir.Next.Label(_, args) if pIdx < args.size =>
                      canonValId(args(pIdx)) match {
                        case Some(argCid) if !preKillUnescaped.contains(argCid) =>
                          predOut.freshUnescaped.get(argCid) match {
                            case Some(paths) => mergedDiamondPaths = mergedDiamondPaths ++ paths
                            case None        => allUnescapedDiamond = false
                          }
                        case _ => allUnescapedDiamond = false
                      }
                    case _ => allUnescapedDiamond = false
                  }
                }
              }
              ui += 1
            }
            if (allUnescapedDiamond) {
              fUnescaped = fUnescaped + (paramCid -> mergedDiamondPaths)
            }
            val allFreshSatb = visitedNonUnwind.forall {
              case (pred, predOut) =>
                val edgesToBlk = pred.outEdges.filter(e => e.to == blk && !e.next.isInstanceOf[nir.Next.Unwind])
                edgesToBlk.nonEmpty && edgesToBlk.forall { e =>
                  e.next match {
                    case nir.Next.Label(_, args) if pIdx < args.size =>
                      canonValId(args(pIdx)).exists(predOut.freshSatbFree.contains)
                    case _ => false
                  }
                }
            }
            if (allFreshSatb) {
              fSatb = fSatb + paramCid
              everFreshSatbAllocated += paramCid
              val allFreshYoung = visitedNonUnwind.forall {
                case (pred, predOut) =>
                  val edgesToBlk = pred.outEdges.filter(e => e.to == blk && !e.next.isInstanceOf[nir.Next.Unwind])
                  edgesToBlk.nonEmpty && edgesToBlk.forall { e =>
                    e.next match {
                      case nir.Next.Label(_, args) if pIdx < args.size =>
                        canonValId(args(pIdx)).exists(predOut.freshYoung.contains)
                      case _ => false
                    }
                  }
              }
              if (allFreshYoung) {
                fYoung = fYoung + paramCid
                everFreshYoungAllocated += paramCid
              }
            }
            if (blk.params(pIdx).ty == nir.Type.Bool) {
              var agreedPolarity: Option[Boolean] = None
              var allAgree = true
              var vi = 0
              while (vi < visitedNonUnwind.size && allAgree) {
                val (pred, predOut) = visitedNonUnwind(vi)
                val edgesToBlk = pred.outEdges.filter(e => e.to == blk && !e.next.isInstanceOf[nir.Next.Unwind])
                if (edgesToBlk.isEmpty) {
                  allAgree = false
                } else {
                  edgesToBlk.foreach { e =>
                    e.next match {
                      case nir.Next.Label(_, args) if pIdx < args.size =>
                        val polOpt = canonValId(args(pIdx)).flatMap(predOut.liveEvacConds.get)
                        polOpt match {
                          case Some(pol) =>
                            agreedPolarity match {
                              case None                      => agreedPolarity = Some(pol)
                              case Some(prev) if prev == pol => ()
                              case _                         => allAgree = false
                            }
                          case None => allAgree = false
                        }
                      case _ => allAgree = false
                    }
                  }
                }
                vi += 1
              }
              if (allAgree) {
                agreedPolarity.foreach { pol =>
                  lEvacConds = lEvacConds + (paramCid -> pol)
                }
              }
            }
            pIdx += 1
          }
        }

        BlockFlowState(
          freshSatbFree = fSatb,
          freshYoung = fYoung,
          ctorThisState = cThisState,
          freshUnescaped = fUnescaped,
          satbGuarded = fSatbGuarded,
          mustNotMarking = allNotMarking,
          registeredBoxedPtrs = mergedRegBoxes,
          liveEvacLoads = lEvacLoads,
          liveEvacConds = lEvacConds,
          liveMarkingLoads = lMarkLoads,
          liveMarkingConds = lMarkConds,
          liveWeakLoads = lWeakLoads,
          liveWeakConds = lWeakConds,
          liveEvacMarkLoads = lEvacMarkLoads,
          liveEvacMarkConds = lEvacMarkConds,
          liveCardTableLoads = lCardTableLoads,
          liveSafeCompressedEncLoads = lSafeEncLoads,
          mustInEvac = allInEvac,
          mustNotEvac = allNotEvac,
          pendingCards = mergedPending.toMap
        )
      }
    }

    def runBlockTransfer(blk: Block, inSt: BlockFlowState): BlockFlowState = {
      val curFreshSatb = mutable.Set.empty[Long] ++= inSt.freshSatbFree
      val curFreshYoung = mutable.Set.empty[Long] ++= inSt.freshYoung
      var curCtorThisState = inSt.ctorThisState
      val curFreshUnescaped = mutable.Map.empty[Long, Set[Seq[Long]]] ++= inSt.freshUnescaped
      val curSatbGuarded = mutable.Set.empty[(Long, Seq[Long])] ++= inSt.satbGuarded
      var curMustNotMarking = inSt.mustNotMarking
      val curRegBoxes = mutable.Set.empty[Long] ++= inSt.registeredBoxedPtrs
      val curLiveEvacLoads = mutable.Set.empty[Long] ++= inSt.liveEvacLoads
      val curLiveEvacConds = mutable.Map.empty[Long, Boolean] ++= inSt.liveEvacConds
      val curLiveMarkLoads = mutable.Set.empty[Long] ++= inSt.liveMarkingLoads
      val curLiveMarkConds = mutable.Map.empty[Long, Boolean] ++= inSt.liveMarkingConds
      val curLiveWeakLoads = mutable.Set.empty[Long] ++= inSt.liveWeakLoads
      val curLiveWeakConds = mutable.Map.empty[Long, Boolean] ++= inSt.liveWeakConds
      val curLiveEvacMarkLoads = mutable.Set.empty[Long] ++= inSt.liveEvacMarkLoads
      val curLiveEvacMarkConds = mutable.Map.empty[Long, Boolean] ++= inSt.liveEvacMarkConds
      val curLiveCardTableLoads = mutable.Set.empty[Long] ++= inSt.liveCardTableLoads
      val curLiveSafeEncLoads = mutable.Set.empty[Long] ++= inSt.liveSafeCompressedEncLoads
      var curMustInEvac = inSt.mustInEvac
      var curMustNotEvac = inSt.mustNotEvac
      val curPendingCards = mutable.Map.empty[(Long, Seq[Long]), Boolean] ++= inSt.pendingCards

      def clearAtSafepoint(preserveUntouchedCtorThis: Boolean = false): Unit = {
        curFreshSatb.clear()
        curFreshYoung.clear()
        if (!(preserveUntouchedCtorThis && curCtorThisState == 2)) {
          curCtorThisState = 0
        }
        curSatbGuarded.clear()
        curMustNotMarking = false
        curLiveEvacLoads.clear()
        curLiveEvacConds.clear()
        curLiveMarkLoads.clear()
        curLiveMarkConds.clear()
        curLiveWeakLoads.clear()
        curLiveWeakConds.clear()
        curLiveEvacMarkLoads.clear()
        curLiveEvacMarkConds.clear()
        curLiveCardTableLoads.clear()
        curLiveSafeEncLoads.clear()
        curMustInEvac = false
        curMustNotEvac = false
      }

      blk.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          val lid = id.id
          val cid = canonId(lid)
          op match {
            case nir.Op.Load(ty, ptr, _, access, _) =>
              loadedStateFieldIdx.get(lid).foreach {
                case idx if idx == GCHelixStateEvacIdx.value                         => curLiveEvacLoads += cid
                case idx if idx == GCHelixStateMarkingIdx.value                      => curLiveMarkLoads += cid
                case idx if idx == GCHelixStateWeakProcFlagsIdx.value || idx == -100 =>
                  curLiveWeakLoads += cid
                case idx
                    if idx == GCHelixStateCardTableIdx.value ||
                      idx == GCHelixStateCardTableBiasIdx.value =>
                  curLiveCardTableLoads += cid
                case _ => ()
              }
              if (meta.usesCompressedRefs && curMustNotEvac && ty == nir.Type.Int &&
                  access != nir.MemoryAccess.ArrayLength &&
                  !isStackVal(ptr) && !isModuleSlotVal(ptr) && !isModuleReadyVal(ptr) &&
                  isTrackedNonImmortalCompressedEncLoad(lid, ptr)) {
                curLiveSafeEncLoads += cid
              }

            case nir.Op.AtomicLoad(nir.Type.Int, ptr, _)
                if meta.usesCompressedRefs && curMustNotEvac &&
                  !isStackVal(ptr) && !isModuleSlotVal(ptr) && !isModuleReadyVal(ptr) &&
                  isTrackedNonImmortalCompressedEncLoad(lid, ptr) =>
              curLiveSafeEncLoads += cid

            case nir.Op.Bin(nir.Bin.And, nir.Type.Int, nir.Val.Local(l, _), nir.Val.Int(mask))
                if curLiveWeakLoads.contains(canonId(l.id)) &&
                  (mask == 0x00ffffff || mask == 0x00ff00ff || mask == 0x0000ffff) =>
              if (mask == 0x0000ffff) {
                curLiveEvacMarkLoads += cid
              } else {
                curLiveWeakLoads += cid
                if (mask == 0x00ffffff) {
                  curLiveEvacMarkLoads += cid
                }
              }

            case nir.Op.Bin(nir.Bin.Or, nir.Type.Byte, nir.Val.Local(l, _), nir.Val.Local(r, _)) =>
              val cl = canonId(l.id)
              val cr = canonId(r.id)
              val isEvacMarkOr =
                (curLiveEvacLoads.contains(cl) && curLiveMarkLoads.contains(cr)) ||
                  (curLiveMarkLoads.contains(cl) && curLiveEvacLoads.contains(cr))
              if (isEvacMarkOr && loadedStateFieldIdx.get(lid).contains(-103)) {
                curLiveEvacMarkLoads += cid
              } else {
                val lLive = curLiveEvacLoads.contains(cl) || curLiveMarkLoads.contains(cl) ||
                  curLiveWeakLoads.contains(cl) || curLiveEvacMarkLoads.contains(cl)
                val rLive = curLiveEvacLoads.contains(cr) || curLiveMarkLoads.contains(cr) ||
                  curLiveWeakLoads.contains(cr) || curLiveEvacMarkLoads.contains(cr)
                if (lLive && rLive && loadedStateFieldIdx.get(lid).contains(-102)) {
                  curLiveWeakLoads += cid
                }
              }

            case nir.Op.Comp(comp @ (nir.Comp.Ine | nir.Comp.Ieq), _, lhs, rhs) =>
              val isZeroRhs = rhs match {
                case nir.Val.Byte(0) | nir.Val.Int(0) => true
                case _                                => false
              }
              val isZeroLhs = lhs match {
                case nir.Val.Byte(0) | nir.Val.Int(0) => true
                case _                                => false
              }
              val stateValOpt =
                if (isZeroRhs) canonValId(lhs)
                else if (isZeroLhs) canonValId(rhs)
                else None
              val isIne = comp == nir.Comp.Ine
              stateValOpt.foreach { scid =>
                if (curLiveEvacLoads.contains(scid)) {
                  curLiveEvacConds(cid) = isIne
                } else if (curLiveMarkLoads.contains(scid)) {
                  curLiveMarkConds(cid) = isIne
                } else if (curLiveEvacMarkLoads.contains(scid)) {
                  curLiveEvacMarkConds(cid) = isIne
                } else if (curLiveWeakLoads.contains(scid)) {
                  curLiveWeakConds(cid) = isIne
                }
              }

            case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
              val extOpt = externName(callee)
              if (extOpt.contains(CardFastExternName) && args.nonEmpty) {
                curPendingCards.remove(slotIdentityKey(args.head))
              } else if (extOpt.exists(SatbBarrierExterns.contains) && args.nonEmpty) {
                curSatbGuarded += slotIdentityKey(args.head)
              } else if (extOpt.contains(RegisterRawPtrOwnerExternName) && args.nonEmpty) {
                canonValId(args.head).foreach(curRegBoxes += _)
                args.foreach(killUnescapedVal(curFreshUnescaped, _))
                if (curCtorThisState > 0 && args.exists(isCtorThisOrDerived)) {
                  curCtorThisState = 0
                }
              } else if (extOpt.exists(RawAtomicStoreOrExchangeExterns.contains) && args.size >= 2) {
                val slotPtr = args(0)
                val storeVal = args(1)
                killUnescapedVal(curFreshUnescaped, slotPtr)
                killUnescapedVal(curFreshUnescaped, storeVal)
                if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshSatb && !curMustNotMarking) {
                    curSatbGuarded.remove(sKey)
                  }
                  if (!isFreshYoung && !isHelixConstantNonHeap(storeVal)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
                if (curCtorThisState > 0) {
                  if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                  else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                    curCtorThisState = 1
                  }
                }
              } else if (extOpt.contains("scalanative_GC_helix_store_ref_compressed_cold") && args.size >= 2) {
                val slotPtr = args(0)
                val storeVal = args(1)
                if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  baseOpt.foreach { bId =>
                    curFreshUnescaped.get(bId).foreach { written =>
                      if (isAllConstElemPath(slotPtr)) {
                        curFreshUnescaped(bId) = written + sKey._2
                      } else {
                        curFreshUnescaped.remove(bId)
                      }
                    }
                  }
                }
                killUnescapedVal(curFreshUnescaped, storeVal)
                if (curCtorThisState > 0) {
                  if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                  else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                    curCtorThisState = 1
                  }
                }
              } else {
                if (extOpt.exists(nm =>
                      PinRefRegExterns.contains(nm) ||
                        nm == "scalanative_GC_helix_load_ref_compressed_cold" ||
                        nm.startsWith("llvm.prefetch")
                    ) ||
                    nonEscapingBarrierAddrIds.contains(lid)) {
                  ()
                } else if (extOpt.exists(LoadBarrierExterns.contains)) {
                  args.headOption.foreach(killUnescapedVal(curFreshUnescaped, _))
                } else {
                  args.foreach(killUnescapedVal(curFreshUnescaped, _))
                }
                val (allocSatb, allocYoung) = loweredAllocFreshness(callee, args)
                if (allocSatb) {
                  clearAtSafepoint()
                  curFreshSatb += cid
                  if (allocYoung) curFreshYoung += cid
                  if (isZeroInitDirectAlloc(callee)) {
                    curFreshUnescaped(cid) = Set.empty
                  }
                } else if (!isLoweredCallSafepointFree(callee)) {
                  val isPrologueSp =
                    extOpt.exists(PrologueSafepointExterns.contains) &&
                      !args.exists(isCtorThisOrDerived)
                  clearAtSafepoint(preserveUntouchedCtorThis = isPrologueSp)
                } else if (curCtorThisState > 0) {
                  val escapesThis =
                    if (extOpt.exists(nm =>
                          PinRefRegExterns.contains(nm) ||
                            nm == "scalanative_GC_helix_load_ref_compressed_cold"
                        )) false
                    else if (extOpt.exists(LoadBarrierExterns.contains))
                      args.headOption.exists(isCtorThisOrDerived)
                    else args.exists(isCtorThisOrDerived)
                  if (escapesThis) curCtorThisState = 0
                }
              }

            case nir.Op.Call(_, ptr, args) =>
              killUnescapedVal(curFreshUnescaped, ptr)
              args.foreach(killUnescapedVal(curFreshUnescaped, _))
              clearAtSafepoint()

            case nir.Op.Conv(nir.Conv.Ptrtoint, _, v) =>
              if (!nonEscapingBarrierAddrIds.contains(lid)) {
                killUnescapedVal(curFreshUnescaped, v)
              }
              if (curCtorThisState > 0 && canonValId(v) == ctorFreshThisCidOpt) {
                curCtorThisState = 0
              }

            case nir.Op.Insert(_, v, _) =>
              killUnescapedVal(curFreshUnescaped, v)
              if (curCtorThisState > 0 && isCtorThisOrDerived(v)) {
                curCtorThisState = 0
              }

            case nir.Op.Store(storeTy, slotPtr, storeVal, memOrder, access, _) =>
              helixTlabBumpStartId(slotPtr, storeVal) match {
                case Some(startCid)
                    if storeTy == nir.Type.Ptr &&
                      memOrder.contains(nir.MemoryOrder.Monotonic) =>
                  curFreshSatb += startCid
                  curFreshYoung += startCid
                  curFreshUnescaped(startCid) = Set.empty
                case _ =>
                  if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                    isCardTableByteStore(storeTy, slotPtr, storeVal, memOrder) match {
                      case Some((cardBaseCid, markedSlotKey)) =>
                        if (curLiveCardTableLoads.contains(cardBaseCid)) {
                          curPendingCards.remove(markedSlotKey)
                        }
                      case None =>
                        val (isTracked, isPtrtointStore) =
                          isGcTrackedHeapRefStore(storeTy, slotPtr, storeVal, access)
                        if (isTracked) {
                          val sKey = slotIdentityKey(slotPtr)
                          val baseOpt = baseObjIdOfSlot(slotPtr)
                          val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                          val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                          val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                          if (!isFreshSatb && !curMustNotMarking) {
                            curSatbGuarded.remove(sKey)
                          }
                          if (!isFreshYoung &&
                              !isNonHeapOrImmortalStoredVal(storeTy, storeVal, isPtrtointStore)) {
                            curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                          }
                          baseOpt.foreach { bId =>
                            curFreshUnescaped.get(bId).foreach { written =>
                              if (isAllConstElemPath(slotPtr)) {
                                curFreshUnescaped(bId) = written + sKey._2
                              } else {
                                curFreshUnescaped.remove(bId)
                              }
                            }
                          }
                        } else if (!isAllConstElemPath(slotPtr) &&
                            !baseObjIdOfSlot(slotPtr).exists(bId => canonValId(slotPtr).contains(bId))) {
                          baseObjIdOfSlot(slotPtr).foreach(curFreshUnescaped.remove)
                        }
                    }
                  }
                  killUnescapedVal(curFreshUnescaped, storeVal)
                  if (curCtorThisState > 0) {
                    if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                    else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                      curCtorThisState = 1
                    }
                  }
              }

            case nir.Op.AtomicStore(storeTy, slotPtr, storeVal, _) =>
              killUnescapedVal(curFreshUnescaped, slotPtr)
              killUnescapedVal(curFreshUnescaped, storeVal)
              if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                val (isTracked, isPtrtointStore) =
                  isGcTrackedHeapRefStore(storeTy, slotPtr, storeVal, nir.MemoryAccess.Raw)
                if (isTracked) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshSatb && !curMustNotMarking) {
                    curSatbGuarded.remove(sKey)
                  }
                  if (!isFreshYoung &&
                      !isNonHeapOrImmortalStoredVal(storeTy, storeVal, isPtrtointStore)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
              }
              if (curCtorThisState > 0) {
                if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                  curCtorThisState = 1
                }
              }

            case nir.Op.AtomicUpdate(_, storeTy, slotPtr, storeVal, _) =>
              killUnescapedVal(curFreshUnescaped, slotPtr)
              killUnescapedVal(curFreshUnescaped, storeVal)
              if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                val (isTracked, isPtrtointStore) =
                  isGcTrackedHeapRefStore(storeTy, slotPtr, storeVal, nir.MemoryAccess.Raw)
                if (isTracked) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshSatb && !curMustNotMarking) {
                    curSatbGuarded.remove(sKey)
                  }
                  if (!isFreshYoung &&
                      !isNonHeapOrImmortalStoredVal(storeTy, storeVal, isPtrtointStore)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
              }
              if (curCtorThisState > 0) {
                if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                  curCtorThisState = 1
                }
              }

            case nir.Op.CmpXchg(casTy, slotPtr, _, desired, _, _, _) =>
              killUnescapedVal(curFreshUnescaped, slotPtr)
              killUnescapedVal(curFreshUnescaped, desired)
              if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                val (isTracked, isPtrtointStore) =
                  isGcTrackedHeapRefStore(casTy, slotPtr, desired, nir.MemoryAccess.Raw)
                if (isTracked) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshYoung &&
                      !isNonHeapOrImmortalStoredVal(casTy, desired, isPtrtointStore)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
              }
              if (curCtorThisState > 0) {
                if (isCtorThisOrDerived(desired)) curCtorThisState = 0
                else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                  curCtorThisState = 1
                }
              }

            case _ => ()
          }
        case _ => ()
      }

      BlockFlowState(
        freshSatbFree = curFreshSatb.toSet,
        freshYoung = curFreshYoung.toSet,
        ctorThisState = curCtorThisState,
        freshUnescaped = curFreshUnescaped.toMap,
        satbGuarded = curSatbGuarded.toSet,
        mustNotMarking = curMustNotMarking,
        registeredBoxedPtrs = curRegBoxes.toSet,
        liveEvacLoads = curLiveEvacLoads.toSet,
        liveEvacConds = curLiveEvacConds.toMap,
        liveMarkingLoads = curLiveMarkLoads.toSet,
        liveMarkingConds = curLiveMarkConds.toMap,
        liveWeakLoads = curLiveWeakLoads.toSet,
        liveWeakConds = curLiveWeakConds.toMap,
        liveEvacMarkLoads = curLiveEvacMarkLoads.toSet,
        liveEvacMarkConds = curLiveEvacMarkConds.toMap,
        liveCardTableLoads = curLiveCardTableLoads.toSet,
        liveSafeCompressedEncLoads = curLiveSafeEncLoads.toSet,
        mustInEvac = curMustInEvac,
        mustNotEvac = curMustNotEvac,
        pendingCards = curPendingCards.toMap
      )
    }

    val worklist = mutable.Queue.empty[Block]
    val inWorklist = mutable.Set.empty[Block]
    reachableBlocks.foreach { b =>
      worklist.enqueue(b)
      inWorklist += b
    }
    while (worklist.nonEmpty) {
      val blk = worklist.dequeue()
      inWorklist -= blk
      val newIn = computeBlockInFlow(blk)
      inFlowMap(blk) = newIn
      val newOut = runBlockTransfer(blk, newIn)
      if (!outFlowMap.get(blk).contains(newOut)) {
        outFlowMap(blk) = newOut
        blk.outEdges.foreach { e =>
          if (inWorklist.add(e.to)) {
            worklist.enqueue(e.to)
          }
        }
      }
    }

    // -------------------------------------------------------------------------
    // V2: Closed LVB Resolution & Strict `rawTainted` Escape-Freedom Check
    // -------------------------------------------------------------------------
    val validLvbInputIds = mutable.Set.empty[Long]
    val lvbResolvedOutputs = mutable.Set.empty[Long]

    // Step 1: Validate every LVB call site against converged `inFlowMap` Must-dominance
    reachableBlocks.foreach { blk =>
      var mustInEvacHere = inFlowMap.getOrElse(blk, emptyFlowState).mustInEvac
      blk.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          op match {
            case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
              val extOpt = externName(callee)
              extOpt match {
                case Some(ext) if LoadBarrierExterns.contains(ext) && args.nonEmpty =>
                  val isFast = FastLoadBarrierExterns.contains(ext)
                  if (!isFast && !mustInEvacHere) {
                    fail(
                      defnName,
                      "V2",
                      s"Slow-path LVB call $ext at %${id.id} is not Must-dominated by a safepoint-free evacActive != 0 check"
                    )
                  }
                  canonValId(args.head).foreach(validLvbInputIds += _)
                  lvbResolvedOutputs += canonId(id.id)
                case Some(ext) if WeakRefBarrierExterns.contains(ext) || HelixResolvedAtomicRefLoadExterns.contains(ext) =>
                  lvbResolvedOutputs += canonId(id.id)
                case _ =>
                  val (allocSatb, _) = loweredAllocFreshness(callee, args)
                  if (allocSatb || !isLoweredCallSafepointFree(callee)) {
                    mustInEvacHere = false
                  }
              }
            case _: nir.Op.Call =>
              mustInEvacHere = false
            case _ => ()
          }
        case _ => ()
      }
    }

    // Step 2: Closed universal `.forall` `doneL` block-parameter LVB merge propagation
    def edgeCertifiesLvbSkip(fromBlk: Block, toBlk: Block, arg: nir.Val): Boolean = {
      if (isHelixConstantNonHeap(arg)) return true
      val fromOut = outFlowMap.getOrElse(fromBlk, emptyFlowState)
      val (_, eNotEvac, _) = edgeFlagsFromPred(fromBlk, fromOut, toBlk)
      if (eNotEvac) return true
      canonValId(arg).exists { cid =>
        lvbResolvedOutputs.contains(cid) ||
        edgeOutOfHeapPtrCanonIds.getOrElse((fromBlk, toBlk), Set.empty).contains(cid) ||
        edgeNotInCsetPtrCanonIds.getOrElse((fromBlk, toBlk), Set.empty).contains(cid)
      }
    }

    var lvbChanged = lvbResolvedOutputs.nonEmpty
    while (lvbChanged) {
      lvbChanged = false
      reachableBlocks.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val pid = canonId(blk.params(pIdx).id.id)
            if (!lvbResolvedOutputs.contains(pid)) {
              var hasLvbEdge = false
              val allCertified = blk.inEdges.forall { e =>
                e.next match {
                  case nir.Next.Label(_, args) if pIdx < args.size =>
                    val arg = args(pIdx)
                    if (canonValId(arg).exists(lvbResolvedOutputs.contains)) {
                      hasLvbEdge = true
                      true
                    } else {
                      edgeCertifiesLvbSkip(e.from, blk, arg)
                    }
                  case _ => false
                }
              }
              if (hasLvbEdge && allCertified && lvbResolvedOutputs.add(pid)) {
                lvbChanged = true
              }
            }
            pIdx += 1
          }
        }
        blk.insts.foreach {
          case nir.Inst.Let(id, nir.Op.Copy(v), _) =>
            val cid = canonId(id.id)
            if (canonValId(v).exists(lvbResolvedOutputs.contains) &&
                lvbResolvedOutputs.add(cid)) {
              lvbChanged = true
            }
          case nir.Inst.Let(id, nir.Op.Conv(nir.Conv.Bitcast | nir.Conv.Inttoptr, _, v), _) =>
            val cid = canonId(id.id)
            if (canonValId(v).exists(lvbResolvedOutputs.contains) &&
                lvbResolvedOutputs.add(cid)) {
              lvbChanged = true
            }
          case _ => ()
        }
      }
    }

    // Greatest fixed-point detection of null-check-only lowered loads, synchronized
    // 1:1 with `HelixLowering.initMethodAnalysis`: traces Copy, Bitcast(Ptr|RefKind),
    // full-pointer-width Ptrtoint == 0, and non-entry Next.Label block parameters
    // (computed lazily on first query so methods with no elided loads pay zero cost).
    val nullOnlyIds = mutable.Set.empty[Long]
    val reachesNullCmpIds = mutable.Set.empty[Long]
    lazy val scanNullUses: Unit = {
      val refNullNodes = mutable.Set.empty[Long]
      val intNullNodes = mutable.Set.empty[Long]
      val nonEntryLabelParams = mutable.LongMap.empty[Seq[Long]]

      reachableBlocks.foreach { blk =>
        if (!blk.isEntry && blk.params.nonEmpty) {
          nonEntryLabelParams(blk.id.id) = blk.params.map(_.id.id)
          blk.params.foreach { p =>
            if (p.ty == nir.Type.Ptr || isHelixReferenceType(p.ty)) {
              refNullNodes += p.id.id
            } else if (isPointerSizedIntType(p.ty, is32Bit)) {
              intNullNodes += p.id.id
            }
          }
        }
        blk.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            val lid = id.id
            op match {
              case nir.Op.Load(ty, _, _, _, _) if isHelixReferenceType(ty) =>
                refNullNodes += lid
              case nir.Op.AtomicLoad(ty, _, _) if isHelixReferenceType(ty) =>
                refNullNodes += lid
              case nir.Op.Conv(nir.Conv.Inttoptr, dstTy, _) if dstTy == nir.Type.Ptr || isHelixReferenceType(dstTy) =>
                refNullNodes += lid
              case nir.Op.Copy(v) =>
                if (v.ty == nir.Type.Ptr || isHelixReferenceType(v.ty)) {
                  refNullNodes += lid
                } else if (isPointerSizedIntType(v.ty, is32Bit)) {
                  intNullNodes += lid
                }
              case nir.Op.Conv(nir.Conv.Bitcast, dstTy, _) if dstTy == nir.Type.Ptr || isHelixReferenceType(dstTy) =>
                refNullNodes += lid
              case nir.Op.Conv(nir.Conv.Ptrtoint, intTy, _) if isPointerSizedIntType(intTy, is32Bit) =>
                intNullNodes += lid
              case _ => ()
            }
          case _ => ()
        }
      }

      def isNullOrZeroPtrVal(v: nir.Val): Boolean = v match {
        case nir.Val.Null     => true
        case nir.Val.Zero(ty) => ty == nir.Type.Ptr || isHelixReferenceType(ty)
        case _                => false
      }
      def isZeroIntVal(v: nir.Val): Boolean = v match {
        case nir.Val.Size(0)  => true
        case nir.Val.Long(0L) => !is32Bit
        case nir.Val.Int(0)   => is32Bit
        case nir.Val.Zero(ty) => isPointerSizedIntType(ty, is32Bit)
        case _                => false
      }

      val disqualified = mutable.Set.empty[Long]
      val forwardEdges = mutable.ArrayBuffer.empty[(Long, Long)]
      val valDisqualifier = new nir.Traverse {
        override def onVal(v: nir.Val): Unit = v match {
          case nir.Val.Local(id, _) => disqualified += id.id
          case _                    => super.onVal(v)
        }
      }

      def scanControlNext(next: nir.Next, allowPhiLabel: Boolean): Unit = next match {
        case nir.Next.None               => ()
        case nir.Next.Unwind(exc, inner) =>
          valDisqualifier.onVal(exc)
          valDisqualifier.onNext(inner)
        case nir.Next.Case(v, inner) =>
          valDisqualifier.onVal(v)
          scanControlNext(inner, allowPhiLabel)
        case nir.Next.Label(target, args) =>
          if (!allowPhiLabel) {
            args.foreach(valDisqualifier.onVal)
          } else {
            val paramsOpt = nonEntryLabelParams.get(target.id)
            var idx = 0
            while (idx < args.size) {
              args(idx) match {
                case nir.Val.Local(aid, _) =>
                  paramsOpt match {
                    case Some(ps) if idx < ps.size =>
                      val pid = ps(idx)
                      if ((refNullNodes.contains(aid.id) && refNullNodes.contains(pid)) ||
                          (intNullNodes.contains(aid.id) && intNullNodes.contains(pid))) {
                        forwardEdges += ((aid.id, pid))
                      } else {
                        disqualified += aid.id
                      }
                    case _ =>
                      disqualified += aid.id
                  }
                case other =>
                  valDisqualifier.onVal(other)
              }
              idx += 1
            }
          }
      }

      reachableBlocks.foreach { blk =>
        blk.insts.foreach {
          case _: nir.Inst.Label            => ()
          case nir.Inst.Let(id, op, unwind) =>
            val lid = id.id
            op match {
              case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, nir.Val.Local(lhsId, _), rhs) if refNullNodes.contains(lhsId.id) && isNullOrZeroPtrVal(rhs) =>
                reachesNullCmpIds += lhsId.id
              case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, lhs, nir.Val.Local(rhsId, _)) if refNullNodes.contains(rhsId.id) && isNullOrZeroPtrVal(lhs) =>
                reachesNullCmpIds += rhsId.id
              case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, nir.Val.Local(lhsId, _), rhs) if intNullNodes.contains(lhsId.id) && isZeroIntVal(rhs) =>
                reachesNullCmpIds += lhsId.id
              case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, lhs, nir.Val.Local(rhsId, _)) if intNullNodes.contains(rhsId.id) && isZeroIntVal(lhs) =>
                reachesNullCmpIds += rhsId.id
              case nir.Op.Copy(nir.Val.Local(srcId, _))
                  if (refNullNodes.contains(lid) && refNullNodes.contains(srcId.id)) ||
                    (intNullNodes.contains(lid) && intNullNodes.contains(srcId.id)) =>
                forwardEdges += ((srcId.id, lid))
              case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(srcId, _)) if refNullNodes.contains(lid) && refNullNodes.contains(srcId.id) =>
                forwardEdges += ((srcId.id, lid))
              case nir.Op.Conv(nir.Conv.Ptrtoint, _, nir.Val.Local(srcId, _)) if intNullNodes.contains(lid) && refNullNodes.contains(srcId.id) =>
                forwardEdges += ((srcId.id, lid))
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
      }

      refNullNodes.foreach { x => if (!disqualified.contains(x)) nullOnlyIds += x }
      intNullNodes.foreach { x => if (!disqualified.contains(x)) nullOnlyIds += x }

      var gfpChanged = true
      while (gfpChanged) {
        gfpChanged = false
        var i = 0
        while (i < forwardEdges.size) {
          val (src, dst) = forwardEdges(i)
          if (nullOnlyIds.contains(src) && !nullOnlyIds.contains(dst)) {
            nullOnlyIds -= src
            gfpChanged = true
          }
          i += 1
        }
      }

      var cmpChanged = reachesNullCmpIds.nonEmpty
      while (cmpChanged) {
        cmpChanged = false
        var i = 0
        while (i < forwardEdges.size) {
          val (src, dst) = forwardEdges(i)
          if (reachesNullCmpIds.contains(dst) && reachesNullCmpIds.add(src)) {
            cmpChanged = true
          }
          i += 1
        }
      }
    }
    def isNullCheckOnlyLowered(id: Long): Boolean = {
      scanNullUses
      nullOnlyIds.contains(id) && reachesNullCmpIds.contains(id)
    }

    // Step 3: Seed `rawTainted` from every non-elidable heap reference load, compressed
    // decode, raw `Inttoptr -> RefKind`, and surviving `HelixAtomic{Ref,}{Load,Exchange}Names`.
    val rawTainted = mutable.Set.empty[Long]
    val rawSourceDesc = mutable.LongMap.empty[() => String]
    val rawUnresolvedCompressedEncIds = mutable.Set.empty[Long]
    val mustNotEvacLoadedCompressedEncIds = mutable.Set.empty[Long]

    reachableBlocks.foreach { blk =>
      var mustNotEvacHere0 = inFlowMap.getOrElse(blk, emptyFlowState).mustNotEvac
      blk.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          val lid = id.id
          op match {
            case nir.Op.Load(nir.Type.Int, ptr, _, access, _)
                if meta.usesCompressedRefs && mustNotEvacHere0 &&
                  access != nir.MemoryAccess.ArrayLength &&
                  !isStackVal(ptr) && !isModuleSlotVal(ptr) && !isModuleReadyVal(ptr) &&
                  isTrackedNonImmortalCompressedEncLoad(lid, ptr) =>
              mustNotEvacLoadedCompressedEncIds += lid
            case nir.Op.AtomicLoad(nir.Type.Int, ptr, _)
                if meta.usesCompressedRefs && mustNotEvacHere0 &&
                  !isStackVal(ptr) && !isModuleSlotVal(ptr) && !isModuleReadyVal(ptr) &&
                  isTrackedNonImmortalCompressedEncLoad(lid, ptr) =>
              mustNotEvacLoadedCompressedEncIds += lid
            case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
              if (!externName(callee).exists(RawAtomicLoadOrExchangeExterns.contains)) {
                val (allocSatb, _) = loweredAllocFreshness(callee, args)
                if (allocSatb || !isLoweredCallSafepointFree(callee)) {
                  mustNotEvacHere0 = false
                }
              }
            case _: nir.Op.Call =>
              mustNotEvacHere0 = false
            case _ => ()
          }
        case _ => ()
      }
    }

    reachableBlocks.foreach { blk =>
      val blkInFlow = inFlowMap.getOrElse(blk, emptyFlowState)
      var mustNotEvacHere = blkInFlow.mustNotEvac
      val curLiveSafeEncLoadsHere = mutable.Set.empty[Long] ++= blkInFlow.liveSafeCompressedEncLoads
      blk.insts.foreach {
        case nir.Inst.Let(id, op, _) =>
          val lid = id.id
          val cid = canonId(lid)
          if (meta.usesCompressedRefs) {
            val decRoots = directDecodedRootEncSets.getOrElse(
              lid,
              directDecodedFromEnc.get(lid).toSet
            )
            decRoots.foreach { rootEnc =>
              if (mustNotEvacLoadedCompressedEncIds.contains(rootEnc)) {
                if (!curLiveSafeEncLoadsHere.contains(canonId(rootEnc))) {
                  fail(
                    defnName,
                    "V2",
                    s"Compressed heap reference load %$rootEnc decoded at %$lid across a GC safepoint"
                  )
                } else if (!mustNotEvacHere && !lvbResolvedOutputs.contains(cid)) {
                  rawTainted += cid
                  rawSourceDesc(cid) = () => s"sunk compressed heap reference decode %$lid (from %$rootEnc) outside evacActive == 0 guard"
                }
              }
            }
          }
          op match {
            case nir.Op.Load(nir.Type.Int, ptr, _, access, _)
                if meta.usesCompressedRefs && mustNotEvacHere &&
                  access != nir.MemoryAccess.ArrayLength &&
                  !isStackVal(ptr) && !isModuleSlotVal(ptr) && !isModuleReadyVal(ptr) &&
                  isTrackedNonImmortalCompressedEncLoad(lid, ptr) =>
              curLiveSafeEncLoadsHere += cid

            case nir.Op.AtomicLoad(nir.Type.Int, ptr, _)
                if meta.usesCompressedRefs && mustNotEvacHere &&
                  !isStackVal(ptr) && !isModuleSlotVal(ptr) && !isModuleReadyVal(ptr) &&
                  isTrackedNonImmortalCompressedEncLoad(lid, ptr) =>
              curLiveSafeEncLoadsHere += cid
            case nir.Op.Load(ty, ptr, _, access, _)
                if !mustNotEvacHere &&
                  access != nir.MemoryAccess.ArrayLength &&
                  !isStackVal(ptr) &&
                  !isModuleSlotVal(ptr) &&
                  !isModuleReadyVal(ptr) =>
              if (isHelixReferenceType(ty) &&
                  !progAnalysis.isImmortalOrOffHeapType(ty) &&
                  !isNullCheckOnlyLowered(lid)) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"wide heap reference load %$lid (${ty.show})"
              } else if (meta.usesCompressedRefs && ty == nir.Type.Int) {
                val slotInfoOpt0 = canonValId(ptr).flatMap(elemBaseAndField.get)
                val slotIsTrackedRef =
                  slotInfoOpt0.flatMap(_._2).exists(f => isHelixReferenceType(f.ty) && !progAnalysis.isImmortalOrOffHeapType(f.ty)) || slotInfoOpt0.exists(_._3)
                if (slotIsTrackedRef) {
                  rawUnresolvedCompressedEncIds += cid
                }
                val decodedNodes =
                  directDecodedFromEnc.collect {
                    case (decId, encId) if encId == lid => canonId(decId)
                  }.toSet ++
                    directDecodedRootEncSets.collect {
                      case (decId, roots) if roots.contains(lid) => canonId(decId)
                    }.toSet
                if (decodedNodes.nonEmpty) {
                  val targetTyOpt = decodedTargetTypes.get(lid)
                  val slotInfoOpt = canonValId(ptr).flatMap(elemBaseAndField.get)
                  val slotFieldTyOpt = slotInfoOpt.flatMap(_._2).map(_.ty)
                  val slotArrayElemTyOpt = slotInfoOpt.map(_._1.ty).collect {
                    case nir.Type.Array(et, _) => et
                  }
                  val isImmortalTarget =
                    targetTyOpt.exists(progAnalysis.isImmortalOrOffHeapType) ||
                      slotFieldTyOpt.exists(progAnalysis.isImmortalOrOffHeapType) ||
                      slotArrayElemTyOpt.exists(progAnalysis.isImmortalOrOffHeapType)
                  if (!isImmortalTarget) {
                    decodedNodes.foreach { dCid =>
                      if (!lvbResolvedOutputs.contains(dCid)) {
                        rawTainted += dCid
                        rawSourceDesc(dCid) = () => s"compressed heap reference load %$lid (decoded %$dCid)"
                      }
                    }
                  }
                }
              }

            case nir.Op.AtomicLoad(ty, ptr, _)
                if !mustNotEvacHere && !isStackVal(ptr) && !isModuleSlotVal(ptr) &&
                  !isModuleReadyVal(ptr) =>
              if (isHelixReferenceType(ty) &&
                  !progAnalysis.isImmortalOrOffHeapType(ty) &&
                  !isNullCheckOnlyLowered(lid)) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"atomic heap reference load %$lid (${ty.show})"
              } else if (ty == nir.Type.Ptr) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"atomic pointer load %$lid"
              } else if (meta.usesCompressedRefs && ty == nir.Type.Int) {
                val slotInfoOpt0 = canonValId(ptr).flatMap(elemBaseAndField.get)
                val slotIsTrackedRef =
                  slotInfoOpt0.flatMap(_._2).exists(f => isHelixReferenceType(f.ty) && !progAnalysis.isImmortalOrOffHeapType(f.ty)) || slotInfoOpt0.exists(_._3)
                if (slotIsTrackedRef) {
                  rawUnresolvedCompressedEncIds += cid
                }
                val decodedNodes =
                  directDecodedFromEnc.collect {
                    case (decId, encId) if encId == lid => canonId(decId)
                  }.toSet ++
                    directDecodedRootEncSets.collect {
                      case (decId, roots) if roots.contains(lid) => canonId(decId)
                    }.toSet
                if (decodedNodes.nonEmpty) {
                  val targetTyOpt = decodedTargetTypes.get(lid)
                  val slotInfoOpt = canonValId(ptr).flatMap(elemBaseAndField.get)
                  val slotFieldTyOpt = slotInfoOpt.flatMap(_._2).map(_.ty)
                  val slotArrayElemTyOpt = slotInfoOpt.map(_._1.ty).collect {
                    case nir.Type.Array(et, _) => et
                  }
                  val isImmortalTarget =
                    targetTyOpt.exists(progAnalysis.isImmortalOrOffHeapType) ||
                      slotFieldTyOpt.exists(progAnalysis.isImmortalOrOffHeapType) ||
                      slotArrayElemTyOpt.exists(progAnalysis.isImmortalOrOffHeapType)
                  if (!isImmortalTarget) {
                    decodedNodes.foreach { dCid =>
                      if (!lvbResolvedOutputs.contains(dCid)) {
                        rawTainted += dCid
                        rawSourceDesc(dCid) = () => s"compressed atomic heap reference load %$lid (decoded %$dCid)"
                      }
                    }
                  }
                }
              }

            case nir.Op.AtomicUpdate(_, ty, ptr, _, _)
                if !mustNotEvacHere && !isStackVal(ptr) && !isModuleSlotVal(ptr) &&
                  !isModuleReadyVal(ptr) =>
              if ((isHelixReferenceType(ty) && !progAnalysis.isImmortalOrOffHeapType(ty)) ||
                  ty == nir.Type.Ptr) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"atomic reference/pointer exchange %$lid (${ty.show})"
              }

            case nir.Op.Conv(nir.Conv.Inttoptr, toty, src)
                if meta.usesCompressedRefs &&
                  directNullCheckZextInttoptrs.contains(lid) &&
                  !isNullCheckOnlyLowered(lid) =>
              if (!lvbResolvedOutputs.contains(cid)) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"compressed null-check-only Inttoptr %$lid (${toty.show}) escaped to non-null-check use"
              }

            case nir.Op.Conv(nir.Conv.Inttoptr, toty, src)
                if !mustNotEvacHere &&
                  isHelixReferenceType(toty) &&
                  !isHelixConstantNonHeap(src) &&
                  !progAnalysis.isImmortalOrOffHeapType(toty) =>
              if (!lvbResolvedOutputs.contains(cid)) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"raw Inttoptr conversion %$lid to ${toty.show}"
              }

            case nir.Op.Conv(nir.Conv.Bitcast, toty, src)
                if meta.usesCompressedRefs &&
                  isHelixReferenceType(toty) &&
                  !progAnalysis.isImmortalOrOffHeapType(toty) &&
                  canonValId(src).exists(directNullCheckZextInttoptrs.contains) &&
                  !isNullCheckOnlyLowered(lid) =>
              if (!lvbResolvedOutputs.contains(cid)) {
                rawTainted += cid
                rawSourceDesc(cid) = () => s"compressed null-check-only Inttoptr %$lid (${toty.show}) escaped to non-null-check use"
              }

            case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
              if (externName(callee).exists(RawAtomicLoadOrExchangeExterns.contains)) {
                if (!mustNotEvacHere) {
                  rawTainted += cid
                  rawSourceDesc(cid) = () => s"atomic pointer load/exchange ${callee.show} at %$lid"
                }
              } else {
                val (allocSatb, _) = loweredAllocFreshness(callee, args)
                if (allocSatb || !isLoweredCallSafepointFree(callee)) {
                  mustNotEvacHere = false
                  curLiveSafeEncLoadsHere.clear()
                }
              }

            case _: nir.Op.Call =>
              mustNotEvacHere = false
              curLiveSafeEncLoadsHere.clear()

            case _ => ()
          }
        case _ => ()
      }
    }

    // Propagate `rawTainted` forwards across Copy/Bitcast/Ptrtoint/Inttoptr and
    // any block parameter NOT certified in `lvbResolvedOutputs`!
    var taintChanged = rawTainted.nonEmpty
    while (taintChanged) {
      taintChanged = false
      reachableBlocks.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val pid = canonId(blk.params(pIdx).id.id)
            if (!lvbResolvedOutputs.contains(pid) && !rawTainted.contains(pid)) {
              val hasTaintedIn = blk.inEdges.exists { e =>
                e.next match {
                  case nir.Next.Label(_, args) if pIdx < args.size =>
                    val arg = args(pIdx)
                    canonValId(arg).exists(rawTainted.contains) &&
                      !edgeCertifiesLvbSkip(e.from, blk, arg)
                  case _ => false
                }
              }
              if (hasTaintedIn && rawTainted.add(pid)) {
                taintChanged = true
              }
            }
            pIdx += 1
          }
        }
        blk.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            val lid = id.id
            val cid = canonId(lid)
            if (!lvbResolvedOutputs.contains(cid) && !inHeapFilterOnlyPtrtointIds.contains(cid)) {
              op match {
                case nir.Op.Copy(v) if canonValId(v).exists(rawTainted.contains) =>
                  if (rawTainted.add(cid)) taintChanged = true
                case nir.Op.Conv(nir.Conv.Bitcast | nir.Conv.Inttoptr | nir.Conv.Ptrtoint, _, v) if canonValId(v).exists(rawTainted.contains) =>
                  if (rawTainted.add(cid)) taintChanged = true
                case _ => ()
              }
            }
          case _ => ()
        }
      }
    }

    var compEncChanged = rawUnresolvedCompressedEncIds.nonEmpty
    while (compEncChanged) {
      compEncChanged = false
      reachableBlocks.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val param = blk.params(pIdx)
            val pid = canonId(param.id.id)
            if (param.ty == nir.Type.Int && !rawUnresolvedCompressedEncIds.contains(pid)) {
              val hasTaintedIn = blk.inEdges.exists { e =>
                e.next match {
                  case nir.Next.Label(_, args) if pIdx < args.size =>
                    val arg = args(pIdx)
                    canonValId(arg).exists(rawUnresolvedCompressedEncIds.contains) &&
                      !edgeCertifiesLvbSkip(e.from, blk, arg)
                  case _ => false
                }
              }
              if (hasTaintedIn && rawUnresolvedCompressedEncIds.add(pid)) {
                compEncChanged = true
              }
            }
            pIdx += 1
          }
        }
        blk.insts.foreach {
          case nir.Inst.Let(id, nir.Op.Copy(v), _) =>
            val cid = canonId(id.id)
            if (canonValId(v).exists(rawUnresolvedCompressedEncIds.contains) &&
                rawUnresolvedCompressedEncIds.add(cid)) {
              compEncChanged = true
            }
          case _ => ()
        }
      }
    }

    // Back-propagate valid LVB reachability across intermediate decode/cast chains
    // (`validLvbInputIds`) so every `rawSourceDesc` must also reach an LVB call.
    var lvbInProp = validLvbInputIds.nonEmpty
    while (lvbInProp) {
      lvbInProp = false
      reachableBlocks.foreach { blk =>
        if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
          var pIdx = 0
          while (pIdx < blk.params.size) {
            val pid = canonId(blk.params(pIdx).id.id)
            if (validLvbInputIds.contains(pid)) {
              blk.inEdges.foreach { e =>
                e.next match {
                  case nir.Next.Label(_, args) if pIdx < args.size =>
                    canonValId(args(pIdx)).foreach { aid =>
                      if (validLvbInputIds.add(aid)) lvbInProp = true
                    }
                  case _ => ()
                }
              }
            }
            pIdx += 1
          }
        }
        blk.insts.foreach {
          case nir.Inst.Let(id, op, _) if validLvbInputIds.contains(canonId(id.id)) =>
            op match {
              case nir.Op.Copy(v) =>
                canonValId(v).foreach(aid => if (validLvbInputIds.add(aid)) lvbInProp = true)
              case nir.Op.Conv(nir.Conv.Bitcast | nir.Conv.Inttoptr | nir.Conv.Ptrtoint, _, v) =>
                canonValId(v).foreach(aid => if (validLvbInputIds.add(aid)) lvbInProp = true)
              case _ => ()
            }
          case _ => ()
        }
      }
    }

    rawSourceDesc.foreach {
      case (srcCid, desc) =>
        if (!validLvbInputIds.contains(srcCid)) {
          fail(defnName, "V2", s"${desc().capitalize} is missing Loaded Value Barrier")
        }
    }

    // Step 4: Reject ANY non-LVB use-site escape of a `rawTainted` value!
    def checkNoRawTaintedVal(v: nir.Val, contextDesc: => String): Unit =
      canonValId(v).foreach { cid =>
        if (rawTainted.contains(cid)) {
          fail(
            defnName,
            "V2",
            s"Pre-LVB raw heap reference %$cid escapes directly via $contextDesc instead of LVB-resolved output"
          )
        }
      }

    def checkNextNoUnresolvedTaint(fromBlk: Block, next: nir.Next): Unit = next match {
      case nir.Next.None               => ()
      case nir.Next.Unwind(exc, inner) =>
        checkNoRawTaintedVal(exc, "unwind value")
        checkNextNoUnresolvedTaint(fromBlk, inner)
      case nir.Next.Case(v, inner) =>
        checkNoRawTaintedVal(v, "switch case")
        checkNextNoUnresolvedTaint(fromBlk, inner)
      case nir.Next.Label(target, args) =>
        // Passing a `rawTainted` arg into `target` is safe ONLY because `target`'s
        // corresponding block parameter either (a) satisfied closed `.forall`
        // `lvbResolvedOutputs` (which verified EVERY incoming edge including this one!)
        // or (b) inherited `rawTainted` itself (so any downstream use in `target` is checked!).
        loweredCfg.blockOption(target) match {
          case Some(tBlk) if args.size <= tBlk.params.size => ()
          case _                                           =>
            args.foreach(a => checkNoRawTaintedVal(a, s"jump to ${target.show}"))
        }
    }

    if (rawTainted.nonEmpty) reachableBlocks.foreach { blk =>
      blk.insts.foreach {
        case nir.Inst.Let(id, op, unwind) =>
          checkNextNoUnresolvedTaint(blk, unwind)
          op match {
            case nir.Op.Copy(_) =>
              () // Taint already propagated to `id`
            case nir.Op.Conv(nir.Conv.Bitcast | nir.Conv.Inttoptr | nir.Conv.Ptrtoint, _, _) =>
              () // Taint already propagated to `id` (or whitelisted in `inHeapFilterOnlyPtrtointIds`)
            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, lhs, nir.Val.Null) =>
              val _ = lhs // Null comparison on rawPtr before LVB is safe
            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, nir.Val.Null, rhs) =>
              val _ = rhs
            case nir.Op.Bin(nir.Bin.Isub, _, lhs, hb)
                if canonValId(hb).exists(heapBaseValIds.contains) &&
                  canonValId(lhs).exists(inHeapFilterOnlyPtrtointIds.contains) =>
              () // Inline `inHeap` range check subtraction
            case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
              val extOpt = externName(callee)
              if (extOpt.exists(PinRefRegExterns.contains) && args.size == 1) {
                () // Aliased register pin
              } else if (extOpt.exists(LoadBarrierExterns.contains) && args.nonEmpty) {
                // `args(0)` is the LVB input being resolved; remaining args (`slotPtr`) MUST NOT be rawTainted!
                args.tail.foreach(a => checkNoRawTaintedVal(a, s"LVB slot argument in ${op.show}"))
              } else {
                args.foreach(a => checkNoRawTaintedVal(a, s"call argument in ${op.show}"))
              }
            case otherOp =>
              val opChecker = new nir.Traverse {
                override def onVal(v: nir.Val): Unit = {
                  checkNoRawTaintedVal(v, otherOp.show)
                  super.onVal(v)
                }
              }
              opChecker.onOp(otherOp)
          }

        case nir.Inst.Ret(v) =>
          checkNoRawTaintedVal(v, "method return")

        case nir.Inst.Throw(v, unwind) =>
          checkNoRawTaintedVal(v, "throw")
          checkNextNoUnresolvedTaint(blk, unwind)

        case nir.Inst.Jump(next) =>
          checkNextNoUnresolvedTaint(blk, next)

        case nir.Inst.If(cond, t, f) =>
          checkNoRawTaintedVal(cond, "branch condition")
          checkNextNoUnresolvedTaint(blk, t)
          checkNextNoUnresolvedTaint(blk, f)

        case nir.Inst.Switch(v, d, cs) =>
          checkNoRawTaintedVal(v, "switch selector")
          checkNextNoUnresolvedTaint(blk, d)
          cs.foreach(c => checkNextNoUnresolvedTaint(blk, c))

        case _ => ()
      }
    }

    // -------------------------------------------------------------------------
    // V2-B: Worklist Fixed-Point Raw-to-Ref (`origInsts`) Verification
    // -------------------------------------------------------------------------
    val origCfg = Graph(origInsts)
    val loweredDefinedIds = mutable.Set.empty[Long]
    reachableBlocks.foreach { blk =>
      blk.params.foreach(p => loweredDefinedIds += p.id.id)
      blk.insts.foreach {
        case nir.Inst.Let(id, _, _) => loweredDefinedIds += id.id
        case _                      => ()
      }
    }
    if (origCfg.all.nonEmpty) {
      val origStackIds = mutable.Set.empty[Long]
      meta.stackAllocatedLambdas.get(defnName).foreach { lm =>
        if (lm.isAllocated) {
          origInsts.foreach {
            case nir.Inst.Let(id, _: nir.Op.Lambda, _) if lm.getOrNull(id) != null =>
              origStackIds += id.id
            case _ => ()
          }
        }
      }
      var origStackChanged = true
      while (origStackChanged) {
        origStackChanged = false
        origCfg.all.foreach { blk =>
          blk.insts.foreach {
            case nir.Inst.Let(id, op, _) =>
              val isSt = op match {
                case _: nir.Op.Stackalloc                                  => true
                case nir.Op.Copy(nir.Val.Local(s, _))                      => origStackIds.contains(s.id)
                case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(s, _)) => origStackIds.contains(s.id)
                case nir.Op.As(_, nir.Val.Local(s, _))                     => origStackIds.contains(s.id)
                case nir.Op.Field(nir.Val.Local(s, _), _)                  => origStackIds.contains(s.id)
                case nir.Op.Elem(_, nir.Val.Local(s, _), _)                => origStackIds.contains(s.id)
                case _                                                     => false
              }
              if (isSt && origStackIds.add(id.id)) origStackChanged = true
            case _ => ()
          }
        }
      }

      // Compute `origLiveIds` backwards from non-eliminable roots so copy-folded
      // `Bitcast(Ptr -> RefKind)` conversions cannot bypass V2-B via DCE folding.
      val origLiveIds = mutable.Set.empty[Long]
      val origDefMap = mutable.LongMap.empty[nir.Op]
      origCfg.all.foreach { blk =>
        var deadAfterNothing = false
        blk.insts.foreach {
          case nir.Inst.Let(id, op, unwind) if !deadAfterNothing =>
            origDefMap(id.id) = op
            val isSideEffectRoot = (unwind != nir.Next.None) || (op match {
              case _: nir.Op.Fieldstore | _: nir.Op.Arraystore | _: nir.Op.Store | _: nir.Op.Varstore | _: nir.Op.Call | _: nir.Op.AtomicLoad |
                  _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate | _: nir.Op.CmpXchg | _: nir.Op.AtomicFence =>
                true
              case nir.Op.Method(v, _) if v.ty == nir.Type.Null =>
                deadAfterNothing = true
                true
              case _ =>
                false
            })
            if (isSideEffectRoot) {
              val tv = new nir.Traverse {
                override def onVal(v: nir.Val): Unit = v match {
                  case nir.Val.Local(lid, _) => origLiveIds += lid.id
                  case _                     => super.onVal(v)
                }
              }
              tv.onOp(op)
              tv.onNext(unwind)
            }
            if (op.resty == nir.Type.Nothing) deadAfterNothing = true
          case cf: nir.Inst.Cf if !deadAfterNothing =>
            val tv = new nir.Traverse {
              override def onVal(v: nir.Val): Unit = v match {
                case nir.Val.Local(lid, _) => origLiveIds += lid.id
                case _                     => super.onVal(v)
              }
            }
            tv.onInst(cf)
          case _ => ()
        }
      }
      var liveProp = true
      while (liveProp) {
        liveProp = false
        origCfg.all.foreach { blk =>
          if (blk.params.nonEmpty && blk.inEdges.nonEmpty) {
            var pIdx = 0
            while (pIdx < blk.params.size) {
              if (origLiveIds.contains(blk.params(pIdx).id.id)) {
                blk.inEdges.foreach { e =>
                  e.next match {
                    case nir.Next.Label(_, args) if pIdx < args.size =>
                      args(pIdx) match {
                        case nir.Val.Local(aid, _) if origLiveIds.add(aid.id) => liveProp = true
                        case _                                                => ()
                      }
                    case _ => ()
                  }
                }
              }
              pIdx += 1
            }
          }
          blk.insts.foreach {
            case nir.Inst.Let(id, op, _) if origLiveIds.contains(id.id) =>
              val tv = new nir.Traverse {
                override def onVal(v: nir.Val): Unit = v match {
                  case nir.Val.Local(lid, _) =>
                    if (origLiveIds.add(lid.id)) liveProp = true
                  case _ => super.onVal(v)
                }
              }
              tv.onOp(op)
            case _ => ()
          }
        }
      }

      val origLabelPos = mutable.LongMap.empty[Int]
      var opos = 0
      origInsts.foreach {
        case nir.Inst.Label(id, _) =>
          origLabelPos(id.id) = opos
          opos += 1
        case _ => ()
      }
      val hasYieldPoints = Lower.shouldGenerateGCYieldPoints(defn)

      // Monotone Greatest-Fixed-Point worklist for `origInSafePtrs` / `origOutSafePtrs`
      val origInSafePtrs = mutable.Map.empty[Block, Set[Long]]
      val origOutSafePtrs = mutable.Map.empty[Block, Set[Long]]

      def computeOrigInSafe(blk: Block): Set[Long] = {
        if (blk.isEntry || blk.inEdges.isEmpty) return Set.empty
        var hasUnwind = false
        val visited = mutable.ArrayBuffer.empty[Set[Long]]
        blk.inEdges.foreach { e =>
          if (loweredCfg.blockOption(e.from.id).isDefined) {
            if (e.next.isInstanceOf[nir.Next.Unwind]) hasUnwind = true
            else origOutSafePtrs.get(e.from).foreach(visited += _)
          }
        }
        if (hasUnwind || visited.isEmpty) Set.empty
        else {
          var acc = visited.head
          var i = 1
          while (i < visited.size && acc.nonEmpty) {
            acc = acc.intersect(visited(i))
            i += 1
          }
          acc
        }
      }

      def transferOrigSafe(blk: Block, inSafe: Set[Long]): Set[Long] = {
        val safePtrs = mutable.Set.empty[Long] ++= inSafe
        var deadAfterNothing = false
        val bPos = origLabelPos.getOrElse(blk.id.id, -1)
        blk.insts.foreach {
          case nir.Inst.Let(id, op, _) if !deadAfterNothing =>
            op match {
              case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, v) if isHelixReferenceType(v.ty) =>
                safePtrs += id.id
              case nir.Op.Copy(nir.Val.Local(s, _)) =>
                if (safePtrs.contains(s.id)) safePtrs += id.id
              case _: nir.Op.Classalloc | _: nir.Op.Arrayalloc =>
                safePtrs.clear()
              case nir.Op.Call(callTy, nir.Val.Global(callee, _), args) =>
                val (allocSatb, _) = HelixLoweringAnalysis.allocCallFreshness(callee, args)
                if (allocSatb || progAnalysis.freshSatbFreeReturnMethods.contains(callee) || !progAnalysis.isSafepointFreeCallee(callee)) {
                  safePtrs.clear()
                }
                if (callTy.ret == nir.Type.Ptr) {
                  val isResolvedRet =
                    allocSatb ||
                      progAnalysis.freshSatbFreeReturnMethods.contains(callee) ||
                      (callee match {
                        case nir.Global.Member(_, sig) => sig == Lower.ObjectRttiName.sig
                        case _                         => false
                      }) ||
                      externName(callee).exists { nm =>
                        nm == "scalanative_GC_helix_alloc_immortal" ||
                        nm == "scalanative_GC_helix_alloc_pinned" ||
                        nm == "scalanative_GC_helix_alloc_blob_array" ||
                        nm == GCHelixWeakRefGetName ||
                        RawAtomicLoadOrExchangeExterns.contains(nm) ||
                        HelixResolvedAtomicRefLoadExterns.contains(nm)
                      }
                  if (isResolvedRet) safePtrs += id.id
                }
              case _: nir.Op.Call =>
                safePtrs.clear()
              case nir.Op.AtomicLoad(nir.Type.Ptr, ptr, _) =>
                val isStackOrModule = ptr match {
                  case nir.Val.Local(s, _)  => origStackIds.contains(s.id)
                  case nir.Val.Global(g, _) => expectedModuleSlotOpt.contains(g)
                  case _                    => false
                }
                if (!isStackOrModule) safePtrs += id.id
              case nir.Op.AtomicUpdate(_, nir.Type.Ptr, ptr, _, _) =>
                val isStackOrModule = ptr match {
                  case nir.Val.Local(s, _)  => origStackIds.contains(s.id)
                  case nir.Val.Global(g, _) => expectedModuleSlotOpt.contains(g)
                  case _                    => false
                }
                if (!isStackOrModule) safePtrs += id.id
              case isOrAs @ (_: nir.Op.Is | _: nir.Op.As) =>
                if (!HelixLoweringAnalysis.isSafepointFreeIsOrAs(isOrAs)) {
                  safePtrs.clear()
                }
              case nir.Op.Module(mName) =>
                val isConstMod = meta.analysis.infos.get(mName).exists {
                  case c: Class => c.isConstantModule
                  case _        => false
                }
                if (!isConstMod) safePtrs.clear()
              case _: nir.Op.Lambda =>
                if (!origStackIds.contains(id.id)) safePtrs.clear()
              case nir.Op.Method(v, _) if v.ty == nir.Type.Null =>
                deadAfterNothing = true
                safePtrs.clear()
              case _ => ()
            }
            if (op.resty == nir.Type.Nothing) {
              deadAfterNothing = true
              safePtrs.clear()
            }
          case nir.Inst.Jump(nir.Next.Label(target, _)) if !deadAfterNothing =>
            if (hasYieldPoints && origLabelPos.getOrElse(target.id, -1) <= bPos) {
              safePtrs.clear()
            }
          case _ => ()
        }
        safePtrs.toSet
      }

      val origWl = mutable.Queue.empty[Block]
      val inOrigWl = mutable.Set.empty[Block]
      // `Lower` (`Lower.scala:368,602-623`) emits every original block label
      // verbatim with its original `blk.id`, and `UseDef.eliminateDeadCode`
      // preserves every reachable block label unchanged; only blocks that became
      // provably unreachable during lowering (e.g., dead unwind handlers of
      // non-nullable `Fieldload`/`Unbox`) are absent from `loweredCfg`.
      origCfg.all.foreach { b =>
        if (loweredCfg.blockOption(b.id).isDefined) {
          origWl.enqueue(b)
          inOrigWl += b
        }
      }
      while (origWl.nonEmpty) {
        val blk = origWl.dequeue()
        inOrigWl -= blk
        val nIn = computeOrigInSafe(blk)
        origInSafePtrs(blk) = nIn
        val nOut = transferOrigSafe(blk, nIn)
        if (!origOutSafePtrs.get(blk).contains(nOut)) {
          origOutSafePtrs(blk) = nOut
          blk.outEdges.foreach { e =>
            if (loweredCfg.blockOption(e.to.id).isDefined && inOrigWl.add(e.to)) {
              origWl.enqueue(e.to)
            }
          }
        }
      }

      // Post-convergence V2-B check over `origCfg` blocks surviving into `loweredCfg`
      origCfg.all.foreach { blk =>
        if (loweredCfg.blockOption(blk.id).isDefined) {
          val safePtrs = mutable.Set.empty[Long] ++= origInSafePtrs.getOrElse(blk, Set.empty)
          var deadAfterNothing = false
          blk.insts.foreach {
            case nir.Inst.Let(id, op, _) if !deadAfterNothing =>
              op match {
                case nir.Op.Conv(
                      conv @ (nir.Conv.Bitcast | nir.Conv.Inttoptr),
                      toty,
                      origVal
                    ) if isHelixReferenceType(toty) && !isHelixReferenceType(origVal.ty) =>
                  val elidable =
                    isHelixConstantNonHeap(origVal) ||
                      progAnalysis.isImmortalOrOffHeapType(toty) ||
                      (origVal match {
                        case nir.Val.Local(s, _) =>
                          origStackIds.contains(s.id) ||
                            (conv == nir.Conv.Bitcast && safePtrs.contains(s.id))
                        case _ => false
                      })
                  if (!elidable) {
                    if (loweredDefinedIds.contains(id.id)) {
                      // Strict V2-B: `id` itself MUST be bound to an LVB-resolved output!
                      if (!lvbResolvedOutputs.contains(canonId(id.id))) {
                        fail(
                          defnName,
                          "V2",
                          s"Raw-to-reference conversion %${id.id} (${op.show}) is not bound to an LVB-resolved output"
                        )
                      }
                    } else if (origLiveIds.contains(id.id)) {
                      // `Let(id, Op.Copy(resolved))` was copy-folded by DCE: `origVal`
                      // must have entered a valid LVB call!
                      val enteredLvb = origVal match {
                        case nir.Val.Local(s, _) if loweredDefinedIds.contains(s.id) =>
                          validLvbInputIds.contains(canonId(s.id))
                        case _ =>
                          false
                      }
                      if (!enteredLvb) {
                        fail(
                          defnName,
                          "V2",
                          s"Copy-folded raw-to-reference conversion %${id.id} (${op.show}) is missing Loaded Value Barrier"
                        )
                      }
                    }
                  }

                case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, v) if isHelixReferenceType(v.ty) =>
                  safePtrs += id.id
                case nir.Op.Copy(nir.Val.Local(s, _)) =>
                  if (safePtrs.contains(s.id)) safePtrs += id.id
                case _: nir.Op.Classalloc | _: nir.Op.Arrayalloc =>
                  safePtrs.clear()
                case nir.Op.Call(callTy, nir.Val.Global(callee, _), args) =>
                  val (allocSatb, _) = HelixLoweringAnalysis.allocCallFreshness(callee, args)
                  if (allocSatb || progAnalysis.freshSatbFreeReturnMethods.contains(callee) || !progAnalysis.isSafepointFreeCallee(callee)) {
                    safePtrs.clear()
                  }
                  if (callTy.ret == nir.Type.Ptr) {
                    val isResolvedRet =
                      allocSatb ||
                        progAnalysis.freshSatbFreeReturnMethods.contains(callee) ||
                        (callee match {
                          case nir.Global.Member(_, sig) => sig == Lower.ObjectRttiName.sig
                          case _                         => false
                        }) ||
                        externName(callee).exists { nm =>
                          nm == "scalanative_GC_helix_alloc_immortal" ||
                          nm == "scalanative_GC_helix_alloc_pinned" ||
                          nm == "scalanative_GC_helix_alloc_blob_array" ||
                          nm == GCHelixWeakRefGetName ||
                          RawAtomicLoadOrExchangeExterns.contains(nm) ||
                          HelixResolvedAtomicRefLoadExterns.contains(nm)
                        }
                    if (isResolvedRet) safePtrs += id.id
                  }
                case _: nir.Op.Call =>
                  safePtrs.clear()
                case nir.Op.AtomicLoad(nir.Type.Ptr, ptr, _) =>
                  val isStackOrModule = ptr match {
                    case nir.Val.Local(s, _)  => origStackIds.contains(s.id)
                    case nir.Val.Global(g, _) => expectedModuleSlotOpt.contains(g)
                    case _                    => false
                  }
                  if (!isStackOrModule) safePtrs += id.id
                case nir.Op.AtomicUpdate(_, nir.Type.Ptr, ptr, _, _) =>
                  val isStackOrModule = ptr match {
                    case nir.Val.Local(s, _)  => origStackIds.contains(s.id)
                    case nir.Val.Global(g, _) => expectedModuleSlotOpt.contains(g)
                    case _                    => false
                  }
                  if (!isStackOrModule) safePtrs += id.id
                case isOrAs @ (_: nir.Op.Is | _: nir.Op.As) =>
                  if (!HelixLoweringAnalysis.isSafepointFreeIsOrAs(isOrAs)) {
                    safePtrs.clear()
                  }
                case nir.Op.Module(mName) =>
                  val isConstMod = meta.analysis.infos.get(mName).exists {
                    case c: Class => c.isConstantModule
                    case _        => false
                  }
                  if (!isConstMod) safePtrs.clear()
                case _: nir.Op.Lambda =>
                  if (!origStackIds.contains(id.id)) safePtrs.clear()
                case nir.Op.Method(v, _) if v.ty == nir.Type.Null =>
                  deadAfterNothing = true
                  safePtrs.clear()
                case _ => ()
              }
              if (op.resty == nir.Type.Nothing) {
                deadAfterNothing = true
                safePtrs.clear()
              }
            case _ => ()
          }
        }
      }
    }

    // -------------------------------------------------------------------------
    // Post-Convergence V3, V4, V5 & V6 Block Assertion Pass
    // -------------------------------------------------------------------------
    @scala.annotation.tailrec
    def declaredRetType(sig: nir.Sig, fallback: nir.Type): nir.Type =
      sig.unmangled match {
        case nir.Sig.Method(_, types, _) if types.nonEmpty => types.last
        case nir.Sig.Duplicate(of, _)                      => declaredRetType(of, fallback)
        case _                                             => fallback
      }

    val nir.Type.Function(_, defnRetTy) = defn.ty
    val sigRetTy = declaredRetType(defnName.sig, defnRetTy)
    val retErasedAtBoundary =
      !isBoxedPtrType(defnRetTy) ||
        (!isBoxedPtrType(sigRetTy) &&
        !progAnalysis.isNonEscapingBoxedPtrRetMethod(defnName))

    // Collect `allGuardedRegisteredBoxCanonIds` from guarded `regL` blocks in `loweredCfg`
    val guardedRegBlockExpectedBox = mutable.Map.empty[nir.Local, Set[Long]]
    reachableBlocks.foreach { blk =>
      blk.insts.lastOption.foreach {
        case nir.Inst.If(nir.Val.Local(cond, _), nir.Next.Label(thenLbl, _), nir.Next.Label(elseLbl, _)) if thenLbl != elseLbl =>
          defOps.get(canonId(cond.id)) match {
            case Some(nir.Op.Comp(nir.Comp.Ult, _, offVal, szVal)) if canonValId(szVal).exists(heapSizeValIds.contains) =>
              extractHeapOffsetTarget(offVal).foreach {
                case (_, ptrArg) =>
                  canonValId(ptrArg).flatMap(defOps.get) match {
                    case Some(nir.Op.Load(nir.Type.Ptr, fieldPtr, _, _, _)) =>
                      canonValId(fieldPtr).flatMap(defOps.get) match {
                        case Some(nir.Op.Elem(_, boxPtr, _)) =>
                          canonValId(boxPtr).foreach { boxCid =>
                            val prev = guardedRegBlockExpectedBox.getOrElse(thenLbl, Set.empty)
                            guardedRegBlockExpectedBox(thenLbl) = prev + boxCid
                          }
                        case _ => ()
                      }
                    case _ => ()
                  }
              }
            case _ => ()
          }
        case _ => ()
      }
    }

    var actualGuardedRegisters = 0
    reachableBlocks.foreach { blk =>
      val expectedSetOpt = guardedRegBlockExpectedBox.get(blk.id)
      blk.insts.foreach {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(callee, _), Seq(regArg)), _) if externName(callee).contains(RegisterRawPtrOwnerExternName) =>
          canonValId(regArg).foreach { regCid =>
            if (expectedSetOpt.exists(_.contains(regCid))) {
              actualGuardedRegisters += 1
              allGuardedRegisteredBoxCanonIds += regCid
            }
          }
        case _ => ()
      }
    }

    val lowLabelPos = mutable.LongMap.empty[Int]
    var lpos = 0
    reachableBlocks.foreach { b =>
      lowLabelPos(b.id.id) = lpos
      lpos += 1
    }

    reachableBlocks.foreach { blk =>
      val inSt = inFlowMap.getOrElse(blk, emptyFlowState)
      val curFreshSatb = mutable.Set.empty[Long] ++= inSt.freshSatbFree
      val curFreshYoung = mutable.Set.empty[Long] ++= inSt.freshYoung
      var curCtorThisState = inSt.ctorThisState
      val curFreshUnescaped = mutable.Map.empty[Long, Set[Seq[Long]]] ++= inSt.freshUnescaped
      val curSatbGuarded = mutable.Set.empty[(Long, Seq[Long])] ++= inSt.satbGuarded
      var curMustNotMarking = inSt.mustNotMarking
      var curMustNotEvac = inSt.mustNotEvac
      val curLiveCardTableLoads = mutable.Set.empty[Long] ++= inSt.liveCardTableLoads
      val curRegBoxes = mutable.Set.empty[Long] ++= inSt.registeredBoxedPtrs
      val curPendingCards = mutable.Map.empty[(Long, Seq[Long]), Boolean] ++= inSt.pendingCards

      def checkNoPendingCardsBefore(boundaryDesc: => String): Unit =
        if (curPendingCards.nonEmpty) {
          val (_, wasFresh) = curPendingCards.head
          fail(
            defnName,
            if (wasFresh) "V6" else "V4",
            s"Missing post-write generational card mark before $boundaryDesc"
          )
        }

      def checkBoxedPtrRegistered(v: nir.Val, escapeDesc: => String): Unit =
        if (isBoxedPtrVal(v)) {
          canonValId(v).foreach { cid =>
            if (!curRegBoxes.contains(cid)) {
              fail(
                defnName,
                "V5",
                s"Escaping BoxedPtr %$cid at $escapeDesc is not Must-dominated by a heapSize-guarded scalanative_GC_helix_register_raw_ptr_owner check"
              )
            }
          }
        }

      // The failure block of a cast takes the object only to load its class,
      // for the name in the exception. Nothing keeps the object there unless
      // that parameter (or a pointer/integer derived from it without loading)
      // is handed on to throwClassCast itself.
      def isClassCastDiscardedParam(block: Block, param: nir.Val.Local): Boolean = {
        val tainted = mutable.Set(canonId(param.id.id))
        def isTainted(v: nir.Val): Boolean = canonValId(v).exists(tainted.contains)
        var throws = false
        block.insts.forall {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(Lower.throwClassCast, _), args), _) =>
            throws = true
            !args.exists(isTainted)
          case nir.Inst.Let(id, nir.Op.Copy(v), _) =>
            if (isTainted(v)) tainted += canonId(id.id)
            true
          case nir.Inst.Let(id, nir.Op.Conv(_, _, v), _) =>
            if (isTainted(v)) tainted += canonId(id.id)
            true
          case nir.Inst.Let(id, nir.Op.Elem(_, ptr, idxs), _) =>
            if (isTainted(ptr) || idxs.exists(isTainted)) tainted += canonId(id.id)
            true
          case nir.Inst.Let(id, nir.Op.Bin(_, _, l, r), _) =>
            if (isTainted(l) || isTainted(r)) tainted += canonId(id.id)
            true
          case nir.Inst.Let(_, _: nir.Op.Load, _) =>
            true
          case cf => cf.isInstanceOf[nir.Inst.Unreachable]
        } && throws
      }

      def checkNextBoxedPtrEscapes(next: nir.Next): Unit = next match {
        case nir.Next.Unwind(_, inner)                     => checkNextBoxedPtrEscapes(inner)
        case nir.Next.Case(_, inner)                       => checkNextBoxedPtrEscapes(inner)
        case nir.Next.Label(target, args) if args.nonEmpty =>
          loweredCfg.blockOption(target).foreach { tBlk =>
            args.zip(tBlk.params).foreach {
              case (arg, param)
                  if isBoxedPtrVal(arg) && !isBoxedPtrType(param.ty) &&
                    !isClassCastDiscardedParam(tBlk, param) =>
                checkBoxedPtrRegistered(arg, s"type-erasing jump to ${target.show}")
              case _ => ()
            }
          }
        case _ => ()
      }

      blk.insts.foreach {
        case nir.Inst.Let(id, op, unwind) =>
          val cid = canonId(id.id)
          if (unwind != nir.Next.None) {
            checkNextBoxedPtrEscapes(unwind)
          }
          op match {
            case nir.Op.Call(callTy, nir.Val.Global(callee, _), args) =>
              val extOpt = externName(callee)
              if (extOpt.contains(CardFastExternName) && args.nonEmpty) {
                curPendingCards.remove(slotIdentityKey(args.head))
              } else if (extOpt.exists(SatbBarrierExterns.contains) && args.nonEmpty) {
                if (unwind != nir.Next.None) {
                  checkNoPendingCardsBefore(s"unwinding call ${callee.show}")
                }
                curSatbGuarded += slotIdentityKey(args.head)
              } else if (extOpt.contains(RegisterRawPtrOwnerExternName) && args.nonEmpty) {
                canonValId(args.head).foreach(curRegBoxes += _)
                args.foreach(killUnescapedVal(curFreshUnescaped, _))
                if (curCtorThisState > 0 && args.exists(isCtorThisOrDerived)) {
                  curCtorThisState = 0
                }
              } else if (extOpt.exists(RawAtomicStoreOrExchangeExterns.contains) && args.size >= 2) {
                if (unwind != nir.Next.None) {
                  checkNoPendingCardsBefore(s"unwinding atomic call ${callee.show}")
                }
                val slotPtr = args(0)
                val storeVal = args(1)
                killUnescapedVal(curFreshUnescaped, slotPtr)
                killUnescapedVal(curFreshUnescaped, storeVal)
                checkBoxedPtrRegistered(storeVal, s"atomic store/exchange ${callee.show}")
                if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshSatb = baseOpt.exists(everFreshSatbAllocated.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshSatb && !curMustNotMarking) {
                    if (!curSatbGuarded.remove(sKey)) {
                      fail(
                        defnName,
                        if (wasEverFreshSatb) "V6" else "V3",
                        s"Atomic pointer store/exchange %${id.id} (${callee.show}) is missing pre-write Yuasa-SATB barrier"
                      )
                    }
                  }
                  if (!isFreshYoung && !isHelixConstantNonHeap(storeVal)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
                if (curCtorThisState > 0) {
                  if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                  else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                    curCtorThisState = 1
                  }
                }
              } else if (extOpt.contains("scalanative_GC_helix_store_ref_compressed_cold") && args.size >= 2) {
                val slotPtr = args(0)
                val storeVal = args(1)
                if (unwind != nir.Next.None) {
                  checkNoPendingCardsBefore(s"unwinding call ${callee.show}")
                }
                val origStoredVal = unwrapEncodeSource(storeVal)
                if (isBoxedPtrVal(origStoredVal)) {
                  checkBoxedPtrRegistered(origStoredVal, s"call ${callee.show}")
                }
                if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  baseOpt.foreach { bId =>
                    curFreshUnescaped.get(bId).foreach { written =>
                      if (isAllConstElemPath(slotPtr)) {
                        curFreshUnescaped(bId) = written + sKey._2
                      } else {
                        curFreshUnescaped.remove(bId)
                      }
                    }
                  }
                }
                killUnescapedVal(curFreshUnescaped, storeVal)
                if (curCtorThisState > 0) {
                  if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                  else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                    curCtorThisState = 1
                  }
                }
              } else {
                if (extOpt.exists(nm =>
                      PinRefRegExterns.contains(nm) ||
                        nm == "scalanative_GC_helix_load_ref_compressed_cold" ||
                        nm.startsWith("llvm.prefetch")
                    ) ||
                    nonEscapingBarrierAddrIds.contains(id.id)) {
                  ()
                } else if (extOpt.exists(LoadBarrierExterns.contains)) {
                  args.headOption.foreach(killUnescapedVal(curFreshUnescaped, _))
                } else {
                  args.foreach(killUnescapedVal(curFreshUnescaped, _))
                }
                if (extOpt.contains("scalanative_GC_helix_atomic_store_ref") && args.size >= 2) {
                  val origStoredVal = unwrapEncodeSource(args(1))
                  if (isBoxedPtrVal(origStoredVal)) {
                    checkBoxedPtrRegistered(origStoredVal, s"call ${callee.show}")
                  }
                }
                if (!extOpt.exists(SafepointFreeHelixExterns.contains)) {
                  val pIt = callTy.args.iterator
                  args.foreach { arg =>
                    val expTy = if (pIt.hasNext) pIt.next() else nir.Type.Vararg
                    if (isBoxedPtrVal(arg) && !isBoxedPtrType(expTy)) {
                      checkBoxedPtrRegistered(arg, s"call ${callee.show}")
                    }
                  }
                }
                if (unwind != nir.Next.None) {
                  checkNoPendingCardsBefore(s"unwinding call ${callee.show}")
                }
                val (allocSatb, allocYoung) = loweredAllocFreshness(callee, args)
                if (allocSatb) {
                  checkNoPendingCardsBefore(s"allocation call ${callee.show}")
                  curFreshSatb.clear()
                  curFreshYoung.clear()
                  curCtorThisState = 0
                  curSatbGuarded.clear()
                  curLiveCardTableLoads.clear()
                  curMustNotMarking = false
                  curMustNotEvac = false
                  curFreshSatb += cid
                  if (allocYoung) curFreshYoung += cid
                  if (isZeroInitDirectAlloc(callee)) {
                    curFreshUnescaped(cid) = Set.empty
                  }
                } else if (!isLoweredCallSafepointFree(callee)) {
                  checkNoPendingCardsBefore(s"safepoint-capable call ${callee.show}")
                  curFreshSatb.clear()
                  curFreshYoung.clear()
                  val isPrologueSp =
                    extOpt.exists(PrologueSafepointExterns.contains) &&
                      !args.exists(isCtorThisOrDerived)
                  if (!(isPrologueSp && curCtorThisState == 2)) {
                    curCtorThisState = 0
                  }
                  curSatbGuarded.clear()
                  curLiveCardTableLoads.clear()
                  curMustNotMarking = false
                  curMustNotEvac = false
                } else if (curCtorThisState > 0) {
                  val escapesThis =
                    if (extOpt.exists(nm =>
                          PinRefRegExterns.contains(nm) ||
                            nm == "scalanative_GC_helix_load_ref_compressed_cold"
                        )) false
                    else if (extOpt.exists(LoadBarrierExterns.contains))
                      args.headOption.exists(isCtorThisOrDerived)
                    else args.exists(isCtorThisOrDerived)
                  if (escapesThis) curCtorThisState = 0
                }
              }

            case nir.Op.Call(callTy, ptr, args) =>
              killUnescapedVal(curFreshUnescaped, ptr)
              args.foreach(killUnescapedVal(curFreshUnescaped, _))
              val pIt = callTy.args.iterator
              args.foreach { arg =>
                val expTy = if (pIt.hasNext) pIt.next() else nir.Type.Vararg
                if (isBoxedPtrVal(arg) && !isBoxedPtrType(expTy)) {
                  checkBoxedPtrRegistered(arg, "indirect call")
                }
              }
              checkNoPendingCardsBefore("indirect call")
              curFreshSatb.clear()
              curFreshYoung.clear()
              curCtorThisState = 0
              curSatbGuarded.clear()
              curLiveCardTableLoads.clear()
              curMustNotMarking = false
              curMustNotEvac = false

            case _: nir.Op.Load =>
              loadedStateFieldIdx.get(id.id).foreach {
                case idx
                    if idx == GCHelixStateCardTableIdx.value ||
                      idx == GCHelixStateCardTableBiasIdx.value =>
                  curLiveCardTableLoads += cid
                case _ => ()
              }

            case nir.Op.Insert(_, v, _) =>
              killUnescapedVal(curFreshUnescaped, v)
              if (isBoxedPtrVal(v)) {
                checkBoxedPtrRegistered(v, s"aggregate insert %${id.id}")
              }
              if (curCtorThisState > 0 && isCtorThisOrDerived(v)) {
                curCtorThisState = 0
              }

            case nir.Op.Conv(nir.Conv.Ptrtoint, toty, v) =>
              if (!nonEscapingBarrierAddrIds.contains(id.id)) {
                killUnescapedVal(curFreshUnescaped, v)
              }
              if (isBoxedPtrVal(v) && !isBoxedPtrType(toty)) {
                checkBoxedPtrRegistered(v, s"Ptrtoint conversion %${id.id}")
              }
              if (curCtorThisState > 0 && canonValId(v) == ctorFreshThisCidOpt) {
                curCtorThisState = 0
              }

            case nir.Op.Store(storeTy, slotPtr, storeVal, memOrder, access, _) =>
              helixTlabBumpStartId(slotPtr, storeVal) match {
                case Some(startCid)
                    if storeTy == nir.Type.Ptr &&
                      memOrder.contains(nir.MemoryOrder.Monotonic) =>
                  curFreshSatb += startCid
                  curFreshYoung += startCid
                  curFreshUnescaped(startCid) = Set.empty
                case _ =>
                  if (!isStackVal(slotPtr)) {
                    if (isBoxedPtrVal(storeVal)) {
                      checkBoxedPtrRegistered(storeVal, s"heap store %${id.id}")
                    } else if (meta.usesCompressedRefs && storeTy == nir.Type.Int) {
                      canonValId(storeVal).flatMap(encodedOrigSources.get).foreach { srcs =>
                        srcs.foreach { origSrc =>
                          if (isBoxedPtrVal(origSrc)) {
                            checkBoxedPtrRegistered(origSrc, s"compressed heap store %${id.id}")
                          }
                        }
                      }
                    }
                  }
                  if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                    isCardTableByteStore(storeTy, slotPtr, storeVal, memOrder) match {
                      case Some((cardBaseCid, markedSlotKey)) =>
                        if (!curLiveCardTableLoads.contains(cardBaseCid)) {
                          fail(
                            defnName,
                            "V4",
                            s"Card-table byte store at %${id.id} uses stale cardTable/cardTableBias %$cardBaseCid across a GC safepoint"
                          )
                        }
                        curPendingCards.remove(markedSlotKey)
                      case None =>
                        val isNonAtomicCardWrite =
                          storeTy == nir.Type.Byte && storeVal == nir.Val.Byte(1) &&
                            memOrder.isEmpty &&
                            canonValId(slotPtr).flatMap(defOps.get).exists {
                              case nir.Op.Elem(nir.Type.Byte, basePtr, _) =>
                                canonValId(basePtr).exists(cardTablePtrIds.contains)
                              case _ => false
                            }
                        if (isNonAtomicCardWrite) {
                          fail(
                            defnName,
                            "V4",
                            s"Card-table byte store at %${id.id} must use atomic Monotonic ordering"
                          )
                        }
                        val (isTracked, isPtrtointStore) =
                          isGcTrackedHeapRefStore(storeTy, slotPtr, storeVal, access)
                        if (isTracked) {
                          if (meta.usesCompressedRefs && storeTy == nir.Type.Int &&
                              canonValId(storeVal).exists(rawUnresolvedCompressedEncIds.contains)) {
                            fail(
                              defnName,
                              "V2",
                              s"Compressed heap reference store %${id.id} (${op.show}) copies un-LVB-resolved compressed encoding outside evacActive == 0 guard"
                            )
                          }
                          val requireAtomicStore =
                            !(storeTy == nir.Type.Ptr &&
                              access == nir.MemoryAccess.Raw &&
                              !isPtrtointStore)
                          if (requireAtomicStore && memOrder.isEmpty) {
                            fail(
                              defnName,
                              "V4",
                              s"Heap reference/Ptrtoint store %${id.id} (${op.show}) must carry an atomic MemoryOrder to prevent torn pointer words"
                            )
                          }
                          val sKey = slotIdentityKey(slotPtr)
                          val baseOpt = baseObjIdOfSlot(slotPtr)
                          val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                          val isCtorFreshThis =
                            curCtorThisState > 0 && isCtorFreshThisFieldSlot(slotPtr, access)
                          val isUnescapedNullSlot = baseOpt.exists { bId =>
                            curFreshUnescaped.get(bId).exists { written =>
                              isAllConstElemPath(slotPtr) && !written.contains(sKey._2)
                            }
                          }
                          val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                          val wasEverFreshSatb = baseOpt.exists(everFreshSatbAllocated.contains)
                          val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)

                          if (!isFreshSatb && !isCtorFreshThis && !isUnescapedNullSlot && !curMustNotMarking) {
                            if (!curSatbGuarded.remove(sKey)) {
                              fail(
                                defnName,
                                if (wasEverFreshSatb) "V6" else "V3",
                                if (wasEverFreshSatb)
                                  s"Post-safepoint store %${id.id} into formerly fresh allocation is missing pre-write SATB barrier"
                                else
                                  s"Non-fresh heap reference store %${id.id} (${op.show}) is missing pre-write Yuasa-SATB barrier"
                              )
                            }
                          }

                          if (!isFreshYoung &&
                              !isNonHeapOrImmortalStoredVal(storeTy, storeVal, isPtrtointStore)) {
                            curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                          }
                          baseOpt.foreach { bId =>
                            curFreshUnescaped.get(bId).foreach { written =>
                              if (isAllConstElemPath(slotPtr)) {
                                curFreshUnescaped(bId) = written + sKey._2
                              } else {
                                curFreshUnescaped.remove(bId)
                              }
                            }
                          }
                        } else if (!isAllConstElemPath(slotPtr) &&
                            !baseObjIdOfSlot(slotPtr).exists(bId => canonValId(slotPtr).contains(bId))) {
                          baseObjIdOfSlot(slotPtr).foreach(curFreshUnescaped.remove)
                        }
                    }
                  }
                  killUnescapedVal(curFreshUnescaped, storeVal)
                  if (curCtorThisState > 0) {
                    if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                    else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                      curCtorThisState = 1
                    }
                  }
              }

            case nir.Op.AtomicStore(storeTy, slotPtr, storeVal, _) =>
              killUnescapedVal(curFreshUnescaped, slotPtr)
              killUnescapedVal(curFreshUnescaped, storeVal)
              if (!isStackVal(slotPtr) && isBoxedPtrVal(storeVal)) {
                checkBoxedPtrRegistered(storeVal, s"atomic heap store %${id.id}")
              }
              if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                val (isTracked, isPtrtointStore) =
                  isGcTrackedHeapRefStore(storeTy, slotPtr, storeVal, nir.MemoryAccess.Raw)
                if (isTracked) {
                  if (meta.usesCompressedRefs && storeTy == nir.Type.Int &&
                      canonValId(storeVal).exists(rawUnresolvedCompressedEncIds.contains)) {
                    fail(
                      defnName,
                      "V2",
                      s"Compressed atomic heap reference store %${id.id} (${op.show}) copies un-LVB-resolved compressed encoding outside evacActive == 0 guard"
                    )
                  }
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshSatb = baseOpt.exists(everFreshSatbAllocated.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshSatb && !curMustNotMarking) {
                    if (!curSatbGuarded.remove(sKey)) {
                      fail(
                        defnName,
                        if (wasEverFreshSatb) "V6" else "V3",
                        if (wasEverFreshSatb)
                          s"Post-safepoint atomic store %${id.id} into formerly fresh allocation is missing pre-write SATB barrier"
                        else
                          s"Non-fresh atomic heap reference store %${id.id} (${op.show}) is missing pre-write Yuasa-SATB barrier"
                      )
                    }
                  }
                  if (!isFreshYoung &&
                      !isNonHeapOrImmortalStoredVal(storeTy, storeVal, isPtrtointStore)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
              }
              if (curCtorThisState > 0) {
                if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                  curCtorThisState = 1
                }
              }

            case nir.Op.AtomicUpdate(_, storeTy, slotPtr, storeVal, _) =>
              killUnescapedVal(curFreshUnescaped, slotPtr)
              killUnescapedVal(curFreshUnescaped, storeVal)
              if (!isStackVal(slotPtr) && isBoxedPtrVal(storeVal)) {
                checkBoxedPtrRegistered(storeVal, s"atomic heap update %${id.id}")
              }
              if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr)) {
                val (isTracked, isPtrtointStore) =
                  isGcTrackedHeapRefStore(storeTy, slotPtr, storeVal, nir.MemoryAccess.Raw)
                if (isTracked) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshSatb = baseOpt.exists(curFreshSatb.contains)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshSatb = baseOpt.exists(everFreshSatbAllocated.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshSatb && !curMustNotMarking) {
                    if (!curSatbGuarded.remove(sKey)) {
                      fail(
                        defnName,
                        if (wasEverFreshSatb) "V6" else "V3",
                        if (wasEverFreshSatb)
                          s"Post-safepoint atomic update %${id.id} into formerly fresh allocation is missing pre-write SATB barrier"
                        else
                          s"Non-fresh atomic heap reference update %${id.id} (${op.show}) is missing pre-write Yuasa-SATB barrier"
                      )
                    }
                  }
                  if (!isFreshYoung &&
                      !isNonHeapOrImmortalStoredVal(storeTy, storeVal, isPtrtointStore)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
              }
              if (curCtorThisState > 0) {
                if (isCtorThisOrDerived(storeVal)) curCtorThisState = 0
                else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                  curCtorThisState = 1
                }
              }

            case nir.Op.CmpXchg(casTy, slotPtr, expected, desired, _, _, _) =>
              killUnescapedVal(curFreshUnescaped, slotPtr)
              killUnescapedVal(curFreshUnescaped, desired)
              val isPtrOrRefCas = isHelixReferenceType(casTy) || casTy == nir.Type.Ptr
              val isPtrtointCas =
                isPointerSizedIntType(casTy, is32Bit) &&
                  (canonValId(desired).exists(ptrtointTainted.contains) ||
                  canonValId(expected).exists(ptrtointTainted.contains))
              val (isTrackedHeapStore, isPtrtointStore) =
                if (!isStackVal(slotPtr) && !isModuleSlotVal(slotPtr))
                  isGcTrackedHeapRefStore(casTy, slotPtr, desired, nir.MemoryAccess.Raw)
                else (false, false)
              val isCompressedRefCas =
                meta.usesCompressedRefs && casTy == nir.Type.Int &&
                  (isTrackedHeapStore || canonValId(expected).exists(encodedOrigSources.contains))
              if (isPtrOrRefCas || isPtrtointCas || isCompressedRefCas) {
                if (!curMustNotEvac || !curMustNotMarking) {
                  fail(
                    defnName,
                    "V1",
                    s"Unguarded reference/pointer NIR CmpXchg %${id.id} (${op.show}) survived lowering without (evacActive | markingActive) == 0 guard or scalanative_GC_helix_atomic_cas_{intptr,ref}"
                  )
                }
                if (!isStackVal(slotPtr)) {
                  if (isBoxedPtrVal(desired)) {
                    checkBoxedPtrRegistered(desired, s"inline atomic CmpXchg %${id.id}")
                  } else if (meta.usesCompressedRefs && casTy == nir.Type.Int) {
                    canonValId(desired).flatMap(encodedOrigSources.get).foreach { srcs =>
                      srcs.foreach { origSrc =>
                        if (isBoxedPtrVal(origSrc)) {
                          checkBoxedPtrRegistered(origSrc, s"compressed inline atomic CmpXchg %${id.id}")
                        }
                      }
                    }
                  }
                }
                if (isTrackedHeapStore) {
                  val sKey = slotIdentityKey(slotPtr)
                  val baseOpt = baseObjIdOfSlot(slotPtr)
                  val isFreshYoung = baseOpt.exists(curFreshYoung.contains)
                  val wasEverFreshYoung = baseOpt.exists(everFreshYoungAllocated.contains)
                  if (!isFreshYoung &&
                      !isNonHeapOrImmortalStoredVal(casTy, desired, isPtrtointStore)) {
                    curPendingCards(sKey) = curPendingCards.getOrElse(sKey, false) || wasEverFreshYoung
                  }
                }
              }
              if (curCtorThisState > 0) {
                if (isCtorThisOrDerived(desired)) curCtorThisState = 0
                else if (curCtorThisState == 2 && baseObjIdOfSlot(slotPtr) == ctorFreshThisCidOpt) {
                  curCtorThisState = 1
                }
              }

            case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, nir.Type.Int, lhs, rhs)
                if meta.usesCompressedRefs &&
                  lhs != rhs &&
                  lhs != nir.Val.Int(0) &&
                  lhs != nir.Val.Zero(nir.Type.Int) &&
                  rhs != nir.Val.Int(0) &&
                  rhs != nir.Val.Zero(nir.Type.Int) &&
                  (canonValId(lhs).exists(rawUnresolvedCompressedEncIds.contains) ||
                  canonValId(rhs).exists(rawUnresolvedCompressedEncIds.contains)) =>
              fail(
                defnName,
                "V2",
                s"Compressed heap reference equality comparison %${id.id} (${op.show}) compares un-LVB-resolved compressed encoding against non-null encoding outside evacActive == 0 guard"
              )

            case _ => ()
          }

        case nir.Inst.Ret(v) =>
          if (isBoxedPtrVal(v) && retErasedAtBoundary) {
            checkBoxedPtrRegistered(v, "type-erasing method return")
          }
          checkNoPendingCardsBefore("method return")

        case nir.Inst.Throw(_, unwind) =>
          if (unwind != nir.Next.None) checkNextBoxedPtrEscapes(unwind)
          checkNoPendingCardsBefore("throw")

        case nir.Inst.Jump(next) =>
          checkNextBoxedPtrEscapes(next)

        case nir.Inst.If(_, t, f) =>
          checkNextBoxedPtrEscapes(t)
          checkNextBoxedPtrEscapes(f)

        case nir.Inst.Switch(_, d, cs) =>
          checkNextBoxedPtrEscapes(d)
          cs.foreach(checkNextBoxedPtrEscapes)

        case _ => ()
      }

      // Check loop backedges do not strand an undischarged pending card mark
      if (curPendingCards.nonEmpty) {
        val bPos = lowLabelPos(blk.id.id)
        blk.outEdges.foreach { e =>
          if (lowLabelPos.getOrElse(e.to.id.id, Int.MaxValue) <= bPos) {
            val discharged =
              outOfHeapCardFalseEdgeDischarges.getOrElse((blk, e.to), Set.empty)
            curPendingCards.find { case (k, _) => !discharged.contains(k) }.foreach {
              case (_, wasFresh) =>
                fail(
                  defnName,
                  if (wasFresh) "V6" else "V4",
                  s"Undischarged post-write card mark crosses loop backedge %${blk.id.id} -> %${e.to.id.id}"
                )
            }
          }
        }
      }
    }

    // -------------------------------------------------------------------------
    // V5 Cross-Check against `origCfg` Escaping `BoxedPtr` Values
    // -------------------------------------------------------------------------
    if (origCfg.all.nonEmpty) {
      var expectedEscapes = 0
      val origEscapingLocalIds = mutable.Set.empty[Long]

      def recordOrigEscapeVal(v: nir.Val): Unit = {
        expectedEscapes += 1
        v match {
          case nir.Val.Local(id, _) => origEscapingLocalIds += id.id
          case _                    => ()
        }
      }

      def countNextEscapes(next: nir.Next): Unit = next match {
        case nir.Next.Unwind(_, inner)                     => countNextEscapes(inner)
        case nir.Next.Case(_, inner)                       => countNextEscapes(inner)
        case nir.Next.Label(target, args) if args.nonEmpty =>
          origCfg.blockOption(target).foreach { tBlk =>
            args.zip(tBlk.params).foreach {
              case (arg, param) if isBoxedPtrVal(arg) && !isBoxedPtrType(param.ty) =>
                recordOrigEscapeVal(arg)
              case _ => ()
            }
          }
        case _ => ()
      }

      origCfg.all.foreach { blk =>
        // `Lower` (`Lower.scala:368,602-623`) + `UseDef.eliminateDeadCode`
        // preserve every reachable original `blk.id` verbatim; skip blocks that
        // became unreachable during lowering (e.g., an unwind handler whose sole
        // incoming edge was a non-throwing `Fieldload`/`Unbox` on a non-nullable
        // reference).
        if (loweredCfg.blockOption(blk.id).isDefined) {
          var deadAfterNothing = false
          blk.insts.foreach {
            case nir.Inst.Let(_, op, unwind) if !deadAfterNothing =>
              if (unwind != nir.Next.None) countNextEscapes(unwind)
              op match {
                case nir.Op.Fieldstore(_, _, _, v) if isBoxedPtrVal(v) =>
                  recordOrigEscapeVal(v)
                case nir.Op.Arraystore(_, _, _, v) if isBoxedPtrVal(v) =>
                  recordOrigEscapeVal(v)
                case nir.Op.Store(_, _, v, _, _, _) if isBoxedPtrVal(v) =>
                  recordOrigEscapeVal(v)
                case nir.Op.AtomicStore(_, _, v, _) if isBoxedPtrVal(v) =>
                  recordOrigEscapeVal(v)
                case nir.Op.AtomicUpdate(_, _, _, v, _) if isBoxedPtrVal(v) =>
                  recordOrigEscapeVal(v)
                case nir.Op.CmpXchg(_, _, _, desired, _, _, _) if isBoxedPtrVal(desired) =>
                  recordOrigEscapeVal(desired)
                case nir.Op.Varstore(nir.Val.Local(_, nir.Type.Var(vTy)), v) if isBoxedPtrVal(v) && !isBoxedPtrType(vTy) =>
                  recordOrigEscapeVal(v)
                case nir.Op.Insert(_, v, _) if isBoxedPtrVal(v) =>
                  recordOrigEscapeVal(v)
                case nir.Op.Lambda(_, _, captures) =>
                  captures.filter(isBoxedPtrVal).foreach(recordOrigEscapeVal)
                case nir.Op.Arrayalloc(_, arrVal: nir.Val.ArrayValue, _) if arrVal.values.exists(!_.isCanonical) =>
                  arrVal.values.filter(isBoxedPtrVal).foreach(recordOrigEscapeVal)
                case nir.Op.As(ty: nir.Type.RefKind, obj)
                    if obj.ty.isInstanceOf[nir.Type.RefKind] &&
                      isBoxedPtrVal(obj) && !isBoxedPtrType(ty) =>
                  recordOrigEscapeVal(obj)
                case nir.Op.Conv(nir.Conv.Bitcast | nir.Conv.Ptrtoint, toty, v) if isBoxedPtrVal(v) && !isBoxedPtrType(toty) =>
                  recordOrigEscapeVal(v)
                case nir.Op.Call(callTy, _, args) =>
                  val pIt = callTy.args.iterator
                  args.foreach { arg =>
                    val expTy = if (pIt.hasNext) pIt.next() else nir.Type.Vararg
                    if (isBoxedPtrVal(arg) && !isBoxedPtrType(expTy)) {
                      recordOrigEscapeVal(arg)
                    }
                  }
                case nir.Op.Method(v, _) if v.ty == nir.Type.Null =>
                  deadAfterNothing = true
                case _ => ()
              }
              if (op.resty == nir.Type.Nothing) {
                deadAfterNothing = true
              }

            case nir.Inst.Throw(_, unwind) if !deadAfterNothing =>
              if (unwind != nir.Next.None) countNextEscapes(unwind)

            case nir.Inst.Ret(v) if !deadAfterNothing =>
              if (isBoxedPtrVal(v) && retErasedAtBoundary) {
                recordOrigEscapeVal(v)
              }

            case nir.Inst.Jump(next) if !deadAfterNothing =>
              countNextEscapes(next)

            case nir.Inst.If(_, t, f) if !deadAfterNothing =>
              countNextEscapes(t)
              countNextEscapes(f)

            case nir.Inst.Switch(_, d, cs) if !deadAfterNothing =>
              countNextEscapes(d)
              cs.foreach(countNextEscapes)

            case _ => ()
          }
        }
      }

      if (expectedEscapes > 0) {
        if (actualGuardedRegisters < expectedEscapes) {
          fail(
            defnName,
            "V5",
            s"Expected $expectedEscapes heapSize-guarded scalanative_GC_helix_register_raw_ptr_owner call(s) for escaping BoxedPtr, found $actualGuardedRegisters"
          )
        }
        origEscapingLocalIds.foreach { origId =>
          if (loweredDefinedIds.contains(origId) &&
              !allGuardedRegisteredBoxCanonIds.contains(canonId(origId))) {
            fail(
              defnName,
              "V5",
              s"Escaping BoxedPtr %$origId was never guarded-registered via scalanative_GC_helix_register_raw_ptr_owner"
            )
          }
        }
      }
    }
  }
}
