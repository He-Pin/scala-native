package scala.scalanative.codegen
package llvm

import java.nio.file.{Path, Paths}

import scala.collection.mutable

import scala.scalanative.build.BuildTarget
import scala.scalanative.codegen.llvm.compat.os.OsCompat
import scala.scalanative.codegen.{
  ClassReference, GlobalSections, Lower, Metadata => CodeGenMetadata
}
import scala.scalanative.io.VirtualDirectory
import scala.scalanative.nir.ControlFlow.{Block, Graph => CFG}
import scala.scalanative.nir.Defn.Define.DebugInfo
import scala.scalanative.util.{unreachable, unsupported}
import scala.scalanative.{linker, nir}

private[codegen] object AbstractCodeGen {
  @volatile private[llvm] var helixPureLeafCallees: Set[nir.Global.Member] = Set.empty
  @volatile private[llvm] var helixThrowOnlyLeafCallees: Set[nir.Global.Member] = Set.empty
  private[llvm] val helixSafepointFreeCallSites = new java.util.concurrent.atomic.AtomicInteger(0)

  private def isDirectSpLogEnabled: Boolean =
    sys.env.get("SCALANATIVE_HELIX_DIRECT_SP_LOG").exists { v =>
      v == "1" || v.equalsIgnoreCase("true")
    }

  def computeHelixLeafCallees(assembly: Seq[nir.Defn]): Unit = {
    val strict = mutable.HashSet.empty[nir.Global.Member]
    val throwOnly = mutable.HashSet.empty[nir.Global.Member]
    val candidates = mutable.ArrayBuffer.empty[(nir.Global.Member, Array[nir.Global.Member], Boolean)]
    helixSafepointFreeCallSites.set(0)

    def isUnsafeOp(op: nir.Op): Boolean = op match {
      case _: nir.Op.Module | _: nir.Op.Classalloc | _: nir.Op.Arrayalloc |
           _: nir.Op.Box | _: nir.Op.Method | _: nir.Op.Dynmethod =>
        true
      case _ => false
    }
    def isForbiddenRuntimeCall(m: nir.Global.Member): Boolean = {
      val nm = m.sig.mangle
      nm == "scalanative_GC_yield" ||
        nm == "scalanative_GC_safepoint_slow" ||
        nm.startsWith("scalanative_GC_alloc") ||
        nm.startsWith("scalanative_GC_collect")
    }
    def isMaybeThrowOp(op: nir.Op): Boolean = op match {
      case _: nir.Op.Fieldload | _: nir.Op.Fieldstore |
           _: nir.Op.Arrayload | _: nir.Op.Arraystore |
           _: nir.Op.Arraylength | _: nir.Op.As | _: nir.Op.Unbox |
           _: nir.Op.Varload | _: nir.Op.Varstore | _: nir.Op.Load | _: nir.Op.Store =>
        true
      case _ => false
    }
    def isAllowedRuntimeLeaf(m: nir.Global.Member): Boolean = {
      val nm = m.sig.mangle
      nm.startsWith("llvm.") ||
        nm.startsWith("scalanative_GC_helix_load_barrier") ||
        nm.startsWith("scalanative_GC_helix_satb_") ||
        nm.startsWith("scalanative_GC_helix_card_") ||
        nm.startsWith("scalanative_GC_helix_pin") ||
        nm.startsWith("scalanative_GC_helix_identity_hash_code") ||
        nm.startsWith("scalanative_GC_helix_atomic_cas_intptr") ||
        nm.startsWith("scalanative_GC_helix_weak_ref_") ||
        nm.startsWith("scalanative_atomic_") ||
        nm == "scalanative_currentThread" ||
        nm == "scalanative_currentThreadInfo" ||
        nm == "scalanative_currentNativeThread" ||
        nm == "scalanative_currentLockStack" ||
        nm == "scalanative_setCurrentLockStack" ||
        nm == "scalanative_currentOSThreadId" ||
        nm == "scalanative_assignCurrentThread" ||
        nm == "scalanative_is_static_object" ||
        nm == "scalanative_errno" ||
        nm == "scalanative_set_errno" ||
        nm == "scalanative_StackOverflowGuards_check" ||
        nm == "memcpy" || nm == "memmove" || nm == "memset" ||
        nm == "memcmp" || nm == "strlen" || nm == "strcmp" || nm == "strncmp"
    }
    def isKnownThrowHelper(m: nir.Global.Member): Boolean = {
      val nm = m.sig.mangle
      nm == "scalanative_throw" ||
        nm.contains("throwNullPointer") ||
        nm.contains("throwClassCast") ||
        nm.contains("throwOutOfBounds") ||
        nm.contains("throwDivisionByZero") ||
        nm.contains("throwUndefined")
    }

    var totalDefines = 0
    assembly.foreach {
      case d: nir.Defn.Define =>
        totalDefines += 1
        var ok = true
        var mayThrow = false
        val callees = mutable.ArrayBuffer.empty[nir.Global.Member]
        d.insts.foreach {
          case _: nir.Inst.Throw => ok = false
          case nir.Inst.Let(_, op, unwind) =>
            if (unwind ne nir.Next.None) ok = false
            if (isUnsafeOp(op)) ok = false
            else if (isMaybeThrowOp(op)) mayThrow = true
            op match {
              case nir.Op.Call(_, ptr, _) =>
                ptr match {
                  case Lower.GCYield =>
                    ok = false
                  case nir.Val.Global(m: nir.Global.Member, _) =>
                    if (isForbiddenRuntimeCall(m)) ok = false
                    else if (!isAllowedRuntimeLeaf(m)) callees += m
                  case _ =>
                    ok = false
                }
              case _ => ()
            }
          case _ => ()
        }
        if (ok) {
          candidates += ((d.name, callees.distinct.toArray, mayThrow))
        }
      case _ => ()
    }

    // Whole-program monotonic least fixed-point (no arbitrary iteration cap).
    // Recursive cycles stay conservatively excluded unless broken by a
    // non-allocating, non-yielding base case already proven SafepointFree.
    var iter = 0
    var changed = true
    while (changed) {
      changed = false
      iter += 1
      var ci = 0
      while (ci < candidates.length) {
        val (nm, directCallees, baseMayThrow) = candidates(ci)
        if (!strict.contains(nm)) {
          var allStrict = !baseMayThrow
          var allThrowOnly = true
          var di = 0
          while (di < directCallees.length && allThrowOnly) {
            val m = directCallees(di)
            if (strict.contains(m)) {
              ()
            } else if (isKnownThrowHelper(m) || throwOnly.contains(m)) {
              allStrict = false
            } else {
              allStrict = false
              allThrowOnly = false
            }
            di += 1
          }
          if (allStrict) {
            strict += nm
            throwOnly -= nm
            changed = true
          } else if (allThrowOnly && !throwOnly.contains(nm)) {
            throwOnly += nm
            changed = true
          }
        }
        ci += 1
      }
    }
    helixPureLeafCallees = strict.toSet
    helixThrowOnlyLeafCallees = throwOnly.toSet
    if (isDirectSpLogEnabled) {
      System.err.println(
        s"[helix-direct-sp] SafepointFree: strict=${strict.size} throwOnly=${throwOnly.size} " +
          s"total=${strict.size + throwOnly.size}/$totalDefines (candidates=${candidates.size}, iters=$iter)"
      )
    }
  }

  private final case class ConstantKey(
      value: nir.Val,
      section: Option[GlobalSections.Section]
  )
}

/** Generates the LLVM IR of a file: builds it as an [[ir.Module]], then writes
 *  it as text or as bitcode.
 */
private[codegen] abstract class AbstractCodeGen(
    env: Map[nir.Global, nir.Defn],
    defns: Seq[nir.Defn]
)(implicit val meta: CodeGenMetadata)
    extends MetadataCodeGen {
  import meta.{config, platform}
  import platform._

  import AbstractCodeGen.ConstantKey

  /** The target of the module, null if none. */
  protected def moduleTriple: String = targetTriple.orNull

  /** The module of the file */
  protected[llvm] final val moduleBuilder = new ir.ModuleBuilder(moduleTriple)
  protected[llvm] final def types: ir.TypeTable = moduleBuilder.types
  protected[llvm] final def constants: ir.ConstTable = moduleBuilder.constants

  // The prefix of the names of NIR locals and blocks
  private val nirNamePrefix = moduleBuilder.names.intern("_")

  /** The names of the parameters of a function, which they are the first locals
   *  of.
   */
  private def paramNames(params: Seq[nir.Val.Local]): ir.Names = {
    val names = new Array[Long](params.size)
    val it = params.iterator
    var i = 0
    while (it.hasNext) {
      val p = it.next()
      names(i) = nirName(p.id.id).bits
      localIds(p.id.id) = i
      i += 1
    }
    new ir.Names(names)
  }

  /** The name `_<id><suffix>` of a NIR local or block. */
  protected[llvm] final def nirName(id: Long, suffix: String = ""): ir.Name =
    ir.Name(
      nirNamePrefix,
      id,
      if (suffix.isEmpty) 0 else moduleBuilder.names.intern(suffix)
    )

  // The function being generated
  protected[llvm] var functionBuilder: ir.FunctionBuilder = _
  protected var debugInfo: DebugInfo = DebugInfo.empty
  protected var defnScopes: DefnScopes = _
  private var fresh: nir.Fresh = _
  private val localIds = new ir.LongIntMap(256)
  private val blockIds = new ir.LongIntMap(64)
  private val landingPads = new ir.LongIntMap(16)
  private val landingPadSuccs = new ir.LongIntMap(16)
  private val unwindHeaders = new ir.LongIntMap(16)
  private var cleanupFrame: ir.LocalId = ir.LocalId.None

  private var currentBlockName: nir.Local = _
  private var currentBlockSplit: Int = _
  // Whether the function being generated polls the GC yield point trap
  private var usesGCYieldTrap = false
  private var gcYieldTrap: ir.LocalId = ir.LocalId.None

  // By local id
  private val copies = mutable.LongMap.empty[nir.Val]
  private val helix = new HelixLLVMCodeGen(meta, moduleBuilder)
  private var cleanupPads = CleanupLandingPads.empty
  private val deps = mutable.Set.empty[nir.Global.Member]
  deps.sizeHint(1024)
  private val generated = mutable.Set.empty[String]
  generated.sizeHint(1024)
  private val externSigMembers = mutable.Map.empty[nir.Sig, nir.Global.Member]

  // Globals defined by the file, in order
  private val definedGlobals = new ir.IntBuf(1024)

  private def isGnu: Boolean = {
    meta.buildConfig.compilerConfig.configuredOrDetectedTriple.env
      .startsWith("gnu")
  }

  final val os: OsCompat = {
    import scala.scalanative.codegen.llvm.compat.os._
    if (meta.platform.targetsWindows)
      if (isGnu)
        new WindowsGnuCompat(this)
      else
        new WindowsCompat(this)
    else new UnixCompat(this)
  }

  protected final val moduleWriter = ir.ModuleWriter(meta.config.emitTextualIR)

  /** Generates the definitions of the file and writes them. */
  def gen(id: String, dir: VirtualDirectory): Path =
    if (meta.config.emitTextualIR) genStreamed(id, dir) else genWhole(id, dir)

  /** Builds the whole module, then writes it: bitcode puts the tables of the
   *  module before the function bodies.
   */
  private def genWhole(id: String, dir: VirtualDirectory): Path = {
    currentModuleId = id
    genPlatformMetadata()
    genPrelude()
    genDefns(defns)(_ => ())
    genModuleTail()
    write(dir, id)
  }

  /** Writes the definitions of the file as they are generated, the code of a
   *  function dropped once written, then the declarations they need before them
   *  and the metadata after them.
   */
  private def genStreamed(id: String, dir: VirtualDirectory): Path = {
    val body = Paths.get(s"$id-body.ll")
    val headers = Paths.get(s"$id.ll")
    val metadata = Paths.get(s"$id-metadata.ll")

    genPlatformMetadata()
    genPrelude()
    dir.write(body) { writer =>
      val stream = new ir.TextWriter.Stream(moduleBuilder, writer)
      genDefns(defns) { defined =>
        stream.entity(ir.Entity.global(defined))
        moduleBuilder.global(defined) match {
          case f: ir.Global.Function if !f.isDeclaration =>
            moduleBuilder.dropCode(defined)
          case _ => ()
        }
      }
      stream.flush()
    }
    genModuleTail()

    val module = moduleBuilder.finish()
    // The headers replace the file of an earlier run: written last, so a failure leaves it whole
    dir.write(metadata)(ir.TextWriter.writeMetadata(module, _))
    dir.write(headers) { writer =>
      val count = module.entities.length - definedGlobals.size
      ir.TextWriter.writeEntities(module, count, writer)
    }
    dir.merge(Seq(body, metadata), headers)
  }

  /** What follows the definitions, then the definitions placed after the
   *  declarations they need, as text writes them.
   */
  private def genModuleTail(): Unit = {
    emitColdThrowStubs()
    genConsts()
    genUsedGlobals()
    genDeps()
    definedGlobals.foreach(id => moduleBuilder.place(ir.GlobalId(id)))
    // Need to be generated after traversing all compilation units
    dbg("llvm.dbg.cu")(compilationUnits: _*)
  }

  /** Writes the module as `name.ll` or `name.bc`. */
  protected def write(dir: VirtualDirectory, name: String): Path = {
    val writer: ir.ModuleWriter = if (helixStatepointEnabled && !helixDirectStatepointEnabled && !helixPostOptStatepointEnabled) ir.TextWriter else moduleWriter
    val path = Paths.get(s"$name.${writer.fileExtension}")
    dir.write(path, writer.encode(moduleBuilder.finish()))
    dir.path.resolve(path)
  }

  private def genPlatformMetadata(): Unit = {
    import MetadataCodeGen._
    def flag(behavior: Int, name: String, value: Int): ir.MetadataRef =
      moduleBuilder.metadata.tuple(
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, behavior))
        ),
        moduleBuilder.metadata.str(name),
        moduleBuilder.metadata.value(
          ir.Value.const(constants.int(types.i32, value))
        )
      )
    val flags = List.newBuilder[ir.MetadataRef]
    if (!platform.targetsWindows) {
      flags += flag(ModFlagMin, "PIC Level", PIC_LEVEL)
      if (meta.config.buildTarget == BuildTarget.Application)
        flags += flag(ModFlagMax, "PIE Level", PIE_LEVEL)
    }
    if (generateDebugMetadata) {
      flags += flag(ModFlagMax, "Dwarf Version", DWARF_VERSION)
      flags += flag(ModFlagWarning, "Debug Info Version", DEBUG_INFO_VERSION)
    }
    val result = flags.result()
    if (result.nonEmpty)
      moduleBuilder.namedMetadata("llvm.module.flags", result: _*)
  }

  private def genPrelude(): Unit = {
    os.genPrelude()
    if (config.sourceLevelDebuggingConfig.generateLocalVariables) {
      moduleBuilder.place(dbgDeclare)
      moduleBuilder.place(dbgValue)
    }
  }

  private def genDeps(): Unit = deps.foreach { n =>
    val mn = mangled(n)
    if (!generated.contains(mn)) {
      moduleBuilder.place(globalId(n, mn))
      generated += mn
    }
  }

  private def genDefns(
      defns: Seq[nir.Defn]
  )(written: ir.GlobalId => Unit): Unit = {
    def onDefn(defn: nir.Defn): Unit = {
      val mn = mangled(defn.name)
      if (!generated.contains(mn)) {
        val id = genDefn(defn match {
          case defn: nir.Defn.Define => lowered(defn)
          case _                     => defn
        })
        definedGlobals += id.raw
        written(id)
        generated += mn
      }
    }

    defns.foreach {
      case defn: nir.Defn.Const => onDefn(defn)
      case _                    => ()
    }
    defns.foreach {
      case defn: nir.Defn.Var => onDefn(defn)
      case _                  => ()
    }
    defns.foreach {
      case defn: nir.Defn.Declare => onDefn(defn)
      case _                      => ()
    }
    defns.foreach {
      case defn: nir.Defn.Define => onDefn(defn)
      case _                     => ()
    }
  }

  /** The definition to generate code for: lowers it if `defns` are not. */
  protected def lowered(defn: nir.Defn.Define): nir.Defn.Define = defn

  protected final def touch(n: nir.Global.Member): Unit =
    deps += n

  private def isConstName(n: nir.Global.Member): Boolean = n.owner match {
    case nir.Global.Top("__const") => true
    case _                         => false
  }

  /** The type of the global, which it refers to as a dependency. */
  protected final def lookup(n: nir.Global.Member): nir.Type =
    if (isConstName(n)) constTypes(n)
    else if (coldThrowStubMembers.contains(n)) coldThrowStubMembers(n)
    else {
      touch(n)
      env(n) match {
        case nir.Defn.Var(_, _, ty, _)        => ty
        case nir.Defn.Const(_, _, ty, _)      => ty
        case nir.Defn.Declare(_, _, sig)      => sig
        case nir.Defn.Define(_, _, sig, _, _) => sig
        case _                                => unreachable
      }
    }

  /** The global, created as a declaration when first referred to. */
  private def globalId(n: nir.Global.Member, mn: String): ir.GlobalId = {
    val known = moduleBuilder.find(mn)
    if (!known.isNone) known
    else
      declaration(n, mn) match {
        case v: ir.Global.Variable =>
          moduleBuilder.variable(v.name, v.valueType, v.isConstant, v.attrs)
        case f: ir.Global.Function =>
          moduleBuilder.function(
            f.name,
            f.valueType,
            f.attributeList,
            f.attrs,
            f.callingConv
          )
        case _ => unreachable
      }
  }

  /** The global `n` refers to, a dependency unless a constant. */
  protected[llvm] final def globalRef(n: nir.Global.Member): ir.GlobalId =
    if (isConstName(n)) moduleBuilder.find(mangled(n))
    else if (coldThrowStubMembers.contains(n)) globalId(n, mangled(n))
    else {
      touch(n)
      globalId(n, mangled(n))
    }

  /** The declaration of `n`, also if defined. */
  private def declaration(n: nir.Global.Member, mn: String): ir.Global =
    if (coldThrowStubMembers.contains(n))
      functionDeclaration(
        mn,
        nir.Attrs.None.withInlineHint(nir.Attr.NoInline),
        coldThrowStubMembers(n)
      )
    else env(n) match {
      case nir.Defn.Var(_, _, ty, _) =>
        variableDeclaration(n, mn, ty, isConst = false)
      case nir.Defn.Const(_, _, ty, _) =>
        variableDeclaration(n, mn, ty, isConst = true)
      case nir.Defn.Declare(attrs, _, sig) =>
        functionDeclaration(mn, attrs, sig)
      case nir.Defn.Define(attrs, _, sig, _, _) =>
        functionDeclaration(mn, attrs, sig)
      case _ => unreachable
    }

  private def variableDeclaration(
      n: nir.Global.Member,
      mn: String,
      ty: nir.Type,
      isConst: Boolean
  ): ir.Global.Variable = {
    def declare(valueType: ir.TypeId, attrs: ir.GlobalAttrs) =
      ir.Global.Variable(mn, valueType, isConst, ir.Value.None, attrs)
    n match {
      case ClassReference.BaseName =>
        // Other compilation units use only the address. Hidden: do not load
        // it from the global offset table.
        declare(types.i8, ir.GlobalAttrs(visibility = ir.Visibility.Hidden))
      case _ =>
        declare(llvmType(ty), ir.GlobalAttrs.default)
    }
  }

  // Opt-in post-opt custom clang-16 statepoint pass plugin mode.
  protected[llvm] lazy val helixPostOptStatepointEnabled: Boolean =
    meta.config.gc == scala.scalanative.build.GC.helix &&
      sys.env.get("GC_HELIX_POST_OPT_SP").exists(v => v == "1" || v.equalsIgnoreCase("true"))

  // Opt-in Helix GC direct explicit gc.statepoint mode (zero opt-16!).
  protected[llvm] lazy val helixDirectStatepointEnabled: Boolean =
    meta.config.gc == scala.scalanative.build.GC.helix &&
      (sys.env.get("GC_HELIX_DIRECT_SP").exists(v => v == "1" || v.equalsIgnoreCase("true")) ||
        sys.env.get("SCALANATIVE_HELIX_DIRECT_SP").exists(v => v == "1" || v.equalsIgnoreCase("true")))

  // Opt-in Helix GC statepoint mode (strictly gated on GC.helix + env flag).
  private lazy val helixStatepointEnabled: Boolean =
    meta.config.gc == scala.scalanative.build.GC.helix &&
      (helixDirectStatepointEnabled || helixPostOptStatepointEnabled ||
        sys.env.get("GC_HELIX_STATEPOINT").exists(v => v == "1" || v.equalsIgnoreCase("true")))

  // Opt-in precise stack scanning mode for Commix and Immix (mirrors build.LLVM.isPreciseStackEnabled).
  // Silently evaluates to false on unsupported GC/targets here because codegen
  // can be invoked in standalone/unit contexts; build.LLVM.isPreciseStackEnabled
  // enforces the BuildException fail-fast check for real builds.
  protected[llvm] lazy val preciseStackEnabled: Boolean =
    (meta.config.gc == scala.scalanative.build.GC.commix ||
      meta.config.gc == scala.scalanative.build.GC.immix) &&
      !meta.buildConfig.targetsWindows &&
      !meta.buildConfig.compilerConfig.is32BitPlatform &&
      (meta.buildConfig.targetsX86_64 || meta.buildConfig.targetsAarch64) &&
      sys.env.get("SCALANATIVE_PRECISE_STACK").exists { v =>
        val trimmed = v.trim
        trimmed == "1" || trimmed.equalsIgnoreCase("true")
      }

  // GC-agnostic post-opt LLVM statepoint plugin mode (Helix post-opt or Commix/Immix precise stack).
  protected[llvm] lazy val llvmPostOptStatepointEnabled: Boolean =
    helixPostOptStatepointEnabled || preciseStackEnabled

  // GC-agnostic flag: emit ptr addrspace(1), addrspacecasts, and gc "statepoint-example".
  private lazy val llvmStatepointStackMapEnabled: Boolean =
    helixStatepointEnabled || preciseStackEnabled

  protected[llvm] lazy val gcPtrType: ir.TypeId =
    if (llvmStatepointStackMapEnabled) types.ptr(ir.AddressSpace(1)) else types.ptr

  private val helixGcLeafCallees: Set[String] = Set(
    "scalanative_GC_helix_load_barrier",
    "scalanative_GC_helix_load_barrier_fast",
    "scalanative_GC_helix_satb_barrier",
    "scalanative_GC_helix_satb_fast",
    "scalanative_GC_helix_card_fast",
    "scalanative_GC_helix_satb_keep_alive",
    "scalanative_GC_helix_identity_hash_code",
    "scalanative_GC_helix_pin",
    "scalanative_GC_helix_arraycopy_refs",
    "scalanative_GC_helix_clone_barrier",
    "scalanative_GC_helix_atomic_cas_intptr",
    "scalanative_GC_helix_weak_ref_get",
    "scalanative_GC_helix_weak_ref_refers_to",
    "scalanative_atomic_memory_order_release",
    "scalanative_atomic_memory_order_acquire",
    "scalanative_atomic_memory_order_relaxed",
    "scalanative_atomic_memory_order_seq_cst",
    "scalanative_atomic_thread_fence",
    "scalanative_atomic_load_int",
    "scalanative_atomic_load_llong",
    "scalanative_atomic_load_intptr",
    "scalanative_atomic_load_byte",
    "scalanative_atomic_load_explicit_int",
    "scalanative_atomic_load_explicit_llong",
    "scalanative_atomic_load_explicit_intptr",
    "scalanative_atomic_store_int",
    "scalanative_atomic_store_llong",
    "scalanative_atomic_store_intptr",
    "scalanative_atomic_store_explicit_int",
    "scalanative_atomic_store_explicit_llong",
    "scalanative_atomic_store_explicit_intptr",
    "scalanative_atomic_compare_exchange_strong_int",
    "scalanative_atomic_compare_exchange_strong_byte",
    "scalanative_atomic_compare_exchange_strong_llong",
    "scalanative_atomic_compare_exchange_strong_explicit_llong",
    "scalanative_atomic_fetch_add_int",
    "scalanative_atomic_fetch_sub_int",
    "scalanative_atomic_fetch_and_int",
    "scalanative_atomic_fetch_or_int",
    "scalanative_atomic_fetch_add_llong",
    "scalanative_atomic_exchange_int",
    "scalanative_atomic_exchange_llong",
    "scalanative_atomic_exchange_intptr",
    "scalanative_currentThread",
    "scalanative_currentThreadInfo",
    "scalanative_currentNativeThread",
    "scalanative_currentLockStack",
    "scalanative_setCurrentLockStack",
    "scalanative_currentOSThreadId",
    "scalanative_assignCurrentThread",
    "scalanative_is_static_object",
    "scalanative_errno",
    "scalanative_set_errno",
    "scalanative_StackOverflowGuards_check",
    "scalanative_take_current_exception",
    "_SM17java.lang.String$D11narrowCharsLAc_iLAb_iiuEO",
    "_SM35scala.scalanative.runtime.LazyVals$D6objCASR_L16java.lang.ObjectL16java.lang.ObjectzEO",
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "strlen",
    "strcmp",
    "strncmp",
    "snprintf",
    "sscanf",
    "sprintf",
    "vsnprintf",
    "vsscanf",
    "vsprintf",
    "printf",
    "fprintf",
    "fcntl",
    "open",
    "ioctl"
  )

  // Verified non-allocating, non-safepointing helpers whose only non-leaf calls
  // are cold dead-after-throw paths (never skipped when hasUnwind is true).
  private val helixVerifiedThrowOnlyLeafCallees: Set[String] = Set(
    "_SM16java.lang.ObjectD8getClassL15java.lang.ClassEO"
  )

  // Pure, terminating, non-freeing, non-synchronizing runtime/libc helpers.
  private val helixPureNoSyncLeafCallees: Set[String] = Set(
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "strlen",
    "strcmp",
    "strncmp",
    "scalanative_errno",
    "scalanative_set_errno",
    "scalanative_is_static_object",
    "scalanative_currentThread",
    "scalanative_currentThreadInfo",
    "scalanative_currentNativeThread",
    "scalanative_currentLockStack",
    "scalanative_setCurrentLockStack",
    "scalanative_currentOSThreadId",
    "scalanative_assignCurrentThread",
    "scalanative_take_current_exception",
    "_SM17java.lang.String$D11narrowCharsLAc_iLAb_iiuEO"
  )

  private val helixWillReturnNoFreeCallees: Set[String] =
    helixPureNoSyncLeafCallees ++ Set(
      "scalanative_atomic_load_int",
      "scalanative_atomic_load_llong",
      "scalanative_atomic_load_intptr",
      "scalanative_atomic_store_int",
      "scalanative_atomic_store_llong",
      "scalanative_atomic_store_intptr",
      "scalanative_atomic_store_explicit_int",
      "scalanative_atomic_store_explicit_llong",
      "scalanative_atomic_store_explicit_intptr",
      "scalanative_atomic_compare_exchange_strong_int",
      "scalanative_atomic_compare_exchange_strong_byte",
      "scalanative_atomic_compare_exchange_strong_llong",
      "scalanative_atomic_compare_exchange_strong_explicit_llong",
      "scalanative_atomic_fetch_add_int",
      "scalanative_atomic_fetch_sub_int",
      "scalanative_atomic_fetch_and_int",
      "scalanative_atomic_fetch_or_int",
      "scalanative_atomic_fetch_add_llong",
      "scalanative_atomic_exchange_int",
      "scalanative_atomic_exchange_llong",
      "scalanative_atomic_exchange_intptr",
      "_SM35scala.scalanative.runtime.LazyVals$D6objCASR_L16java.lang.ObjectL16java.lang.ObjectzEO"
    )

  private val helixDeadAfterThrowCallees: Set[String] = Set(
    "scalanative_throw",
    "_SM34scala.scalanative.runtime.package$D16throwNullPointernEO",
    "_SM34scala.scalanative.runtime.package$D14throwClassCastR_R_nEO",
    "_SM34scala.scalanative.runtime.package$D16throwOutOfBoundsiinEO",
    "_SM34scala.scalanative.runtime.package$D19throwDivisionByZeronEO",
    "_SM34scala.scalanative.runtime.package$D14throwUndefinednEO"
  )

  // Per-module statepoint intrinsic declarations
  private var gcStatepointDecl: ir.GlobalId = ir.GlobalId.None
  private var gcRelocateP1Decl: ir.GlobalId = ir.GlobalId.None
  private var helixStopThreadsDecl: ir.GlobalId = ir.GlobalId.None
  private var helixSafepointSlowDecl: ir.GlobalId = ir.GlobalId.None
  private var safepointColdBranchWeightsNode: ir.MetadataRef = ir.MetadataRef.None
  private val gcResultDecls = mutable.HashMap.empty[ir.TypeId, ir.GlobalId]
  private var gcNextStatepointId: Long = 2882400000L

  private def ensureHelixSafepointPollDecls(): Unit = {
    if (helixStopThreadsDecl.isNone) {
      helixStopThreadsDecl = moduleBuilder.variable(
        "HelixSynchronizer_stopThreads",
        types.i8,
        isConstant = false
      )
      moduleBuilder.place(helixStopThreadsDecl)
    }
    if (helixSafepointSlowDecl.isNone) {
      helixSafepointSlowDecl = moduleBuilder.function(
        "scalanative_GC_safepoint_slow",
        types.function(types.void, ir.TypeIds.empty, varargs = false)
      )
      moduleBuilder.place(helixSafepointSlowDecl)
    }
    if (safepointColdBranchWeightsNode.isNone) {
      safepointColdBranchWeightsNode = moduleBuilder.metadata.tuple(
        moduleBuilder.metadata.str("branch_weights"),
        moduleBuilder.metadata.value(ir.Value.const(constants.int(types.i32, 1L))),
        moduleBuilder.metadata.value(ir.Value.const(constants.int(types.i32, 100000L)))
      )
    }
  }

  private def ensureStatepointDecls(): Unit = {
    if (gcStatepointDecl.isNone) {
      gcStatepointDecl = moduleBuilder.function(
        "llvm.experimental.gc.statepoint.p0",
        types.function(
          types.token,
          new ir.TypeIds(Array(types.i64.raw, types.i32.raw, types.ptr.raw, types.i32.raw, types.i32.raw)),
          varargs = true
        )
      )
      moduleBuilder.place(gcStatepointDecl)
      gcRelocateP1Decl = moduleBuilder.function(
        "llvm.experimental.gc.relocate.p1",
        types.function(
          gcPtrType,
          new ir.TypeIds(Array(types.token.raw, types.i32.raw, types.i32.raw)),
          varargs = false
        )
      )
      moduleBuilder.place(gcRelocateP1Decl)
    }
  }

  private def gcResultSuffix(ty: ir.TypeId): String = types(ty) match {
    case ir.Type.Integer(bits) => s"i$bits"
    case ir.Type.Float         => "f32"
    case ir.Type.Double        => "f64"
    case ir.Type.Ptr(as)       => s"p${as.number}"
    case other                 => s"t${ty.raw}"
  }

  private def gcResultDecl(retTy: ir.TypeId): ir.GlobalId = {
    gcResultDecls.getOrElseUpdate(
      retTy, {
        val id = moduleBuilder.function(
          s"llvm.experimental.gc.result.${gcResultSuffix(retTy)}",
          types.function(retTy, new ir.TypeIds(Array(types.token.raw)), varargs = false)
        )
        moduleBuilder.place(id)
        id
      }
    )
  }

  // Per-function direct statepoint tracking state
  private var inDirectStatepointFn: Boolean = false
  private var inColdThrowStub: Boolean = false
  private var currentModuleId: String = "0"
  private val coldThrowStubs =
    mutable.LinkedHashMap.empty[String, (nir.Global.Member, nir.Type.Function, Seq[nir.Inst])]
  private val coldThrowStubMembers =
    mutable.HashMap.empty[nir.Global.Member, nir.Type.Function]

  private def emitColdThrowStubs(): Unit = {
    if (coldThrowStubs.nonEmpty) {
      inColdThrowStub = true
      try {
        coldThrowStubs.valuesIterator.foreach { case (stubMember, stubSig, stubInsts) =>
          val mn = mangled(stubMember)
          if (!generated.contains(mn)) {
            implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
            val stubDefn = nir.Defn.Define(
              nir.Attrs.None.withInlineHint(nir.Attr.NoInline),
              stubMember,
              stubSig,
              stubInsts
            )
            val id = genFunctionDefn(stubDefn, stubInsts, nir.Fresh(stubInsts), DebugInfo.empty)
            definedGlobals += id.raw
            generated += mn
          }
        }
      } finally {
        inColdThrowStub = false
        coldThrowStubs.clear()
        coldThrowStubMembers.clear()
      }
    }
  }

  private def tryOutlineColdThrow(cfg: CFG, insts: Seq[nir.Inst]): Option[Seq[nir.Inst]] = {
    if (!inDirectStatepointFn || inColdThrowStub) return None
    implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
    implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel

    val unwindTargets = mutable.HashSet.empty[nir.Local]
    cfg.all.foreach { b =>
      b.insts.foreach {
        case nir.Inst.Let(_, _, nir.Next.Unwind(_, nir.Next.Label(lbl, _))) =>
          unwindTargets += lbl
        case _ => ()
      }
    }

    def normVal(v: nir.Val, ren: mutable.HashMap[Long, Int]): String = v match {
      case nir.Val.Local(id, _) => s"%${ren(id.id)}"
      case other                => other.show
    }

    val rewrittenBlocks = mutable.HashMap.empty[nir.Local, Seq[nir.Inst]]

    cfg.all.foreach { b =>
      if (!b.isEntry && b.params.isEmpty && !unwindTargets.contains(b.id) && b.insts.length >= 3) {
        b.insts.last match {
          case _: nir.Inst.Unreachable =>
            val body = b.insts.init
            val defined = mutable.HashSet.empty[Long]
            var freePrim: Option[nir.Val.Local] = None
            var ok = true
            var nonLeafCalls = 0
            var endsWithThrow = false
            val ren = mutable.HashMap.empty[Long, Int]
            val keyBuf = new StringBuilder

            def valLocalsOk(v: nir.Val, defd: mutable.HashSet[Long]): Boolean = v match {
              case loc @ nir.Val.Local(id, ty) =>
                if (defd.contains(id.id)) true
                else if (ty.isInstanceOf[nir.Type.PrimitiveKind] && !isRefKindLocal(ty) && ty != nir.Type.Unit) {
                  freePrim match {
                    case None =>
                      freePrim = Some(loc)
                      ren(id.id) = ren.size
                      keyBuf.append(s"p:${ren(id.id)}:${ty.show};")
                      true
                    case Some(prev) if prev.id == id =>
                      true
                    case _ =>
                      false
                  }
                } else false
              case nir.Val.StructValue(vals)   => vals.forall(valLocalsOk(_, defd))
              case nir.Val.ArrayValue(_, vals) => vals.forall(valLocalsOk(_, defd))
              case _                           => true
            }

            var i = 0
            while (i < body.length && ok) {
              body(i) match {
                case nir.Inst.Let(id, op, nir.Next.None) =>
                  val isLast = i == body.length - 1
                  op match {
                    case call @ nir.Op.Call(ty, ptr @ nir.Val.Global(m: nir.Global.Member, _), args) =>
                      if (!args.forall(valLocalsOk(_, defined))) {
                        ok = false
                      } else {
                        val mn = mangled(m)
                        if (isLast) {
                          if (mn == "scalanative_throw") endsWithThrow = true
                          else ok = false
                        } else if (!isGcLeafCall(call, hasUnwind = false)) {
                          nonLeafCalls += 1
                        }
                        val nid = ren.size
                        ren(id.id) = nid
                        defined += id.id
                        keyBuf.append(s"c:$nid:${ty.show}:${mn}(")
                        args.foreach(a => keyBuf.append(normVal(a, ren)).append(','))
                        keyBuf.append(");")
                      }
                    case nir.Op.Conv(conv, ty, v) if valLocalsOk(v, defined) =>
                      val nid = ren.size
                      ren(id.id) = nid
                      defined += id.id
                      keyBuf.append(s"cv:$nid:${conv.show}:${ty.show}:${normVal(v, ren)};")
                    case nir.Op.Elem(ty, ptr, idxs)
                        if valLocalsOk(ptr, defined) && idxs.forall(valLocalsOk(_, defined)) =>
                      val nid = ren.size
                      ren(id.id) = nid
                      defined += id.id
                      keyBuf.append(s"e:$nid:${ty.show}:${normVal(ptr, ren)}[")
                      idxs.foreach(ix => keyBuf.append(normVal(ix, ren)).append(','))
                      keyBuf.append("];")
                    case nir.Op.Fieldstore(ty, obj, name, v)
                        if obj.isInstanceOf[nir.Val.Local] && valLocalsOk(obj, defined) && valLocalsOk(v, defined) =>
                      val nid = ren.size
                      ren(id.id) = nid
                      defined += id.id
                      keyBuf.append(s"fs:$nid:${ty.show}:${normVal(obj, ren)}.${name.show}=${normVal(v, ren)};")
                    case nir.Op.Store(ty, ptr, v, syncAttrs)
                        if ptr.isInstanceOf[nir.Val.Local] && valLocalsOk(ptr, defined) && valLocalsOk(v, defined) =>
                      val nid = ren.size
                      ren(id.id) = nid
                      defined += id.id
                      keyBuf.append(s"st:$nid:${ty.show}:${normVal(ptr, ren)}=${normVal(v, ren)}:${syncAttrs};")
                    case _ =>
                      ok = false
                  }
                case _ =>
                  ok = false
              }
              i += 1
            }

            if (ok && endsWithThrow && nonLeafCalls >= 2) {
              val key = keyBuf.toString
              val argsList: List[nir.Val] = freePrim.toList
              val paramTys: List[nir.Type] = freePrim.map(_.ty).toList
              val stubSig = nir.Type.Function(paramTys, nir.Type.Unit)
              val (stubMember, _, _) = coldThrowStubs.getOrElseUpdate(
                key, {
                  val idx = coldThrowStubs.size
                  val sym = s"__sn_cold_throw_${currentModuleId}_${idx}"
                  val member = nir.Global.Top(sym).member(nir.Sig.Extern(sym))
                  coldThrowStubMembers(member) = stubSig
                  val entryParams = freePrim.toList
                  val stubEntry = nir.Inst.Label(nir.Fresh(b.insts)(), entryParams)
                  val stubBody = stubEntry +: b.insts.toVector
                  (member, stubSig, stubBody)
                }
              )
              val callId = b.insts.head.asInstanceOf[nir.Inst.Let].id
              rewrittenBlocks(b.id) = Seq(
                nir.Inst.Let(
                  callId,
                  nir.Op.Call(
                    stubSig,
                    nir.Val.Global(stubMember, nir.Type.Ptr),
                    argsList
                  ),
                  nir.Next.None
                ),
                nir.Inst.Unreachable(nir.Next.None)
              )
            }
          case _ => ()
        }
      }
    }

    if (rewrittenBlocks.isEmpty) None
    else {
      val out = mutable.ArrayBuffer.empty[nir.Inst]
      out.sizeHint(insts.size)
      var idx = 0
      val n = insts.size
      while (idx < n) {
        insts(idx) match {
          case lbl @ nir.Inst.Label(id, _) if rewrittenBlocks.contains(id) =>
            out += lbl
            out ++= rewrittenBlocks(id)
            idx += 1
            while (idx < n && !insts(idx).isInstanceOf[nir.Inst.Label]) {
              idx += 1
            }
          case other =>
            out += other
            idx += 1
        }
      }
      Some(out.toSeq)
    }
  }
  private var spLiveIn = mutable.HashMap.empty[nir.Local, mutable.LinkedHashSet[Long]]
  private var spCallLive = new java.util.IdentityHashMap[nir.Inst.Let, Array[Long]]()
  private var spCallNormalLive = new java.util.IdentityHashMap[nir.Inst.Let, Array[Long]]()
  private var spCallUnwindLive = new java.util.IdentityHashMap[nir.Inst.Let, Array[Long]]()
  private var spDeadAfterThrow = new java.util.IdentityHashMap[nir.Inst.Let, java.lang.Boolean]()
  private var spRelocatedIds = mutable.LinkedHashSet.empty[Long]
  private var spRefTypes = mutable.LongMap.empty[ir.TypeId]
  private var spDerivedBase = mutable.LongMap.empty[Long]
  private var spNonHeapIds = mutable.HashSet.empty[Long]
  private var spLocalDerivedElem = mutable.LongMap.empty[(Long, nir.Type, Seq[nir.Val])]
  private var spLocalDerivedVal = mutable.LongMap.empty[ir.Value]
  private val spElemAs1 = mutable.LongMap.empty[ir.Value]
  private val spElemNonMemOnly = mutable.LongMap.empty[Boolean]
  private val spDeferredCastCandidates = mutable.LongMap.empty[Boolean]
  private val spDeferredCastAs1 = mutable.LongMap.empty[ir.Value]
  private def isColdBarrierCallee(ptr: nir.Val): Boolean = ptr match {
    case nir.Val.Global(m: nir.Global.Member, _) =>
      helix.isColdSlowPathSymbol(mangled(m))
    case _ => false
  }

  private def spElemAs1OrValue(ptr: nir.Val): ir.Value = ptr match {
    case nir.Val.Local(pid, nir.Type.Ptr) if inDirectStatepointFn =>
      spElemAs1.getOrElse(pid.id, spDeferredCastAs1.getOrElse(pid.id, value(ptr)))
    case _ => value(ptr)
  }

  private def spComputeElemNonMemOnly(cfg: CFG): Unit = {
    spElemNonMemOnly.clear()
    spDeferredCastCandidates.clear()
    val defBlock = mutable.LongMap.empty[Int]
    val defIdx = mutable.LongMap.empty[Int]
    val convDefBlock = mutable.LongMap.empty[Int]
    val convDefIdx = mutable.LongMap.empty[Int]
    val blockFirstCallIdx = new Array[Int](cfg.all.size)
    val blockLastCallIdx = new Array[Int](cfg.all.size)
    val blockHasNonBarrierCall = new Array[Boolean](cfg.all.size)
    val blockToIdx = mutable.AnyRefMap.empty[Block, Int]
    var bIdx = 0
    while (bIdx < cfg.all.size) {
      val b = cfg.all(bIdx)
      blockToIdx(b) = bIdx
      var firstCall = Int.MaxValue
      var lastCall = -1
      var hasNonBarrierCall = false
      var i = 0
      while (i < b.insts.size) {
        b.insts(i) match {
          case nir.Inst.Let(id, _: nir.Op.Elem, _) =>
            defBlock(id.id) = bIdx
            defIdx(id.id) = i
          case nir.Inst.Let(
                id,
                nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, nir.Val.Local(_, srcTy)),
                _
              ) if isRefKindLocal(srcTy) =>
            convDefBlock(id.id) = bIdx
            convDefIdx(id.id) = i
            spDeferredCastCandidates(id.id) = true
          case nir.Inst.Let(_, c: nir.Op.Call, _) =>
            if (firstCall == Int.MaxValue) firstCall = i
            lastCall = i
            if (!isColdBarrierCallee(c.ptr)) hasNonBarrierCall = true
          case _ => ()
        }
        i += 1
      }
      blockFirstCallIdx(bIdx) = firstCall
      blockLastCallIdx(bIdx) = lastCall
      blockHasNonBarrierCall(bIdx) = hasNonBarrierCall
      bIdx += 1
    }
    if (defBlock.isEmpty && convDefBlock.isEmpty) return

    val elemSeenColdBarrier = mutable.LongMap.empty[Boolean]
    val convSeenColdBarrier = mutable.LongMap.empty[Boolean]
    val elemBadForDefer = mutable.LongMap.empty[Boolean]
    val convBadForDefer = mutable.LongMap.empty[Boolean]

    def markNonMem(v: nir.Val): Unit = v match {
      case nir.Val.Local(id, _) =>
        if (defBlock.contains(id.id)) {
          spElemNonMemOnly(id.id) = true
          elemBadForDefer(id.id) = true
        }
        if (convDefBlock.contains(id.id)) {
          convBadForDefer(id.id) = true
        }
      case nir.Val.StructValue(vs) => vs.foreach(markNonMem)
      case nir.Val.ArrayValue(_, vs) => vs.foreach(markNonMem)
      case _ => ()
    }

    def checkColdBarrierArg(v: nir.Val, useBlock: Int, useIdx: Int, lastCallIdxInBlock: Int): Unit = v match {
      case nir.Val.Local(id, _) =>
        val eb = defBlock.getOrElse(id.id, -1)
        if (eb >= 0) {
          elemSeenColdBarrier(id.id) = true
          val dIdx = defIdx(id.id)
          val sameBlockSafe = eb == useBlock && lastCallIdxInBlock < dIdx
          val predSafe =
            eb != useBlock &&
              cfg.all(useBlock).inEdges.size == 1 &&
              cfg.all(useBlock).inEdges(0).from.eq(cfg.all(eb)) &&
              blockLastCallIdx(eb) < dIdx &&
              lastCallIdxInBlock < 0
          if (!sameBlockSafe && !predSafe) {
            elemBadForDefer(id.id) = true
            spElemNonMemOnly(id.id) = true
          }
        }
        val cb = convDefBlock.getOrElse(id.id, -1)
        if (cb >= 0) {
          convSeenColdBarrier(id.id) = true
          val dIdx = convDefIdx(id.id)
          val sameBlockSafe = cb == useBlock && lastCallIdxInBlock < dIdx
          val defB = cfg.all(cb)
          val useB = cfg.all(useBlock)
          val oneHopSafe =
            cb != useBlock &&
              useB.inEdges.size == 1 &&
              useB.inEdges(0).from.eq(defB) &&
              blockLastCallIdx(cb) < dIdx &&
              lastCallIdxInBlock < 0
          val twoHopSafe =
            cb != useBlock &&
              useB.inEdges.size == 1 &&
              blockLastCallIdx(cb) < dIdx &&
              lastCallIdxInBlock < 0 && {
                val mid = useB.inEdges(0).from
                val midIdx = blockToIdx.getOrElse(mid, -1)
                midIdx >= 0 &&
                  mid.inEdges.size == 1 &&
                  mid.inEdges(0).from.eq(defB) &&
                  blockLastCallIdx(midIdx) < 0
              }
          if (!sameBlockSafe && !oneHopSafe && !twoHopSafe) {
            convBadForDefer(id.id) = true
          }
        }
      case _ => ()
    }

    def isBarrierDiamondSafe(db: Int, dIdx: Int, useBlock: Int): Boolean = {
      if (db == useBlock || blockLastCallIdx(db) >= dIdx) return false
      val defB = cfg.all(db)
      val useB = cfg.all(useBlock)
      if (useB.inEdges.isEmpty || useB.inEdges.size > 4) return false
      var k = 0
      while (k < useB.inEdges.size) {
        val pred = useB.inEdges(k).from
        if (!pred.eq(defB)) {
          val pIdx = blockToIdx.getOrElse(pred, -1)
          if (
            pIdx < 0 ||
            blockHasNonBarrierCall(pIdx) ||
            pred.inEdges.size != 1 ||
            !pred.inEdges(0).from.eq(defB)
          ) return false
        }
        k += 1
      }
      true
    }

    def checkMemPtr(v: nir.Val, bIdx: Int, hasCallBetween: Boolean, lastCallIdxInBlock: Int): Unit = v match {
      case nir.Val.Local(id, _) =>
        val db = defBlock.getOrElse(id.id, -1)
        if (db >= 0 && (db != bIdx || hasCallBetween)) {
          val dIdx = defIdx(id.id)
          val diamondOk = db != bIdx && lastCallIdxInBlock < 0 && isBarrierDiamondSafe(db, dIdx, bIdx)
          if (!diamondOk) {
            spElemNonMemOnly(id.id) = true
            elemBadForDefer(id.id) = true
          }
        }
      case _ => ()
    }

    def checkNullCompArg(v: nir.Val, bIdx: Int, lastCallIdxInBlock: Int): Unit = v match {
      case nir.Val.Local(id, _) =>
        if (defBlock.contains(id.id)) {
          spElemNonMemOnly(id.id) = true
          elemBadForDefer(id.id) = true
        }
        val cb = convDefBlock.getOrElse(id.id, -1)
        if (cb >= 0) {
          val dIdx = convDefIdx(id.id)
          if (cb != bIdx || lastCallIdxInBlock >= dIdx) {
            convBadForDefer(id.id) = true
          }
        }
      case _ => ()
    }

    def markNext(n: nir.Next): Unit = n match {
      case nir.Next.Label(_, args) => args.foreach(markNonMem)
      case nir.Next.Case(v, next) => markNonMem(v); markNext(next)
      case nir.Next.Unwind(exc, next) => markNonMem(exc); markNext(next)
      case _ => ()
    }

    bIdx = 0
    while (bIdx < cfg.all.size) {
      val b = cfg.all(bIdx)
      var lastCallIdx = -1
      var i = 0
      while (i < b.insts.size) {
        b.insts(i) match {
          case nir.Inst.Let(_, op, unwind) =>
            markNext(unwind)
            op match {
              case nir.Op.Load(_, ptr, _) =>
                val dIdx = ptr match {
                  case nir.Val.Local(pid, _) => defIdx.getOrElse(pid.id, -1)
                  case _ => -1
                }
                checkMemPtr(ptr, bIdx, lastCallIdx > dIdx, lastCallIdx)
              case nir.Op.Store(_, ptr, v, _) =>
                val dIdx = ptr match {
                  case nir.Val.Local(pid, _) => defIdx.getOrElse(pid.id, -1)
                  case _ => -1
                }
                checkMemPtr(ptr, bIdx, lastCallIdx > dIdx, lastCallIdx)
                markNonMem(v)
              case nir.Op.Elem(_, ptr, indexes) =>
                val dIdx = ptr match {
                  case nir.Val.Local(pid, _) => defIdx.getOrElse(pid.id, -1)
                  case _ => -1
                }
                checkMemPtr(ptr, bIdx, lastCallIdx > dIdx, lastCallIdx)
                indexes.foreach(markNonMem)
              case nir.Op.Call(_, ptr, args) =>
                markNonMem(ptr)
                if (isColdBarrierCallee(ptr)) {
                  args.foreach(a => checkColdBarrierArg(a, bIdx, i, lastCallIdx))
                } else {
                  args.foreach(markNonMem)
                }
                lastCallIdx = i
              case nir.Op.Bin(_, _, l, r) =>
                markNonMem(l); markNonMem(r)
              case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, nir.Type.Ptr, l, nir.Val.Null) =>
                checkNullCompArg(l, bIdx, lastCallIdx)
              case nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, nir.Type.Ptr, nir.Val.Null, r) =>
                checkNullCompArg(r, bIdx, lastCallIdx)
              case nir.Op.Comp(_, _, l, r) =>
                markNonMem(l); markNonMem(r)
              case nir.Op.Conv(nir.Conv.Ptrtoint, _, v) =>
                val dIdx = v match {
                  case nir.Val.Local(vid, _) => defIdx.getOrElse(vid.id, -1)
                  case _ => -1
                }
                checkMemPtr(v, bIdx, lastCallIdx > dIdx, lastCallIdx)
                v match {
                  case nir.Val.Local(vid, _) if convDefBlock.contains(vid.id) =>
                    convBadForDefer(vid.id) = true
                  case _ => ()
                }
              case nir.Op.Conv(_, _, v) =>
                markNonMem(v)
              case nir.Op.Extract(aggr, _) =>
                markNonMem(aggr)
              case nir.Op.Insert(aggr, v, _) =>
                markNonMem(aggr); markNonMem(v)
              case nir.Op.Copy(v) =>
                markNonMem(v)
              case nir.Op.Stackalloc(_, n) =>
                markNonMem(n)
              case nir.Op.Arrayload(_, arr, idx) =>
                markNonMem(arr); markNonMem(idx)
              case nir.Op.Arraystore(_, arr, idx, v) =>
                markNonMem(arr); markNonMem(idx); markNonMem(v)
              case nir.Op.Arraylength(arr) =>
                markNonMem(arr)
              case nir.Op.Fieldload(_, obj, _) =>
                markNonMem(obj)
              case nir.Op.Fieldstore(_, obj, _, v) =>
                markNonMem(obj); markNonMem(v)
              case nir.Op.Field(obj, _) =>
                markNonMem(obj)
              case nir.Op.Is(_, v) =>
                markNonMem(v)
              case nir.Op.As(_, v) =>
                markNonMem(v)
              case nir.Op.Box(_, v) =>
                markNonMem(v)
              case nir.Op.Unbox(_, v) =>
                markNonMem(v)
              case nir.Op.Varload(slot) =>
                markNonMem(slot)
              case nir.Op.Varstore(slot, v) =>
                markNonMem(slot); markNonMem(v)
              case nir.Op.Method(obj, _) =>
                markNonMem(obj)
              case nir.Op.Dynmethod(obj, _) =>
                markNonMem(obj)
              case nir.Op.SizeOf(_) | nir.Op.AlignmentOf(_) | nir.Op.Module(_) |
                   nir.Op.Classalloc(_, _) | nir.Op.Var(_) |
                   nir.Op.Fence(_) => ()
              case _ => ()
            }
          case nir.Inst.Ret(v) => markNonMem(v)
          case nir.Inst.Throw(v, unwind) => markNonMem(v); markNext(unwind)
          case nir.Inst.Jump(next) => markNext(next)
          case nir.Inst.If(cond, thenp, elsep) =>
            markNonMem(cond); markNext(thenp); markNext(elsep)
          case nir.Inst.Switch(scrut, default, cases) =>
            markNonMem(scrut); markNext(default); cases.foreach(markNext)
          case _ => ()
        }
        i += 1
      }
      bIdx += 1
    }
    spDeferredCastCandidates.clear()
    elemSeenColdBarrier.foreach { case (id, _) =>
      if (!elemBadForDefer.contains(id)) spDeferredCastCandidates(id) = true
    }
    convSeenColdBarrier.foreach { case (id, _) =>
      if (!convBadForDefer.contains(id)) spDeferredCastCandidates(id) = true
    }
  }
  private var spCurrentRef = mutable.LongMap.empty[ir.Value]
  private var spBlockExitRef = mutable.HashMap.empty[Int, mutable.LongMap[ir.Value]]
  private var spExtraSplits = mutable.HashMap.empty[Long, Int]
  private var spInvokeLive = mutable.LongMap.empty[Array[Long]]
  private var spInvokeLiveSlots = mutable.LongMap.empty[Array[Int]]
  private var spInvokeBaseSlots = mutable.LongMap.empty[Array[Int]]
  private var spInvokeEntryRefs = mutable.LongMap.empty[mutable.LongMap[ir.Value]]
  private var spPhis = mutable.ArrayBuffer.empty[(Block, Long, ir.LocalId)]
  private var spNirRefPhis = mutable.ArrayBuffer.empty[(Block, Int, ir.LocalId, ir.TypeId)]
  private var spNextInstIsUnreachable: Boolean = false

  private def isRefKindLocal(ty: nir.Type): Boolean =
    ty.isInstanceOf[nir.Type.RefKind] && ty != nir.Type.Unit

  private def canonicalRefId(id: Long): Long = {
    var cur = id
    var guard = 0
    while (guard < 64) {
      val c = copies.getOrNull(cur)
      c match {
        case nir.Val.Local(next, _) => cur = next.id
        case _                      => return cur
      }
      guard += 1
    }
    cur
  }

  private def collectRefUsesInVal(v: nir.Val, dst: mutable.Set[Long]): Unit = v match {
    case nir.Val.Local(id, ty) if isRefKindLocal(ty) =>
      val canon = canonicalRefId(id.id)
      dst += canon
      if (!spRefTypes.contains(canon)) spRefTypes(canon) = gcPtrType
    case nir.Val.Local(id, nir.Type.Ptr) =>
      val canon = canonicalRefId(id.id)
      val baseOpt = spDerivedBase.get(canon)
      if (baseOpt.isDefined) {
        val baseId = baseOpt.get
        dst += baseId
        if (!spRefTypes.contains(baseId)) spRefTypes(baseId) = gcPtrType
        if (!spNonHeapIds.contains(baseId)) {
          dst += canon
        }
      }
    case nir.Val.StructValue(vs)   => vs.foreach(collectRefUsesInVal(_, dst))
    case nir.Val.ArrayValue(_, vs) => vs.foreach(collectRefUsesInVal(_, dst))
    case _                         => ()
  }

  private def collectRefUsesInOp(op: nir.Op, dst: mutable.Set[Long]): Unit = op match {
    case nir.Op.Call(_, ptr, args) =>
      collectRefUsesInVal(ptr, dst)
      args.foreach(collectRefUsesInVal(_, dst))
    case nir.Op.Load(_, ptr, _) =>
      collectRefUsesInVal(ptr, dst)
    case nir.Op.Store(_, ptr, v, _) =>
      collectRefUsesInVal(ptr, dst)
      collectRefUsesInVal(v, dst)
    case nir.Op.Elem(_, ptr, idxs) =>
      collectRefUsesInVal(ptr, dst)
      idxs.foreach(collectRefUsesInVal(_, dst))
    case nir.Op.Extract(aggr, _) =>
      collectRefUsesInVal(aggr, dst)
    case nir.Op.Insert(aggr, v, _) =>
      collectRefUsesInVal(aggr, dst)
      collectRefUsesInVal(v, dst)
    case nir.Op.Bin(_, _, l, r) =>
      collectRefUsesInVal(l, dst)
      collectRefUsesInVal(r, dst)
    case nir.Op.Comp(_, _, l, r) =>
      collectRefUsesInVal(l, dst)
      collectRefUsesInVal(r, dst)
    case nir.Op.Conv(_, _, v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.Copy(v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.As(_, v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.Is(_, v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.Fieldload(_, obj, _) =>
      collectRefUsesInVal(obj, dst)
    case nir.Op.Fieldstore(_, obj, _, v) =>
      collectRefUsesInVal(obj, dst)
      collectRefUsesInVal(v, dst)
    case nir.Op.Field(obj, _) =>
      collectRefUsesInVal(obj, dst)
    case nir.Op.Method(obj, _) =>
      collectRefUsesInVal(obj, dst)
    case nir.Op.Dynmethod(obj, _) =>
      collectRefUsesInVal(obj, dst)
    case nir.Op.Arrayload(_, arr, idx) =>
      collectRefUsesInVal(arr, dst)
      collectRefUsesInVal(idx, dst)
    case nir.Op.Arraystore(_, arr, idx, v) =>
      collectRefUsesInVal(arr, dst)
      collectRefUsesInVal(idx, dst)
      collectRefUsesInVal(v, dst)
    case nir.Op.Arraylength(arr) =>
      collectRefUsesInVal(arr, dst)
    case nir.Op.Box(_, v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.Unbox(_, v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.Varload(v) =>
      collectRefUsesInVal(v, dst)
    case nir.Op.Varstore(slot, v) =>
      collectRefUsesInVal(slot, dst)
      collectRefUsesInVal(v, dst)
    case _ => ()
  }

  private def collectRefUsesInNext(next: nir.Next, dst: mutable.Set[Long]): Unit = next match {
    case nir.Next.Label(_, args)     => args.foreach(collectRefUsesInVal(_, dst))
    case nir.Next.Case(_, n)         => collectRefUsesInNext(n, dst)
    case nir.Next.Unwind(_, n)       => collectRefUsesInNext(n, dst)
    case _                           => ()
  }

  private def resolveCalleePtr(v: nir.Val): nir.Val = {
    var cur = v
    var steps = 0
    while (steps < 16) {
      cur match {
        case nir.Val.Local(id, _) =>
          val next = copies.getOrNull(id.id)
          if (next == null) return cur
          cur = next
        case _ => return cur
      }
      steps += 1
    }
    cur
  }

  private def calleeMangledName(call: nir.Op.Call): Option[String] = resolveCalleePtr(call.ptr) match {
    case nir.Val.Global(m: nir.Global.Member, _) => Some(mangled(m))
    case _                                       => None
  }

  private def isGcLeafCall(call: nir.Op.Call, hasUnwind: Boolean = false): Boolean = resolveCalleePtr(call.ptr) match {
    case Lower.GCYield =>
      !(inDirectStatepointFn && !useGCYieldPointTraps && platform.isMultithreadingEnabled)
    case Lower.HelixPushStackRoots | Lower.HelixPopStackRoots => true
    case nir.Val.Global(m: nir.Global.Member, _) =>
      val n = mangled(m)
      n.startsWith("llvm.") ||
        helixGcLeafCallees.contains(n) ||
        AbstractCodeGen.helixPureLeafCallees.contains(m) ||
        (!hasUnwind && (
          AbstractCodeGen.helixThrowOnlyLeafCallees.contains(m) ||
          helixVerifiedThrowOnlyLeafCallees.contains(n)
        ))
    case _ => false
  }

  private def isDeadAfterThrowCall(call: nir.Op.Call, nextIsUnreach: Boolean): Boolean =
    nextIsUnreach && calleeMangledName(call).exists { n =>
      helixDeadAfterThrowCallees.contains(n) || n.startsWith("__sn_cold_throw_")
    }

  private def spComputeLiveness(cfg: CFG): Unit = {
    spLiveIn.clear()
    spCallLive.clear()
    spCallNormalLive.clear()
    spCallUnwindLive.clear()
    spDeadAfterThrow.clear()
    spRelocatedIds.clear()
    spRefTypes.clear()
    spDerivedBase.clear()
    spNonHeapIds.clear()
    spLocalDerivedElem.clear()
    spLocalDerivedVal.clear()
    spCurrentRef.clear()
    spBlockExitRef.clear()
    spExtraSplits.clear()
    spInvokeLive.clear()
    spInvokeLiveSlots.clear()
    spInvokeBaseSlots.clear()
    spInvokeEntryRefs.clear()
    spPhis.clear()
    spNirRefPhis.clear()

    val blocks = cfg.all
    val liveOutMap = mutable.HashMap.empty[nir.Local, mutable.LinkedHashSet[Long]]
    val blockMap = mutable.HashMap.empty[nir.Local, Block]
    blocks.foreach { b =>
      blockMap(b.id) = b
      spLiveIn(b.id) = mutable.LinkedHashSet.empty[Long]
      liveOutMap(b.id) = mutable.LinkedHashSet.empty[Long]
      b.params.foreach {
        case nir.Val.Local(id, ty) if isRefKindLocal(ty) =>
          spRefTypes(id.id) = gcPtrType
        case _ => ()
      }
      b.insts.foreach {
        case nir.Inst.Let(id, op, _) if isRefKindLocal(op.resty) =>
          spRefTypes(id.id) = gcPtrType
        case nir.Inst.Let(_, _, nir.Next.Unwind(nir.Val.Local(exc, ty), _)) if isRefKindLocal(ty) =>
          spRefTypes(exc.id) = gcPtrType
        case _ => ()
      }
    }

    // Identify locals strictly derived from Op.Stackalloc (through Copy,
    // Conv.Bitcast, As, and block-arg Phis where all incoming values are
    // stackalloc-derived) so they are never placed in gc-live or gc.relocate.
    val blockParamsMap = mutable.HashMap.empty[nir.Local, Seq[nir.Val.Local]]
    val incomingArgsMap = mutable.HashMap.empty[(nir.Local, Int), mutable.ArrayBuffer[nir.Val]]
    blocks.foreach { b =>
      blockParamsMap(b.id) = b.params
      b.outEdges.foreach { e =>
        e.next match {
          case nir.Next.Label(tid, args) =>
            args.zipWithIndex.foreach {
              case (arg, idx) =>
                incomingArgsMap.getOrElseUpdate((tid, idx), mutable.ArrayBuffer.empty) += arg
            }
          case _ => ()
        }
      }
    }
    var nonHeapChanged = true
    while (nonHeapChanged) {
      nonHeapChanged = false
      blocks.foreach { b =>
        b.params.zipWithIndex.foreach {
          case (param, idx) =>
            val pid = canonicalRefId(param.id.id)
            if (!spNonHeapIds.contains(pid)) {
              incomingArgsMap.get((b.id, idx)).foreach { args =>
                if (args.nonEmpty && args.forall {
                      case nir.Val.Local(aid, _) => spNonHeapIds.contains(canonicalRefId(aid.id))
                      case _                     => false
                    }) {
                  spNonHeapIds += pid
                  nonHeapChanged = true
                }
              }
            }
        }
        b.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            val cid = canonicalRefId(id.id)
            if (!spNonHeapIds.contains(cid)) {
              val isNonHeap = op match {
                case _: nir.Op.Stackalloc => true
                case nir.Op.Copy(nir.Val.Local(srcId, _)) =>
                  spNonHeapIds.contains(canonicalRefId(srcId.id))
                case nir.Op.Conv(nir.Conv.Bitcast, _, nir.Val.Local(srcId, _)) =>
                  spNonHeapIds.contains(canonicalRefId(srcId.id))
                case nir.Op.As(_, nir.Val.Local(srcId, _)) =>
                  spNonHeapIds.contains(canonicalRefId(srcId.id))
                case _ => false
              }
              if (isNonHeap) {
                spNonHeapIds += cid
                nonHeapChanged = true
              }
            }
          case _ => ()
        }
      }
    }

    // Populate spDerivedBase(derivedPtrId -> baseRefCanonId) for Elem/Copy/Bitcast
    // chains originating from RefKind values so any live derived Type.Ptr keeps
    // its base object alive in gc-live across non-leaf statepoints.
    var derivedChanged = true
    while (derivedChanged) {
      derivedChanged = false
      blocks.foreach { b =>
        b.insts.foreach {
          case nir.Inst.Let(id, op, _) =>
            val canonId = canonicalRefId(id.id)
            if (!spDerivedBase.contains(canonId)) {
              val foundBase: Long = op match {
                case nir.Op.Elem(_, nir.Val.Local(ptrId, ptrTy), _) =>
                  if (isRefKindLocal(ptrTy)) canonicalRefId(ptrId.id)
                  else if (ptrTy == nir.Type.Ptr) spDerivedBase.getOrElse(canonicalRefId(ptrId.id), -1L)
                  else -1L
                case nir.Op.Copy(nir.Val.Local(srcId, nir.Type.Ptr)) =>
                  spDerivedBase.getOrElse(canonicalRefId(srcId.id), -1L)
                case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, nir.Val.Local(srcId, srcTy)) =>
                  if (isRefKindLocal(srcTy)) canonicalRefId(srcId.id)
                  else if (srcTy == nir.Type.Ptr) spDerivedBase.getOrElse(canonicalRefId(srcId.id), -1L)
                  else -1L
                case _ => -1L
              }
              if (foundBase >= 0L) {
                spDerivedBase(canonId) = foundBase
                if (!spRefTypes.contains(foundBase)) spRefTypes(foundBase) = gcPtrType
                derivedChanged = true
              }
            }
          case _ => ()
        }
      }
    }

    def succBlockNames(b: Block): Seq[nir.Local] = {
      val buf = mutable.ArrayBuffer.empty[nir.Local]
      b.outEdges.foreach { e =>
        e.next match {
          case nir.Next.Label(id, _)        => buf += id
          case nir.Next.Case(_, nir.Next.Label(id, _)) => buf += id
          case nir.Next.Unwind(_, nir.Next.Label(id, _)) => buf += id
          case _ => ()
        }
      }
      buf.toSeq
    }

    var changed = true
    while (changed) {
      changed = false
      var bi = blocks.size - 1
      while (bi >= 0) {
        val b = blocks(bi)
        val liveOut = liveOutMap(b.id)
        val newOut = mutable.LinkedHashSet.empty[Long]
        b.outEdges.foreach { e =>
          e.next match {
            case nir.Next.Label(id, _) =>
              newOut ++= spLiveIn.getOrElse(id, Nil)
            case nir.Next.Case(_, nir.Next.Label(id, _)) =>
              newOut ++= spLiveIn.getOrElse(id, Nil)
            case nir.Next.Unwind(nir.Val.Local(exc, _), nir.Next.Label(id, _)) =>
              val succIn = spLiveIn.getOrElse(id, Nil)
              succIn.foreach { r =>
                if (r != exc.id) newOut += r
              }
            case _ => ()
          }
        }
        val live = newOut.clone()
        val insts = b.insts
        var ii = insts.size - 1
        while (ii >= 0) {
          insts(ii) match {
            case nir.Inst.Ret(v) =>
              collectRefUsesInVal(v, live)
            case nir.Inst.Jump(next) =>
              collectRefUsesInNext(next, live)
            case nir.Inst.If(cond, thenp, elsep) =>
              collectRefUsesInVal(cond, live)
              collectRefUsesInNext(thenp, live)
              collectRefUsesInNext(elsep, live)
            case nir.Inst.Switch(scrut, default, cases) =>
              collectRefUsesInVal(scrut, live)
              collectRefUsesInNext(default, live)
              cases.foreach(collectRefUsesInNext(_, live))
            case nir.Inst.Throw(v, unwind) =>
              collectRefUsesInVal(v, live)
              collectRefUsesInNext(unwind, live)
            case nir.Inst.Let(id, op, unwind) =>
              live -= id.id
              unwind match {
                case nir.Next.Unwind(nir.Val.Local(exc, _), next) =>
                  collectRefUsesInNext(next, live)
                  live -= exc.id
                case _ => ()
              }
              collectRefUsesInOp(op, live)
            case _ => ()
          }
          ii -= 1
        }
        b.params.foreach(p => live -= p.id.id)
        if (newOut.size != liveOut.size || !newOut.forall(liveOut.contains)) {
          liveOutMap(b.id) = newOut
          changed = true
        }
        val oldIn = spLiveIn(b.id)
        if (live.size != oldIn.size || !live.forall(oldIn.contains)) {
          spLiveIn(b.id) = live
          changed = true
        }
        bi -= 1
      }
    }

    // Final backward pass to record exact per-call live sets.
    // Seed `live` from non-Unwind successors only so landing-pad-only values
    // never leak into `spCallNormalLive` (each Unwind edge is added explicitly
    // into `unwindLive` / `live` at its Let/Throw site below).
    blocks.foreach { b =>
      val live = mutable.LinkedHashSet.empty[Long]
      b.outEdges.foreach { e =>
        e.next match {
          case nir.Next.Label(id, _) =>
            live ++= spLiveIn.getOrElse(id, Nil)
          case nir.Next.Case(_, nir.Next.Label(id, _)) =>
            live ++= spLiveIn.getOrElse(id, Nil)
          case _ => ()
        }
      }
      val insts = b.insts
      var ii = insts.size - 1
      while (ii >= 0) {
        insts(ii) match {
          case _: nir.Inst.Unreachable =>
            live.clear()
          case nir.Inst.Ret(v) =>
            collectRefUsesInVal(v, live)
          case nir.Inst.Jump(next) =>
            collectRefUsesInNext(next, live)
          case nir.Inst.If(cond, thenp, elsep) =>
            collectRefUsesInVal(cond, live)
            collectRefUsesInNext(thenp, live)
            collectRefUsesInNext(elsep, live)
          case nir.Inst.Switch(scrut, default, cases) =>
            collectRefUsesInVal(scrut, live)
            collectRefUsesInNext(default, live)
            cases.foreach(collectRefUsesInNext(_, live))
          case nir.Inst.Throw(v, unwind) =>
            unwind match {
              case nir.Next.Unwind(nir.Val.Local(exc, _), next @ nir.Next.Label(nid, _)) =>
                spLiveIn.getOrElse(nid, Nil).foreach { r =>
                  if (r != exc.id) live += r
                }
                collectRefUsesInNext(next, live)
                live -= exc.id
              case _ => ()
            }
            collectRefUsesInVal(v, live)
          case let @ nir.Inst.Let(id, op, unwind) =>
            live -= id.id
            val unwindLive = mutable.LinkedHashSet.empty[Long]
            unwind match {
              case nir.Next.Unwind(nir.Val.Local(exc, _), next @ nir.Next.Label(nid, _)) =>
                spLiveIn.getOrElse(nid, Nil).foreach { r =>
                  if (r != exc.id) unwindLive += r
                }
                collectRefUsesInNext(next, unwindLive)
                unwindLive -= exc.id
              case _ => ()
            }
            op match {
              case call: nir.Op.Call =>
                val nextUnreach = (ii + 1 < insts.size) && insts(ii + 1).isInstanceOf[nir.Inst.Unreachable]
                val deadThrow = (unwind eq nir.Next.None) && isDeadAfterThrowCall(call, nextUnreach)
                if (deadThrow) {
                  spDeadAfterThrow.put(let, java.lang.Boolean.TRUE)
                } else if (!isGcLeafCall(call, hasUnwind = (unwind ne nir.Next.None))) {
                  val across = live.clone()
                  across ++= unwindLive
                  val arr = across.toArray.sorted
                  spCallLive.put(let, arr)
                  if (unwind ne nir.Next.None) {
                    spCallNormalLive.put(let, live.toArray.sorted)
                    spCallUnwindLive.put(let, unwindLive.toArray.sorted)
                  }
                  arr.foreach(spRelocatedIds += _)
                  if (call.ptr == Lower.GCYield && !useGCYieldPointTraps && platform.isMultithreadingEnabled && unwind == nir.Next.None) {
                    val bId = b.id.id
                    spExtraSplits(bId) = spExtraSplits.getOrElse(bId, 0) + 1
                  }
                }
              case _ => ()
            }
            live ++= unwindLive
            collectRefUsesInOp(op, live)
          case _ => ()
        }
        ii -= 1
      }
    }
  }

  protected[llvm] def emitLandingPadRelocates(excname: nir.Local, lpToken: ir.Value): Unit = {
    if (!inDirectStatepointFn) return
    val live = spInvokeLive.getOrElse(excname.id, Array.emptyLongArray)
    val slots = spInvokeLiveSlots.getOrElse(excname.id, Array.emptyIntArray)
    val baseSlots = spInvokeBaseSlots.getOrElse(excname.id, Array.emptyIntArray)
    val entryRefs = spInvokeEntryRefs.getOrElse(excname.id, mutable.LongMap.empty[ir.Value])
    val newRefs = entryRefs.clone()
    var maxSlot = -1
    var si = 0
    while (si < slots.length) {
      if (slots(si) > maxSlot) maxSlot = slots(si)
      si += 1
    }
    val slotRelocs = if (maxSlot >= 0) new Array[ir.LocalId](maxSlot + 1) else Array.empty[ir.LocalId]
    val slotDone = if (maxSlot >= 0) new Array[Boolean](maxSlot + 1) else Array.empty[Boolean]
    var i = 0
    while (i < live.length) {
      val slot = slots(i)
      if (slot >= 0) {
        if (!slotDone(slot)) {
          val baseSlot = if (i < baseSlots.length && baseSlots(i) >= 0) baseSlots(i) else slot
          val rel = freshLocal(gcPtrType)
          functionBuilder.call(
            gcRelocateP1Decl,
            ir.Values(
              lpToken,
              ir.Value.const(constants.int(types.i32, baseSlot)),
              ir.Value.const(constants.int(types.i32, slot))
            ),
            rel
          )
          slotRelocs(slot) = rel
          slotDone(slot) = true
        }
        newRefs(live(i)) = ir.Value.local(slotRelocs(slot))
      }
      i += 1
    }
    spCurrentRef = newRefs
  }

  protected[llvm] def recordLandingPadExit(excname: nir.Local, excsucc: ir.BlockId, excLocal: ir.LocalId): Unit = {
    if (!inDirectStatepointFn) return
    spCurrentRef(excname.id) = ir.Value.local(excLocal)
    spBlockExitRef(excsucc.raw) = spCurrentRef.clone()
  }

  private def patchDirectStatepointPhis(): Unit = {
    if (!inDirectStatepointFn) return
    spCurrentRef.clear()
    spPhis.foreach { case (block, r, phiLocal) =>
      val edges = block.inEdges
      val vals = new Array[Int](edges.size)
      val preds = new Array[Int](edges.size)
      var i = 0
      while (i < edges.size) {
        val predId = predecessor(edges(i))
        preds(i) = predId.raw
        val exitMap = spBlockExitRef.get(predId.raw)
        val v = exitMap.flatMap(_.get(r)).getOrElse {
          val c = copies.getOrNull(r)
          if (c != null) valueAs(c, gcPtrType)
          else {
            val known = localIds.get(r)
            if (known >= 0) ir.Value.local(ir.LocalId(known))
            else ir.Value.const(constants.nullOf(gcPtrType))
          }
        }
        vals(i) = if (functionBuilder.typeOf(v) != gcPtrType) {
          if (v.isConst || v.isGlobal) constAddrSpaceAs(v, gcPtrType).bits
          else functionBuilder.insertCastBeforeTerminator(predId, ir.CastOp.AddrSpaceCast, v, gcPtrType).bits
        } else v.bits
        i += 1
      }
      functionBuilder.patchPhi(phiLocal, new ir.Values(vals), new ir.BlockIds(preds))
    }
    spNirRefPhis.foreach { case (block, paramIdx, phiLocal, phiTy) =>
      val edges = block.inEdges
      val vals = new Array[Int](edges.size)
      val preds = new Array[Int](edges.size)
      var i = 0
      while (i < edges.size) {
        val predId = predecessor(edges(i))
        preds(i) = predId.raw
        val arg = CleanupLandingPads.labelArgs(edges(i).next)(paramIdx)
        val rv = arg match {
          case nir.Val.Local(id, ty) if isRefKindLocal(ty) =>
            val canon = canonicalRefId(id.id)
            val copied = copies.getOrNull(canon)
            if (copied != null) valueAs(copied, phiTy)
            else
              spBlockExitRef.get(predId.raw).flatMap(_.get(canon)).getOrElse {
                val known = localIds.get(canon)
                if (known >= 0) ir.Value.local(ir.LocalId(known))
                else ir.Value.const(constants.nullOf(phiTy))
              }
          case _ => valueAs(arg, phiTy)
        }
        vals(i) =
          if (functionBuilder.typeOf(rv) != phiTy) {
            if (rv.isConst || rv.isGlobal) constAddrSpaceAs(rv, phiTy).bits
            else functionBuilder.insertCastBeforeTerminator(predId, ir.CastOp.AddrSpaceCast, rv, phiTy).bits
          } else rv.bits
        i += 1
      }
      functionBuilder.patchPhi(phiLocal, new ir.Values(vals), new ir.BlockIds(preds))
    }
  }

  private def functionDeclaration(
      mn: String,
      attrs: nir.Attrs,
      sig: nir.Type.Function
  ): ir.Global.Function =
    ir.Global.Function(
      mn,
      functionType(sig),
      helix.callingConvForSymbol(mn),
      functionAttrs(mn, attrs, sig.ret, isDecl = true),
      ir.Value.None,
      ir.MetadataRef.None,
      ir.GlobalAttrs.default,
      null
    )

  private def functionAttrs(
      mn: String,
      attrs: nir.Attrs,
      retty: nir.Type,
      isDecl: Boolean
  ): ir.AttributeListId = {
    val fn = mutable.ArrayBuffer.empty[ir.Attribute]
    def add(kind: ir.AttributeKind): Unit = fn += ir.Attribute.Enum(kind)
    if (isDecl && helix.isColdSlowPathSymbol(mn)) {
      add(ir.AttributeKind.Cold)
      add(ir.AttributeKind.NoInline)
    }
    if (isDecl && helixDirectStatepointEnabled && helixGcLeafCallees.contains(mn)) {
      fn += ir.Attribute.Str("gc-leaf-function", "")
    }
    if (isDecl && helixDirectStatepointEnabled) {
      if (helixWillReturnNoFreeCallees.contains(mn)) {
        add(ir.AttributeKind.WillReturn)
        add(ir.AttributeKind.NoFree)
      }
      if (helixPureNoSyncLeafCallees.contains(mn)) {
        add(ir.AttributeKind.NoSync)
      }
    }
    attrs.opt match {
      case nir.Attr.NoOpt =>
        add(ir.AttributeKind.OptimizeNone)
        add(ir.AttributeKind.NoInline)
      case _ =>
        attrs.inlineHint match {
          case nir.Attr.InlineHint   => add(ir.AttributeKind.InlineHint)
          case nir.Attr.NoInline     => add(ir.AttributeKind.NoInline)
          case nir.Attr.AlwaysInline => add(ir.AttributeKind.AlwaysInline)
          case _                     => ()
        }
    }
    // See Metadata.keepFramePointers
    if (meta.keepFramePointers && !isDecl)
      fn += ir.Attribute.Str("frame-pointer", "non-leaf")
    moduleBuilder.attributes.list(
      fn = moduleBuilder.attributes.set(fn.toSeq: _*),
      ret = returnAttrs(retty)
    )
  }

  /** `nonnull` and `dereferenceable` of a reference result. */
  private def returnAttrs(retty: nir.Type): ir.AttributeSetId = retty match {
    case refty: nir.Type.RefKind if refty != nir.Type.Unit =>
      referenceAttrs(refty)
    case _ => ir.AttributeSetId.Empty
  }

  private val referenceAttrSets = new ir.LongIntMap()

  /** The set of `nonnull` and `dereferenceable` attributes of a reference. */
  private def referenceAttrs(refty: nir.Type.RefKind): ir.AttributeSetId = {
    val nonnull = !refty.isNullable
    val size = dereferenceableSize(refty)
    val key = if (nonnull) size else -size - 1
    val known = referenceAttrSets.get(key)
    if (known >= 0) ir.AttributeSetId(known)
    else {
      val set =
        if (nonnull)
          moduleBuilder.attributes.set(
            ir.Attribute.Enum(ir.AttributeKind.NonNull),
            ir.Attribute.IntAttr(ir.AttributeKind.Dereferenceable, size)
          )
        else
          moduleBuilder.attributes.set(
            ir.Attribute.IntAttr(ir.AttributeKind.DereferenceableOrNull, size)
          )
      referenceAttrSets(key) = set.raw
      set
    }
  }

  /** The size of the object a reference refers to. */
  private[codegen] def dereferenceableSize(refty: nir.Type.RefKind): Long = {
    val known = dereferenceableSizes.get(refty.className)
    if (known != null) known.longValue()
    else {
      val size = meta.analysis.infos(refty.className) match {
        case info: linker.Trait => meta.layout(meta.analysis.ObjectClass).size
        case info: linker.Class => meta.layout(info).size
        case _                  => unreachable
      }
      dereferenceableSizes.put(refty.className, size)
      size
    }
  }
  private val dereferenceableSizes =
    new java.util.HashMap[nir.Global, java.lang.Long]()

  // The metadata of loads of references: `!{}`, and `!{i64 <size>}` by size
  private var nonNullNode = ir.MetadataRef.None
  private val dereferenceableNodes = new ir.LongIntMap()

  private def loadedReferenceNodes(refty: nir.Type.RefKind): Unit = {
    val size = dereferenceableSize(refty)
    val nonnull = !refty.isNullable
    if (nonnull) {
      if (nonNullNode.isNone) nonNullNode = moduleBuilder.metadata.inlineTuple()
      functionBuilder.attach(ir.MetadataKind.NonNull, nonNullNode)
    }
    val known = dereferenceableNodes.get(size)
    val node =
      if (known != ir.LongIntMap.Absent) ir.MetadataRef(known)
      else {
        val node = moduleBuilder.metadata.inlineTuple(
          moduleBuilder.metadata.value(
            ir.Value.const(constants.int(types.i64, size))
          )
        )
        dereferenceableNodes(size) = node.raw
        node
      }
    functionBuilder.attach(
      if (nonnull) ir.MetadataKind.Dereferenceable
      else ir.MetadataKind.DereferenceableOrNull,
      node
    )
  }

  // Types

  private val typeCache = new java.util.HashMap[nir.Type, Integer]()

  protected[llvm] final def llvmType(ty: nir.Type): ir.TypeId = ty match {
    case nir.Type.Unit                                         => types.void
    case _: nir.Type.RefKind             => gcPtrType
    case nir.Type.Ptr | nir.Type.Nothing => types.ptr
    case nir.Type.Bool                                         => types.i1
    case i: nir.Type.FixedSizeI => types.int(i.width)
    case nir.Type.Size          => types.int(platform.sizeOfPtrBits)
    case nir.Type.Float         => types.float
    case nir.Type.Double        => types.double
    case _: nir.Type.ArrayValue | _: nir.Type.StructValue |
        _: nir.Type.Function =>
      val known = typeCache.get(ty)
      if (known != null) ir.TypeId(known.intValue())
      else {
        val t = ty match {
          case nir.Type.ArrayValue(elem, n) => types.array(n, llvmType(elem))
          case nir.Type.StructValue(tys)    =>
            types.struct(
              new ir.TypeIds(tys.map(llvmType(_).raw).toArray),
              false
            )
          case f: nir.Type.Function => functionType(f)
          case _                    => unreachable
        }
        typeCache.put(ty, t.raw)
        t
      }
    case nir.Type.Vararg | nir.Type.Virtual | nir.Type.Var(_) =>
      unsupported(ty)
  }

  protected[llvm] final def functionType(ty: nir.Type.Function): ir.TypeId = {
    val nir.Type.Function(args, ret) = ty
    val varargs = args.contains(nir.Type.Vararg)
    val params = args.iterator
      .filter(_ != nir.Type.Vararg)
      .map(llvmType(_).raw)
      .toArray
    types.function(llvmType(ret), new ir.TypeIds(params), varargs)
  }

  // Constants

  private val constMap = mutable.Map.empty[ConstantKey, ir.GlobalId]
  private val constTypes = mutable.Map.empty[nir.Global.Member, nir.Type]
  // The values of the constants, by global: globals they refer to are
  // dependencies once they are written
  private val constValues = mutable.Map.empty[ir.GlobalId, nir.Val]
  // Entries of the string literal list, see stringLiteral
  private val literalListEntries = mutable.UnrolledBuffer.empty[ir.GlobalId]

  private def constFor(
      value: nir.Val,
      constant: Option[GlobalSections.Constant]
  ): ir.GlobalId = {
    val section = constant.map(_.section)
    val key = ConstantKey(value, section)
    constMap.get(key) match {
      case Some(known) => known
      case None        =>
        val id = constant.flatMap(_.literalSymbol) match {
          case Some(symbol) => stringLiteral(symbol, value)
          case None         => privateConst(value, section)
        }
        constMap(key) = id
        constValues(id) = value
        id
    }
  }

  private def staticObjectAlign: Int =
    math.max(platform.sizeOfPtr.toInt, meta.compressedRefAlignBytes)

  private def privateConst(
      value: nir.Val,
      section: Option[GlobalSections.Section]
  ): ir.GlobalId = {
    val init = constValue(value)
    val idx = constMap.size
    val name = nir.Global
      .Member(nir.Global.Top("__const"), nir.Sig.Generated(idx.toString))
    constTypes(name) = value.ty
    val attrs = section match {
      // A literal's characters are immutable, but its object header
      // contains a mutable lock word. Do not allow LLVM to merge or
      // duplicate it.
      case Some(section) =>
        ir.GlobalAttrs(
          linkage = ir.Linkage.Private,
          section = section.llvmName(meta.buildConfig),
          align = ir.Alignment(
            if (section.holdsStaticObjects) staticObjectAlign
            else platform.sizeOfPtr
          )
        )
      case None =>
        ir.GlobalAttrs(
          linkage = ir.Linkage.Private,
          unnamedAddr = ir.UnnamedAddr.Global
        )
    }
    moduleBuilder.variable(mangled(name), section.isEmpty, init, attrs)
  }

  /** Every module defines the literals it uses, merged by the linker into one
   *  instance per content. The list entry shares the literal's comdat.
   */
  private def stringLiteral(symbol: String, value: nir.Val): ir.GlobalId = {
    val init = constValue(value)
    val comdat =
      if (meta.buildConfig.targetsApple) ir.ComdatId.None
      else {
        val comdat = moduleBuilder.comdat(symbol)
        moduleBuilder.placeComdat(comdat)
        comdat
      }
    val id = moduleBuilder.variable(
      symbol,
      isConstant = false,
      init,
      ir.GlobalAttrs(
        linkage = ir.Linkage.LinkOnceODR,
        visibility = ir.Visibility.Hidden,
        section = GlobalSections.Strings.llvmName(meta.buildConfig),
        align = ir.Alignment(staticObjectAlign),
        comdat = comdat
      )
    )
    if (meta.listsStringLiterals) {
      val list = GlobalSections.StringList
      val entry = moduleBuilder.variable(
        symbol + ".list",
        isConstant = false,
        ir.Value.global(id),
        ir.GlobalAttrs(
          linkage = ir.Linkage.Private,
          section = list.llvmName(meta.buildConfig),
          align = ir.Alignment(platform.sizeOfPtr),
          comdat = comdat
        )
      )
      literalListEntries += entry
    }
    id
  }

  /** A constant value: the constants it holds are globals of their own. */
  private def constValue(v: nir.Val): ir.Value = {
    val wasTouching = touching
    touching = false
    try value(v)
    finally touching = wasTouching
  }
  // Whether a reference to a global makes it a dependency: not in constants,
  // which do when they are written
  private var touching = true

  private def genConsts(): Unit = {
    constMap.toSeq
      .sortBy { case (_, id) => moduleBuilder.global(id).name }
      .foreach {
        case (_, id) =>
          touchGlobals(constValues(id))
          moduleBuilder.place(id)
      }
    literalListEntries.foreach(moduleBuilder.place)
  }

  private def touchGlobals(v: nir.Val): Unit = v match {
    case nir.Val.Global(n: nir.Global.Member, _) if !isConstName(n) =>
      touch(n)
    case nir.Val.StructValue(vs)   => touchAllGlobals(vs)
    case nir.Val.ArrayValue(_, vs) => touchAllGlobals(vs)
    case nir.Val.Const(_)          => ()
    case _                         => ()
  }

  private def touchAllGlobals(vs: Seq[nir.Val]): Unit = {
    val it = vs.iterator
    while (it.hasNext) touchGlobals(it.next())
  }

  // Values

  /** The values as operands, unboxed. */
  private def values(vs: Seq[nir.Val]): ir.Values = {
    val bits = new Array[Int](vs.size)
    val it = vs.iterator
    var i = 0
    while (it.hasNext) { bits(i) = value(it.next()).bits; i += 1 }
    new ir.Values(bits)
  }

  /** The value as an operand. */
  protected[llvm] final def value(v: nir.Val): ir.Value = v match {
    case nir.Val.Local(local, ty) =>
      val copied = copies.getOrNull(local.id)
      if (copied != null) value(copied)
      else {
        if (inDirectStatepointFn) {
          if (isRefKindLocal(ty)) {
            val cur = spCurrentRef.get(local.id)
            if (cur.isDefined) return cur.get
          } else if (ty == nir.Type.Ptr) {
            val cur = spLocalDerivedVal.get(local.id)
            if (cur.isDefined) return cur.get
          }
        }
        // The type only for a new local
        val known = localIds.get(local.id)
        ir.Value.local(
          if (known >= 0) ir.LocalId(known) else localOf(local, llvmType(ty))
        )
      }
    case nir.Val.True     => ir.Value.const(constants.bool(true))
    case nir.Val.False    => ir.Value.const(constants.bool(false))
    case nir.Val.Null     => ir.Value.const(constants.nullOf(gcPtrType))
    case nir.Val.Zero(ty) => ir.Value.const(constants.zero(llvmType(ty)))
    case nir.Val.Byte(v)  => ir.Value.const(constants.int(types.i8, v))
    case nir.Val.Size(v)  =>
      if (platform.is32Bit && v.toInt != v)
        unsupported("Emitting size values that exceed the platform bounds")
      ir.Value.const(constants.int(types.int(platform.sizeOfPtrBits), v))
    case nir.Val.Char(v)  => ir.Value.const(constants.int(types.i16, v.toShort))
    case nir.Val.Short(v) => ir.Value.const(constants.int(types.i16, v))
    case nir.Val.Int(v)   => ir.Value.const(constants.int(types.i32, v))
    case nir.Val.Long(v)  => ir.Value.const(constants.int(types.i64, v))
    case v: nir.Val.Int128 =>
      ir.Value.const(constants.wideInt(types.i128, Array(v.lo, v.hi)))
    case nir.Val.Float(v)        => ir.Value.const(constants.float(v))
    case nir.Val.Double(v)       => ir.Value.const(constants.double(v))
    case nir.Val.StructValue(vs) =>
      val vals = if (!llvmStatepointStackMapEnabled) values(vs) else {
        val tys = v.ty.asInstanceOf[nir.Type.StructValue].tys
        new ir.Values(vs.zip(tys).map { case (el, et) => constAddrSpaceAs(value(el), llvmType(et)).bits }.toArray)
      }
      ir.Value.const(moduleBuilder.aggregate(llvmType(v.ty), vals))
    case nir.Val.ArrayValue(elemTy, vs) =>
      val vals = if (!llvmStatepointStackMapEnabled) values(vs) else {
        val et = llvmType(elemTy)
        new ir.Values(vs.map(el => constAddrSpaceAs(value(el), et).bits).toArray)
      }
      ir.Value.const(moduleBuilder.aggregate(llvmType(v.ty), vals))
    case nir.Val.ByteString(bytes) =>
      val data = java.util.Arrays.copyOf(bytes, bytes.length + 1)
      ir.Value.const(constants.data(types.array(data.length, types.i8), data))
    case nir.Val.Const(value) =>
      ir.Value.global(constFor(value, meta.globalSections.forConstant(value)))
    case nir.Val.Global(n: nir.Global.Member, _) =>
      if (touching) lookup(n)
      ir.Value.global(
        if (isConstName(n)) moduleBuilder.find(mangled(n))
        else globalId(n, mangled(n))
      )
    case nir.Val.Unit | _: nir.Val.Global | _: nir.Val.String |
        _: nir.Val.Virtual | _: nir.Val.ClassOf =>
      unsupported(v)
  }

  /** The value as an operand of type `ty`. A constant takes the type: NIR may
   *  give a literal another type than the other operands, which text hid, as it
   *  writes some operands without their type.
   */
  private def castAddrSpaceIfNeeded(v: ir.Value, expected: ir.TypeId): ir.Value = {
    if (!llvmStatepointStackMapEnabled) v
    else {
      val actual = functionBuilder.typeOf(v)
      if (actual == expected) v
      else if (types.isPointer(actual) && types.isPointer(expected)) {
        if (v.isConst && constants(v.const).isInstanceOf[ir.Constant.Null])
          ir.Value.const(constants.nullOf(expected))
        else if (v.isConst || v.isGlobal)
          ir.Value.const(moduleBuilder.castExpr(ir.CastOp.AddrSpaceCast, v, expected))
        else {
          val dst = freshLocal(expected)
          functionBuilder.cast(ir.CastOp.AddrSpaceCast, v, expected, dst)
          ir.Value.local(dst)
        }
      } else v
    }
  }

  private def constAddrSpaceAs(v: ir.Value, expected: ir.TypeId): ir.Value = {
    if (!llvmStatepointStackMapEnabled || (!v.isConst && !v.isGlobal)) v
    else {
      val actual = moduleBuilder.typeOfConstant(v)
      if (actual == expected) v
      else if (types.isPointer(actual) && types.isPointer(expected)) {
        if (v.isConst && constants(v.const).isInstanceOf[ir.Constant.Null])
          ir.Value.const(constants.nullOf(expected))
        else if (v.isConst || v.isGlobal)
          ir.Value.const(moduleBuilder.castExpr(ir.CastOp.AddrSpaceCast, v, expected))
        else v
      } else if (v.isConst) {
        (constants(v.const), types(expected)) match {
          case (agg: ir.Constant.Aggregate, st: ir.Type.Struct) if agg.elems.length == st.fields.length =>
            val arr = new Array[Int](agg.elems.length)
            var i = 0
            while (i < arr.length) {
              arr(i) = constAddrSpaceAs(agg.elems(i), st.fields(i)).bits
              i += 1
            }
            ir.Value.const(moduleBuilder.aggregate(expected, new ir.Values(arr)))
          case (agg: ir.Constant.Aggregate, at: ir.Type.ArrayOf) =>
            val arr = new Array[Int](agg.elems.length)
            var i = 0
            while (i < arr.length) {
              arr(i) = constAddrSpaceAs(agg.elems(i), at.elem).bits
              i += 1
            }
            ir.Value.const(moduleBuilder.aggregate(expected, new ir.Values(arr)))
          case _ => v
        }
      } else v
    }
  }

  protected[llvm] final def valueAs(v: nir.Val, ty: ir.TypeId): ir.Value = {
    val r = value(v)
    if (!r.isConst || constants.typeOf(r.const) == ty) r
    else
      constants(r.const) match {
        case ir.Constant.Int(_, x) if types.isInteger(ty) =>
          // Sign-extended, as the text was read
          ir.Value.const(constants.wideInt(ty, Array(x)))
        case _: ir.Constant.ZeroInitializer =>
          ir.Value.const(constants.zero(ty))
        case _: ir.Constant.Null if llvmStatepointStackMapEnabled && types.isPointer(ty) =>
          ir.Value.const(constants.nullOf(ty))
        case ir.Constant.FloatingPoint(from, bits)
            if ty == types.double && from == types.float =>
          ir.Value.const(
            constants.double(
              java.lang.Float.intBitsToFloat(bits.toInt).toDouble
            )
          )
        case _ => r
      }
  }

  /** The local of the function being generated, `%_<id>`. */
  protected[llvm] final def localOf(
      local: nir.Local,
      ty: ir.TypeId
  ): ir.LocalId = {
    val known = localIds.get(local.id)
    if (known >= 0) ir.LocalId(known)
    else {
      val id = functionBuilder.newLocal(ty, nirName(local.id))
      localIds(local.id) = id.raw
      id
    }
  }

  /** A local of the function being generated named by the next fresh id. */
  protected[llvm] final def freshLocal(ty: ir.TypeId): ir.LocalId =
    localOf(fresh(), ty)

  private final val MaxSplitSuffixes = 256
  private val splitSuffixes = new ir.IntBuf(8)
  private def splitSuffix(split: Int): Int = {
    while (splitSuffixes.size <= split)
      splitSuffixes += moduleBuilder.names.intern("." + splitSuffixes.size)
    splitSuffixes(split)
  }

  /** Part `split` of a block, `%_<id>.<split>`: after an `invoke` a block goes
   *  on in the next.
   */
  private def blockOf(id: nir.Local, split: Int): ir.BlockId = {
    require(split < (1 << 20))
    val key = (id.id << 20) | split
    val known = blockIds.get(key)
    if (known >= 0) ir.BlockId(known)
    else {
      // The parts of a module are few: names of rare high splits are whole
      val name =
        if (split < MaxSplitSuffixes)
          ir.Name(nirNamePrefix, id.id, splitSuffix(split))
        else moduleBuilder.names.whole(s"_${id.id}.$split")
      val b = functionBuilder.newBlock(name)
      blockIds(key) = b.raw
      b
    }
  }

  private def block(
      map: ir.LongIntMap,
      id: nir.Local,
      suffix: String
  ): ir.BlockId = {
    val known = map.get(id.id)
    if (known >= 0) ir.BlockId(known)
    else {
      val b =
        functionBuilder.newBlock(nirName(id.id, suffix))
      map(id.id) = b.raw
      b
    }
  }

  /** The landing pad of the exception `exc`, `%_<exc>.landingpad`. */
  protected[llvm] final def landingPadOf(exc: nir.Local): ir.BlockId =
    block(landingPads, exc, ".landingpad")

  /** Where the landing pad of `exc` goes on, `%_<exc>.landingpad.succ`. */
  protected[llvm] final def landingPadSuccOf(exc: nir.Local): ir.BlockId =
    block(landingPadSuccs, exc, ".landingpad.succ")

  /** The unwind header carried with a value, see [[CleanupLandingPads]]. */
  protected[llvm] final def unwindHeaderOf(local: nir.Local): ir.LocalId = {
    val known = unwindHeaders.get(local.id)
    if (known >= 0) ir.LocalId(known)
    else {
      val id = functionBuilder.newLocal(
        types.ptr,
        nirName(local.id, ".ehobj")
      )
      unwindHeaders(local.id) = id.raw
      id
    }
  }

  private[codegen] def hasCleanupPads: Boolean = cleanupPads.nonEmpty

  /** Entry-block slot identifying the frame of the cleanup landing pads. */
  protected[llvm] final def cleanupFrameLocal: ir.LocalId = {
    if (cleanupFrame.isNone)
      cleanupFrame = functionBuilder.newLocal(
        types.ptr,
        moduleBuilder.names.name("_cleanup.frame")
      )
    cleanupFrame
  }

  private def unwindHeaderOfValue(v: nir.Val): Option[ir.LocalId] = v match {
    case nir.Val.Local(id, _) if copies.contains(id.id) =>
      unwindHeaderOfValue(copies(id.id))
    case nir.Val.Local(id, _) if cleanupPads.contains(id) =>
      Some(unwindHeaderOf(id))
    case _ => None
  }

  // Definitions

  private def genDefn(defn: nir.Defn): ir.GlobalId = defn match {
    case nir.Defn.Var(attrs, name, ty, rhs) =>
      genGlobalDefn(attrs, name, isConst = false, ty, rhs)
    case nir.Defn.Const(attrs, name, ty, rhs) =>
      genGlobalDefn(attrs, name, isConst = true, ty, rhs)
    case nir.Defn.Declare(attrs, name, sig) =>
      genFunctionDefn(defn, Seq.empty, nir.Fresh(), DebugInfo.empty)
    case nir.Defn.Define(attrs, name, sig, insts, debugInfo) =>
      genFunctionDefn(defn, insts, nir.Fresh(insts), debugInfo)
    case defn =>
      unsupported(defn)
  }

  private[codegen] def genGlobalDefn(
      attrs: nir.Attrs,
      name: nir.Global.Member,
      isConst: Boolean,
      ty: nir.Type,
      rhs: nir.Val
  ): ir.GlobalId = {
    val mn = mangled(name)
    val id = {
      val known = moduleBuilder.find(mn)
      if (!known.isNone) known
      else moduleBuilder.variable(mn, llvmType(ty), isConst)
    }
    if (attrs.isExtern)
      moduleBuilder.redeclare(id, variableDeclaration(name, mn, ty, isConst))
    else
      meta.classBase.offsetOf(name) match {
        case Some(classBaseOffset) =>
          // The RTTI is in the class base. The name is an alias of its position
          // there. The class base must be in this module.
          val offset = ir.Value.const(
            moduleBuilder.constants.int(types.i64, classBaseOffset)
          )
          val base = ir.Value.global(globalRef(ClassReference.BaseName))
          moduleBuilder.defineAlias(
            id,
            llvmType(ty),
            ir.Value.const(
              moduleBuilder.gepExpr(types.i8, base, ir.Values(offset))
            ),
            ir.GlobalAttrs(visibility = ir.Visibility.Hidden)
          )
        case None =>
          val section = meta.globalSections.forGlobal(name)
          // Of the type of the value, which may not be the declared one
          val init = value(rhs)
          val sectionAlign = ir.Alignment(
            if (section.exists(_.holdsStaticObjects)) staticObjectAlign
            else platform.sizeOfPtr
          )
          val globalAttrs = section match {
            case Some(section) if section.anonymous =>
              ir.GlobalAttrs(
                linkage = ir.Linkage.Private,
                section = section.llvmName(meta.buildConfig),
                align = sectionAlign
              )
            case Some(section) =>
              ir.GlobalAttrs(
                visibility = ir.Visibility.Hidden,
                section = section.llvmName(meta.buildConfig),
                align = sectionAlign
              )
            case None =>
              ir.GlobalAttrs(visibility = ir.Visibility.Hidden)
          }
          moduleBuilder.redeclare(
            id,
            ir.Global.Variable(
              mn,
              moduleBuilder.typeOfConstant(init),
              isConst,
              ir.Value.None,
              globalAttrs
            )
          )
          moduleBuilder.setInitializer(id, init)
          section.foreach { section =>
            if (section.used) usedGlobals += name
          }
      }
    id
  }

  private val usedGlobals = mutable.UnrolledBuffer.empty[nir.Global]

  private def genUsedGlobals(): Unit =
    if (usedGlobals.nonEmpty || literalListEntries.nonEmpty) {
      val elems = (usedGlobals.iterator.map {
        case name: nir.Global.Member =>
          value(nir.Val.Global(name, nir.Type.Ptr)).bits
        case other => unsupported(other)
      } ++ literalListEntries.iterator.map(ir.Value.global(_).bits)).toArray
      val ty = types.array(elems.length, types.ptr)
      val id = moduleBuilder.variable(
        "llvm.used",
        isConstant = false,
        ir.Value.const(moduleBuilder.aggregate(ty, new ir.Values(elems))),
        ir.GlobalAttrs(
          linkage = ir.Linkage.Appending,
          section = "llvm.metadata"
        )
      )
      moduleBuilder.place(id)
    }


  private def tryCseDominatedG4Load(cfg: CFG, insts: Seq[nir.Inst]): Option[Seq[nir.Inst]] = {
    if (!inDirectStatepointFn || inColdThrowStub) return None

    // Fast path: skip functions with fewer than 2 candidate G4load calls
    var g4Count = 0
    val it0 = insts.iterator
    while (it0.hasNext && g4Count < 2) it0.next() match {
      case nir.Inst.Let(_, nir.Op.Call(nir.Type.Function(Nil, retty), nir.Val.Global(m: nir.Global.Member, _), Nil), nir.Next.None)
          if isRefKindLocal(retty) && (m.sig == nir.Sig.Generated("load") || mangled(m).endsWith("G4load")) =>
        g4Count += 1
      case _ => ()
    }
    if (g4Count < 2) return None

    val blocks = cfg.all
    val nBlocks = blocks.size
    if (nBlocks == 0) return None

    val blockIdx = mutable.HashMap.empty[nir.Local, Int]
    var bi = 0
    while (bi < nBlocks) {
      blockIdx(blocks(bi).id) = bi
      bi += 1
    }

    // Build successor & predecessor index arrays
    val succs = Array.fill(nBlocks)(mutable.ArrayBuffer.empty[Int])
    val preds = Array.fill(nBlocks)(mutable.ArrayBuffer.empty[Int])
    bi = 0
    while (bi < nBlocks) {
      blocks(bi).outEdges.foreach { e =>
        blockIdx.get(e.to.id).foreach { si =>
          if (!succs(bi).contains(si)) {
            succs(bi) += si
            preds(si) += bi
          }
        }
      }
      bi += 1
    }

    // Compute RPO from cfg.entry (not assuming index 0)
    val entryIdx = blockIdx.getOrElse(cfg.entry.id, 0)
    val visited = new Array[Boolean](nBlocks)
    val postorder = mutable.ArrayBuffer.empty[Int]
    val stack = mutable.ArrayBuffer[(Int, Int)]((entryIdx, 0))
    visited(entryIdx) = true
    while (stack.nonEmpty) {
      val (u, si) = stack.last
      if (si < succs(u).size) {
        stack(stack.size - 1) = (u, si + 1)
        val v = succs(u)(si)
        if (!visited(v)) {
          visited(v) = true
          stack += ((v, 0))
        }
      } else {
        stack.remove(stack.size - 1)
        postorder += u
      }
    }
    val rpo = postorder.reverse.toArray
    val rpoNum = Array.fill(nBlocks)(-1)
    var ri = 0
    while (ri < rpo.length) {
      rpoNum(rpo(ri)) = ri
      ri += 1
    }

    // Cooper-Harvey-Kennedy immediate dominators on reachable blocks
    val idom = Array.fill(nBlocks)(-1)
    idom(entryIdx) = entryIdx

    def intersect(b1Init: Int, b2Init: Int): Int = {
      var f1 = b1Init
      var f2 = b2Init
      while (f1 != f2) {
        while (rpoNum(f1) > rpoNum(f2)) f1 = idom(f1)
        while (rpoNum(f2) > rpoNum(f1)) f2 = idom(f2)
      }
      f1
    }

    var changed = true
    while (changed) {
      changed = false
      var k = 1
      while (k < rpo.length) {
        val b = rpo(k)
        var newIdom = -1
        val ps = preds(b)
        var pi = 0
        while (pi < ps.size) {
          val p = ps(pi)
          if (idom(p) != -1) {
            newIdom = if (newIdom == -1) p else intersect(p, newIdom)
          }
          pi += 1
        }
        if (newIdom != -1 && idom(b) != newIdom) {
          idom(b) = newIdom
          changed = true
        }
        k += 1
      }
    }

    // Walk reachable blocks in RPO order and replace dominated G4load calls with Op.Copy
    val availOut = new Array[mutable.HashMap[String, nir.Val.Local]](nBlocks)
    val replaceInst = new mutable.LongMap[nir.Val.Local]()

    var k = 0
    while (k < rpo.length) {
      val b = rpo(k)
      val cur =
        if (b == entryIdx || idom(b) == -1) mutable.HashMap.empty[String, nir.Val.Local]
        else availOut(idom(b)).clone()

      blocks(b).insts.foreach {
        case nir.Inst.Let(id, nir.Op.Call(nir.Type.Function(Nil, retty), nir.Val.Global(m: nir.Global.Member, _), Nil), nir.Next.None)
            if isRefKindLocal(retty) =>
          val mn = mangled(m)
          if (m.sig == nir.Sig.Generated("load") || mn.endsWith("G4load")) {
            cur.get(mn) match {
              case Some(domVal) =>
                replaceInst(id.id) = domVal
              case None =>
                cur(mn) = nir.Val.Local(id, retty)
            }
          }
        case _ => ()
      }
      availOut(b) = cur
      k += 1
    }

    if (replaceInst.isEmpty) None
    else {
      replaceInst.foreach { case (k, v) => copies(k) = v }
      val out = insts.map {
        case let @ nir.Inst.Let(id, _, nir.Next.None) if replaceInst.contains(id.id) =>
          nir.Inst.Let(id, nir.Op.Copy(replaceInst(id.id)), nir.Next.None)(let.pos, let.scopeId)
        case other => other
      }
      Some(out)
    }
  }

  private[codegen] def genFunctionDefn(
      defn: nir.Defn,
      insts: Seq[nir.Inst],
      fresh: nir.Fresh,
      debugInfo: DebugInfo
  ): ir.GlobalId = {
    import defn.{name, attrs}

    val sig @ nir.Type.Function(argtys, retty) = defn match {
      case defn: nir.Defn.Declare => defn.ty
      case defn: nir.Defn.Define  => defn.ty
      case _                      => unreachable
    }

    val isDecl = insts.isEmpty
    val mn = mangled(name)
    val id = globalId(name.asInstanceOf[nir.Global.Member], mn)
    val dllStorage =
      // Generate export modifier only for extern (C-ABI compliant) signatures
      if (targetsWindows && !isDecl && attrs.isExtern) {
        val nir.Global.Member(_, sig) = name: @unchecked
        if (sig.isExtern) ir.DLLStorageClass.Export
        else ir.DLLStorageClass.Default
      } else ir.DLLStorageClass.Default
    moduleBuilder.redeclare(
      id,
      ir.Global.Function(
        mn,
        functionType(sig),
        helix.callingConvForSymbol(mn),
        functionAttrs(mn, attrs, retty, isDecl),
        // Only with landing pads, or the unwinder calls it in every frame
        defn match {
          case defn: nir.Defn.Define if defn.hasUnwind => os.personality
          case _                                       => ir.Value.None
        },
        ir.MetadataRef.None,
        ir.GlobalAttrs(
          visibility =
            if (!isDecl && isHidden(name)) ir.Visibility.Hidden
            else ir.Visibility.Default,
          dllStorage = dllStorage
        ),
        null,
        gcStrategy =
          defn match {
            case d: nir.Defn.Define
                if (helixDirectStatepointEnabled || llvmPostOptStatepointEnabled) && !isDecl && !attrs.isExtern =>
              "statepoint-example"
            case d: nir.Defn.Define
                if llvmStatepointStackMapEnabled && !isDecl && !attrs.isExtern && !d.hasUnwind =>
              "statepoint-example"
            case _ => ""
          }
      )
    )

    defn match {
      case _: nir.Defn.Declare   => ()
      case defn: nir.Defn.Define =>
        val nir.Inst.Label(_, params) = insts.head: @unchecked
        functionBuilder = moduleBuilder.define(
          id,
          paramNames(params)
        )
        this.fresh = fresh
        this.debugInfo = debugInfo
        defnScopes = new DefnScopes(defn)
        val it = insts.iterator
        while (it.hasNext) {
          val inst = it.next()
          inst match {
            case nir.Inst.Let(n, nir.Op.Copy(v), _) => copies(n.id) = v
            case _ if platform.useHelixGCBarriers   =>
              helix.recordFunctionInst(inst)
            case _ => ()
          }
        }
        collectLocalVariables(insts, debugInfo)
        usesGCYieldTrap = useGCYieldPointTraps && hasGCYieldPoint(insts)
        inDirectStatepointFn = helixDirectStatepointEnabled && !helixPostOptStatepointEnabled && !attrs.isExtern
        val rawCfg = CFG(insts)
        implicit val cfg: CFG =
          if (inDirectStatepointFn) {
            val insts1 = tryOutlineColdThrow(rawCfg, insts).getOrElse(insts)
            val cfg1 = if (insts1 eq insts) rawCfg else CFG(insts1)
            tryCseDominatedG4Load(cfg1, insts1) match {
              case Some(insts2) => CFG(insts2)
              case None         => cfg1
            }
          } else rawCfg
        if (os.supportsCleanupLandingPads && !helixDirectStatepointEnabled && !llvmPostOptStatepointEnabled) cleanupPads = CleanupLandingPads(cfg)
        val subprogram =
          if (generateLocalVariables && generateDebugMetadata)
            defnScopes.reserveSubprogram()
          else ir.MetadataRef.None
        if (inDirectStatepointFn) {
          ensureStatepointDecls()
          spComputeLiveness(cfg)
          spComputeElemNonMemOnly(cfg)
        }
        try {
          cfg.all.foreach(genBlock)
          cfg.all.foreach(genBlockLandingPads)
          if (inDirectStatepointFn) patchDirectStatepointPhis()
        } catch {
          case e: IllegalArgumentException =>
            throw new IllegalStateException(
              s"Invalid LLVM IR generated for ${name.show}" +
                Option(currentInst).fold("")(inst => s" at ${inst.show}"),
              e
            )
        }
        if (subprogram.isDefined) defnScopes.getDISubprogramScope
        defnScopes.retainLocalVariables()
        try functionBuilder.finish(subprogram)
        catch {
          case e: IllegalArgumentException =>
            throw new IllegalArgumentException(s"In ${name.show}: ${e.getMessage}", e)
        }

        functionBuilder = null
        defnScopes = null
        this.debugInfo = DebugInfo.empty
        copies.clear()
        helix.clearFunction()
        inDirectStatepointFn = false
        spLiveIn.clear()
        spCallLive.clear()
        spCallNormalLive.clear()
        spCallUnwindLive.clear()
        spDeadAfterThrow.clear()
        spRelocatedIds.clear()
        spRefTypes.clear()
        spCurrentRef.clear()
        spBlockExitRef.clear()
        spInvokeLive.clear()
        spInvokeLiveSlots.clear()
        spInvokeBaseSlots.clear()
        spInvokeEntryRefs.clear()
        spPhis.clear()
        spNirRefPhis.clear()
        spElemAs1.clear()
        spElemNonMemOnly.clear()
        spDeferredCastCandidates.clear()
        spDeferredCastAs1.clear()
        clearLocalVariables()
        cleanupPads = CleanupLandingPads.empty
        usesGCYieldTrap = false
        gcYieldTrap = ir.LocalId.None
        cleanupFrame = ir.LocalId.None
        localIds.clear()
        blockIds.clear()
        landingPads.clear()
        landingPadSuccs.clear()
        unwindHeaders.clear()
        os.clearFunction()
      case _ => unreachable
    }
    id
  }

  private def genBlock(block: Block)(implicit cfg: CFG): Unit = {
    val Block(name, params, insts, isEntry) = block
    currentBlockName = name
    currentBlockSplit = 0
    currentScopeId = nir.ScopeId.TopLevel

    functionBuilder.startBlock(blockOf(name, 0))
    os.genBlockAlloca(block)
    if (isEntry) {
      genSpillSlots()
      genGCYieldTrapLoad()
    }
    genBlockPrologue(block)
    var idx = 0
    val n = insts.size
    while (idx < n) {
      spNextInstIsUnreachable =
        (idx + 1 < n) && insts(idx + 1).isInstanceOf[nir.Inst.Unreachable]
      genInst(insts(idx))
      idx += 1
    }
    if (inDirectStatepointFn) {
      spBlockExitRef(blockOf(name, currentBlockSplit).raw) = spCurrentRef.clone()
    }
  }

  private def hasGCYieldPoint(insts: Seq[nir.Inst]): Boolean =
    insts.exists {
      case nir.Inst.Let(_, nir.Op.Call(_, Lower.GCYield, _), _) => true
      case _                                                    => false
    }

  /* The trap pointer never changes after GC init. LLVM would not hoist a load
   * of it across the polls (volatile or asm), so it is loaded once per function.
   */
  private def genGCYieldTrapLoad(): Unit =
    if (usesGCYieldTrap) {
      val trap = ir.Value.global(globalRef(Lower.GCYieldPointTrapName))
      gcYieldTrap = functionBuilder.newLocal(
        types.ptr,
        moduleBuilder.names.name("gc.yieldpoint.trap")
      )
      functionBuilder.load(types.ptr, trap, gcYieldTrap)
    }

  private def genBlockPrologue(block: Block): Unit = {
    if (inDirectStatepointFn) {
      spCurrentRef.clear()
      spLocalDerivedElem.clear()
      spLocalDerivedVal.clear()
      spElemAs1.clear()
      if (block.isEntry) {
        block.params.foreach {
          case nir.Val.Local(id, ty) if isRefKindLocal(ty) =>
            spCurrentRef(id.id) = ir.Value.local(localOf(id, llvmType(ty)))
          case _ => ()
        }
      }
    }
    val params = block.params
    if (!block.isEntry) {
      val pendingPhiCasts =
        if (llvmStatepointStackMapEnabled)
          scala.collection.mutable.ArrayBuffer.empty[(ir.LocalId, ir.LocalId, ir.TypeId)]
        else null
      var n = 0
      val it = params.iterator
      while (it.hasNext) {
        it.next() match {
          case nir.Val.Local(_, nir.Type.Unit) => () // skip
          case nir.Val.Local(id, ty)           =>
            val edges = block.inEdges
            val from = new Array[Int](edges.size)
            var i = 0
            while (i < edges.size) {
              from(i) = predecessor(edges(i)).raw
              i += 1
            }
            val t = llvmType(ty)
            val rawVals = new Array[ir.Value](edges.size)
            var needsCast = false
            i = 0
            while (i < edges.size) {
              val v = valueAs(CleanupLandingPads.labelArgs(edges(i).next)(n), t)
              rawVals(i) = v
              if (llvmStatepointStackMapEnabled && types.isPointer(t) && functionBuilder.typeOf(v) != t)
                needsCast = true
              i += 1
            }
            val phiTy = if (needsCast) gcPtrType else t
            val values = new Array[Int](edges.size)
            i = 0
            while (i < edges.size) {
              val rv = rawVals(i)
              val normalized =
                if (!needsCast) rv
                else if (rv.isConst || rv.isGlobal) constAddrSpaceAs(rv, phiTy)
                else if (functionBuilder.typeOf(rv) != phiTy)
                  functionBuilder.insertCastBeforeTerminator(
                    ir.BlockId(from(i)),
                    ir.CastOp.AddrSpaceCast,
                    rv,
                    phiTy
                  )
                else rv
              values(i) = normalized.bits
              i += 1
            }
            val dst = localOf(id, t)
            if (needsCast) {
              val tmp = freshLocal(phiTy)
              functionBuilder.phi(phiTy, new ir.Values(values), new ir.BlockIds(from), tmp)
              pendingPhiCasts += ((tmp, dst, t))
              if (inDirectStatepointFn && isRefKindLocal(ty)) {
                spNirRefPhis += ((block, n, tmp, phiTy))
                spCurrentRef(id.id) = ir.Value.local(dst)
              }
            } else {
              functionBuilder.phi(t, new ir.Values(values), new ir.BlockIds(from), dst)
              if (inDirectStatepointFn && isRefKindLocal(ty)) {
                spNirRefPhis += ((block, n, dst, t))
                spCurrentRef(id.id) = ir.Value.local(dst)
              }
            }
            if (cleanupPads.contains(id)) {
              val headers = new Array[Int](edges.size)
              i = 0
              while (i < edges.size) {
                headers(i) = unwindHeaderOfValue(
                  CleanupLandingPads.labelArgs(edges(i).next)(n)
                )
                  .fold(ir.Value.const(constants.nullOf(types.ptr)))(
                    ir.Value.local
                  )
                  .bits
                i += 1
              }
              functionBuilder.phi(
                types.ptr,
                new ir.Values(headers),
                new ir.BlockIds(from),
                unwindHeaderOf(id)
              )
            }
        }
        n += 1
      }
      if (inDirectStatepointFn) {
        val liveIn = spLiveIn.getOrElse(block.id, Nil)
        val sortedLiveIn = liveIn.filter(spRelocatedIds.contains).toArray.sorted
        val singlePredExitOpt =
          if (block.inEdges.size == 1)
            spBlockExitRef.get(predecessor(block.inEdges(0)).raw)
          else None
        var li = 0
        while (li < sortedLiveIn.length) {
          val r = sortedLiveIn(li)
          var reused = false
          if (singlePredExitOpt.isDefined) {
            singlePredExitOpt.get.get(r) match {
              case Some(predVal) if functionBuilder.typeOf(predVal) == gcPtrType =>
                spCurrentRef(r) = predVal
                reused = true
              case _ => ()
            }
          }
          if (!reused) {
            val phiLocal = freshLocal(gcPtrType)
            functionBuilder.phi(gcPtrType, ir.Values.empty, new ir.BlockIds(Array.emptyIntArray), phiLocal)
            spPhis += ((block, r, phiLocal))
            spCurrentRef(r) = ir.Value.local(phiLocal)
          }
          li += 1
        }
      }
      if (pendingPhiCasts != null && pendingPhiCasts.nonEmpty) {
        pendingPhiCasts.foreach { case (src, dst, dstTy) =>
          functionBuilder.cast(if (functionBuilder.localType(src) == dstTy) ir.CastOp.BitCast else ir.CastOp.AddrSpaceCast, ir.Value.local(src), dstTy, dst)
        }
      }
    }
    if (generateLocalVariables) {
      lazy val scopeId =
        if (block.isEntry) nir.ScopeId.TopLevel
        else
          block.insts
            .collectFirst { case let: nir.Inst.Let => let.scopeId }
            .getOrElse(nir.ScopeId.TopLevel)
      var idx = 0
      val it = params.iterator
      while (it.hasNext) {
        val nir.Val.Local(id, ty) = it.next(): @unchecked
        // arg should be non-zero value
        val argIdx = if (block.isEntry) Some(idx + 1) else None
        dbgLocalValue(id, ty, argIdx)(
          srcPosition = block.pos,
          scopeId = scopeId
        )
        idx += 1
      }
    }
  }

  /** The block an edge comes from, as named in phis. */
  private def predecessor(edge: nir.ControlFlow.Edge): ir.BlockId =
    edge.next match {
      case nir.Next.Unwind(nir.Val.Local(exc, _), _) =>
        landingPadSuccOf(exc)
      case _: nir.Next.Label | nir.Next.Case(_, _: nir.Next.Label) =>
        val extra = if (inDirectStatepointFn) spExtraSplits.getOrElse(edge.from.id.id, 0) else 0
        blockOf(edge.from.id, edge.from.splitCount + extra)
      case _ => unreachable
    }

  private def genBlockLandingPads(block: Block): Unit = {
    val it = block.insts.iterator
    while (it.hasNext) it.next() match {
      case inst @ nir.Inst.Let(_, _, unwind: nir.Next.Unwind) =>
        val nir.Next.Unwind(nir.Val.Local(exc, _), _) = unwind: @unchecked
        if (cleanupPads.contains(exc))
          os.genCleanupLandingPad(unwind, inst.pos, inst.scopeId)
        else os.genLandingPad(unwind, inst.pos, inst.scopeId)
      case _ => ()
    }
  }

  private[codegen] def mangled(g: nir.Global): String = g match {
    case nir.Global.None =>
      unsupported(g)
    case nir.Global.Member(_, sig) if hasCName(g) =>
      val nir.Sig.Extern(id) = sig.unmangled: @unchecked
      id
    case _ =>
      "_S" + g.mangle
  }

  /** Named by its C name instead of a mangled `_S` one */
  private[codegen] def hasCName(g: nir.Global): Boolean = g match {
    case nir.Global.Member(_, sig) => sig.isExtern && !isExternRedirect(g)
    case _                         => false
  }

  /** Defined with hidden visibility, see Config.hidesMangledSymbols */
  private[codegen] def isHidden(g: nir.Global): Boolean =
    meta.buildConfig.hidesMangledSymbols && !hasCName(g)

  private def isExternRedirect(g: nir.Global): Boolean =
    env.get(g).exists(_.isExternRedirect)

  // Lexical scope of the last instruction generated in the current block:
  // control-flow instructions do not carry one of their own.
  private var currentScopeId: nir.ScopeId = nir.ScopeId.TopLevel

  /** Source position of an instruction that is not a call. A call always has
   *  one, for stack traces; the others only serve a debugger, which can then
   *  stop at and step through every line, so they come with the metadata of
   *  local variables.
   */
  private def genDbgLine(pos: nir.SourcePosition, scopeId: nir.ScopeId): Unit =
    if (generateLocalVariables && pos.isDefined) dbgLocation(pos, scopeId)

  /** The block `next` branches to. */
  protected[llvm] final def target(next: nir.Next): ir.BlockId = next match {
    case nir.Next.Case(_, next)                    => blockOf(next.id, 0)
    case nir.Next.Unwind(nir.Val.Local(exc, _), _) =>
      landingPadOf(exc)
    case next => blockOf(next.id, 0)
  }

  // The instruction being generated, for messages
  private var currentInst: nir.Inst = _

  private def genInst(inst: nir.Inst): Unit = {
    currentInst = inst
    genInstruction(inst)
  }

  private def genInstruction(inst: nir.Inst): Unit = inst match {
    case inst: nir.Inst.Let =>
      currentScopeId = inst.scopeId
      genLet(inst)

    case nir.Inst.Unreachable(unwind) =>
      assert(unwind eq nir.Next.None)
      functionBuilder.unreachable()

    case nir.Inst.Ret(v) =>
      v match {
        case nir.Val.Unit => functionBuilder.retVoid()
        case _ =>
          val rv = value(v)
          functionBuilder.ret(
            if (llvmStatepointStackMapEnabled)
              castAddrSpaceIfNeeded(rv, types.functionType(moduleBuilder.global(functionBuilder.function).valueType).ret)
            else rv
          )
      }
      genDbgLine(inst.pos, currentScopeId)

    case nir.Inst.Jump(next) =>
      functionBuilder.br(target(next))
      genDbgLine(inst.pos, currentScopeId)

    // LLVM Phis can not express two different if branches pointing at the
    // same target basic block. In those cases we replace branching with
    // select instruction.
    case nir.Inst.If(
          cond,
          thenNext @ nir.Next.Label(thenId, thenArgs),
          elseNext @ nir.Next.Label(elseId, elseArgs)
        ) if thenId == elseId =>
      if (thenArgs == elseArgs) {
        genInst(nir.Inst.Jump(thenNext)(inst.pos))
      } else {
        val args = thenArgs.zip(elseArgs).map {
          case (thenV, elseV) =>
            val id = fresh()
            val t = llvmType(thenV.ty)
            val c = value(cond)
            val tv = value(thenV)
            val ev = value(elseV)
            functionBuilder.select(c, tv, ev, localOf(id, t))
            nir.Val.Local(id, thenV.ty)
        }
        genInst(nir.Inst.Jump(nir.Next.Label(thenId, args))(inst.pos))
      }

    case nir.Inst.If(cond, thenp, elsep) =>
      functionBuilder.condBr(value(cond), target(thenp), target(elsep))
      helix.attachBranchWeights(functionBuilder, cond)
      genDbgLine(inst.pos, currentScopeId)

    case nir.Inst.Switch(scrut, default, cases) =>
      val c = value(scrut)
      val d = target(default)
      val values = new Array[Int](cases.size)
      val targets = new Array[Int](cases.size)
      val it = cases.iterator
      var i = 0
      while (it.hasNext) {
        it.next() match {
          case nir.Next.Case(v, next) =>
            values(i) = value(v).bits
            targets(i) = target(next).raw
          case next => unsupported(next)
        }
        i += 1
      }
      functionBuilder.switch(
        c,
        d,
        new ir.Values(values),
        new ir.BlockIds(targets)
      )
      genDbgLine(inst.pos, currentScopeId)

    case cf =>
      unsupported(cf)
  }

  private def isVoid(ty: nir.Type): Boolean =
    ty == nir.Type.Unit || ty == nir.Type.Nothing

  private def genLet(inst: nir.Inst.Let): Unit = {
    val op = inst.op
    val id = inst.id
    val unwind = inst.unwind
    val ty = inst.op.resty

    def result(): ir.LocalId =
      if (isVoid(ty)) ir.LocalId.None else localOf(id, llvmType(ty))

    // A throw of an exception received by a cleanup landing pad
    val rethrowHeader =
      if (inDirectStatepointFn || cleanupPads.isEmpty || (unwind ne nir.Next.None)) None
      else
        op match {
          case call @ nir.Op.Call(_, _, Seq(exc))
              if CleanupLandingPads.isThrow(call) =>
            unwindHeaderOfValue(exc)
          case _ => None
        }

    op match {
      case _: nir.Op.Copy =>
        dbgLocalCopy(id, ty)(inst.pos, inst.scopeId)

      case nir.Op.Call(_, _, Seq(exc)) if rethrowHeader.isDefined =>
        functionBuilder.call(
          os.cleanupRethrow,
          ir.Values(
            if (llvmStatepointStackMapEnabled) castAddrSpaceIfNeeded(value(exc), types.ptr) else value(exc),
            ir.Value.local(rethrowHeader.get),
            ir.Value.local(cleanupFrameLocal)
          )
        )
        dbgLocation(inst.pos, inst.scopeId)

      case call: nir.Op.Call =>
        /* When a call points to an extern method with same mangled Sig as some already defined call
         * in another extern object we need to manually enforce getting into second case of `genCall`
         * (when lookup(pointee) != call.ty). By replacing `call.ptr` with the ptr of that already
         * defined call so we can enforce creating call bitcasts to the correct types.
         * Because of the deduplication in `genDeps` and since mangling Sig.Extern is not based
         * on function types, each extern method in deps is generated only once in IR file.
         * In this case LLVM linking would otherwise result in call arguments type mismatch.
         */
        val callDef = call.ptr match {
          case nir.Val.Global(m @ nir.Global.Member(_, sig), valty)
              if sig.isExtern && !isExternRedirect(m) =>
            val glob = externSigMembers.getOrElseUpdate(sig, m)
            if (glob == m) call
            else call.copy(ptr = nir.Val.Global(glob, valty))
          case _ => call
        }
        genCall(result, callDef, unwind, inst.pos, inst.scopeId, inst)
        dbgLocalValue(id, ty)(inst.pos, inst.scopeId)

      case nir.Op.Load(ty, ptr, memoryOrder) =>
        val atomicOrdering = this.atomicOrdering(memoryOrder)
        val isAtomic = atomicOrdering != ir.AtomicOrdering.NotAtomic
        val t = llvmType(ty)
        val p = spElemAs1OrValue(ptr)
        val align = ty match {
          case nir.Type.Long | nir.Type.Double =>
            ir.Alignment(MemoryLayout.accessAlignmentOf(ty).toInt)
          case _ if isAtomic =>
            ir.Alignment(MemoryLayout.accessAlignmentOf(ty).toInt)
          case _ => ir.Alignment.Unspecified
        }
        val loadRes = result()
        functionBuilder.load(
          t,
          p,
          loadRes,
          align = align,
          ordering = atomicOrdering
        )
        if (inDirectStatepointFn && isRefKindLocal(ty) && loadRes != ir.LocalId.None) {
          spCurrentRef(id.id) = ir.Value.local(loadRes)
        }
        if (!isAtomic) {
          ty match {
            case refty: nir.Type.RefKind => loadedReferenceNodes(refty)
            case _                       => ()
          }
          helix.attachInvariantLoad(functionBuilder, ptr)
        }
        genDbgLine(inst.pos, inst.scopeId)
        dbgLocalValue(id, ty)(inst.pos, inst.scopeId)

      case nir.Op.Store(ty, ptr, v, memoryOrder) =>
        val rawSv = value(v)
        val sv = if (llvmStatepointStackMapEnabled) castAddrSpaceIfNeeded(rawSv, llvmType(ty)) else rawSv
        val p = spElemAs1OrValue(ptr)
        functionBuilder.store(
          sv,
          p,
          align = ir.Alignment(MemoryLayout.accessAlignmentOf(ty).toInt),
          ordering = atomicOrdering(memoryOrder)
        )
        genDbgLine(inst.pos, inst.scopeId)

      case nir.Op.Elem(ty, ptr, indexes) =>
        val src = llvmType(ty)
        val base = spElemAs1OrValue(ptr)
        val baseTy = functionBuilder.typeOf(base)
        if (llvmStatepointStackMapEnabled && baseTy != types.ptr) {
          val tmp = freshLocal(baseTy)
          functionBuilder.gep(src, base, values(indexes), tmp)
          if (inDirectStatepointFn) {
            spElemAs1(id.id) = ir.Value.local(tmp)
          }
          if (inDirectStatepointFn && spDeferredCastCandidates.contains(id.id)) {
            spDeferredCastAs1(id.id) = ir.Value.local(tmp)
          } else if (!inDirectStatepointFn || spElemNonMemOnly.contains(id.id)) {
            functionBuilder.cast(ir.CastOp.AddrSpaceCast, ir.Value.local(tmp), types.ptr, result())
          }
          if (inDirectStatepointFn) {
            ptr match {
              case nir.Val.Local(ptrId, ptrTy)
                  if isRefKindLocal(ptrTy) &&
                    indexes.forall {
                      case nir.Val.Local(_, idxTy) => !isRefKindLocal(idxTy) && idxTy != nir.Type.Ptr
                      case _                       => true
                    } =>
                spLocalDerivedElem(id.id) = (canonicalRefId(ptrId.id), ty, indexes)
              case _ => ()
            }
          }
        } else {
          functionBuilder.gep(src, base, values(indexes), result())
        }
        dbgLocalValue(id, nir.Type.Ptr)(inst.pos, inst.scopeId)

      case nir.Op.Stackalloc(ty, n) =>
        val t = llvmType(ty)
        functionBuilder.alloca(
          t,
          result(),
          count = value(n),
          align = ir.Alignment(platform.sizeOfPtr)
        )
        dbgLocalVariable(inst.id, ty)(inst.pos, inst.scopeId)

      case nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, v)
          if inDirectStatepointFn && spDeferredCastCandidates.contains(id.id) =>
        val srcVal = value(v)
        val srcTy = functionBuilder.typeOf(srcVal)
        if (srcTy != types.ptr && types.isPointer(srcTy)) {
          spDeferredCastAs1(id.id) = srcVal
        } else {
          functionBuilder.cast(castOp(nir.Conv.Bitcast, v.ty, nir.Type.Ptr), srcVal, types.ptr, result())
        }
        genDbgLine(inst.pos, inst.scopeId)

      case _ =>
        val opRes = result()
        genOp(op, opRes)
        if (inDirectStatepointFn && isRefKindLocal(ty) && opRes != ir.LocalId.None) {
          spCurrentRef(id.id) = ir.Value.local(opRes)
        }
        genDbgLine(inst.pos, inst.scopeId)
        dbgLocalValue(id, ty)(inst.pos, inst.scopeId)
    }
  }

  // The attribute sets of the parameters of a call, reused
  private var paramAttrs = new Array[Int](16)

  private lazy val gcPollType =
    types.function(types.void, ir.TypeIds(types.ptr), varargs = false)
  private lazy val gcPollAsm: ir.Value =
    ir.Value.const(
      constants.inlineAsm(
        gcPollType,
        "ldr x16, [$0]",
        helix.gcPollAsmConstraints,
        sideEffect = true
      )
    )

  // Lets LLVM hoist loads past the poll, which reads only the trap page.
  // Safe only for non-moving collectors; Helix GC moves objects and modifies
  // barrier flags / double card table / TLAB pointers during STW, so keep
  // NoUnwind while omitting InaccessibleMemOnly (retaining `~{memory}`).
  private lazy val gcPollAttrs: ir.AttributeListId =
    if (meta.config.emitTextualIR) ir.AttributeListId.Empty
    else {
      val attrs = moduleBuilder.attributes
      if (meta.config.gc == scala.scalanative.build.GC.Helix)
        attrs.list(fn = attrs.set(ir.Attribute.Enum(ir.AttributeKind.NoUnwind)))
      else
        attrs.list(fn =
          attrs.set(
            ir.Attribute.Enum(ir.AttributeKind.InaccessibleMemOnly),
            ir.Attribute.Enum(ir.AttributeKind.NoUnwind)
          )
        )
    }

  private def genCall(
      result: () => ir.LocalId,
      call: nir.Op.Call,
      unwind: nir.Next,
      srcPos: nir.SourcePosition,
      scopeId: nir.ScopeId,
      letInst: nir.Inst.Let = null
  ): Unit = {

    /** There are situations where the position is empty, for example in
     *  situations where a null check is generated (and the function call is
     *  throwNullPointer) in this case we can only use NoPosition
     */
    def genDbgPosition() = dbgLocation(srcPos, scopeId)

    val nir.Op.Call(ty, pointee, args) = call
    val callConv = pointee match {
      case nir.Val.Global(m: nir.Global.Member, _) =>
        helix.callingConvForSymbol(mangled(m))
      case _ => ir.CallingConv.C
    }

    def genCallTo(callee: ir.Value): Unit = {
      val nir.Type.Function(argtys, retty) = ty
      val fnTy = llvmType(ty)
      val varargs = types.functionType(fnTy).varargs
      val argCount = args.size
      val values = new Array[Int](argCount)
      if (paramAttrs.length < argCount) paramAttrs = new Array[Int](argCount)
      var i = 0
      val it = args.iterator
      while (it.hasNext) {
        val arg = it.next()
        arg match {
          case nir.Val.Local(_, refty: nir.Type.RefKind) =>
            paramAttrs(i) = referenceAttrs(refty).raw
          case _ => paramAttrs(i) = ir.AttributeSetId.Empty.raw
        }
        val rawArg = arg match {
          case nir.Val.Local(aid, _) if inDirectStatepointFn =>
            spDeferredCastAs1.getOrElse(aid.id, value(arg))
          case _ => value(arg)
        }
        val paramTys = types.functionType(fnTy).params
        values(i) =
          (if (llvmStatepointStackMapEnabled && i < paramTys.length)
             castAddrSpaceIfNeeded(rawArg, paramTys(i))
           else rawArg).bits
        i += 1
      }
      val liveArr =
        if (inDirectStatepointFn && letInst != null) spCallLive.get(letInst)
        else null
      val isDeadThrow =
        inDirectStatepointFn && letInst != null && spDeadAfterThrow.containsKey(letInst)

      if (inDirectStatepointFn && liveArr != null) {
        val spId = gcNextStatepointId
        gcNextStatepointId += 1
        val spArgs = new Array[Int](5 + argCount + 2)
        spArgs(0) = ir.Value.const(constants.int(types.i64, spId)).bits
        spArgs(1) = ir.Value.const(constants.int(types.i32, 0)).bits
        val calleePtr = castAddrSpaceIfNeeded(callee, types.ptr)
        spArgs(2) = calleePtr.bits
        spArgs(3) = ir.Value.const(constants.int(types.i32, argCount)).bits
        spArgs(4) = ir.Value.const(constants.int(types.i32, 0)).bits
        System.arraycopy(values, 0, spArgs, 5, argCount)
        spArgs(5 + argCount) = ir.Value.const(constants.int(types.i32, 0)).bits
        spArgs(6 + argCount) = ir.Value.const(constants.int(types.i32, 0)).bits

        val spParamAttrs = new Array[Int](spArgs.length)
        spParamAttrs(2) = moduleBuilder.attributes.set(ir.Attribute.TypeAttr(ir.AttributeKind.ElementType, fnTy)).raw
        var pi = 0
        while (pi < argCount) {
          spParamAttrs(5 + pi) = paramAttrs(pi)
          pi += 1
        }
        val spAttrs = moduleBuilder.attributes.list(
          ir.AttributeSetId.Empty,
          ir.AttributeSetId.Empty,
          spParamAttrs,
          spArgs.length
        )

        val liveSlots = new Array[Int](liveArr.length)
        val uniqLiveBuf = new Array[Int](liveArr.length)
        val liveBaseSlot = new Array[Int](liveArr.length)
        java.util.Arrays.fill(liveBaseSlot, -1)
        var uniqCount = 0
        // Pass 1: register non-derived base references first so derived pairs
        // can reference their base slot index directly.
        var li = 0
        while (li < liveArr.length) {
          val r = liveArr(li)
          val derivedBaseOpt = spDerivedBase.get(r)
          if (derivedBaseOpt.isDefined) {
            liveSlots(li) = -1
          } else {
            val rv = spCurrentRef.getOrElse(r, {
              val known = localIds.get(r)
              if (known >= 0) ir.Value.local(ir.LocalId(known))
              else ir.Value.const(constants.nullOf(gcPtrType))
            })
            if (rv.isConst || rv.isGlobal || spNonHeapIds.contains(canonicalRefId(r))) {
              liveSlots(li) = -1
            } else {
              val bits = castAddrSpaceIfNeeded(rv, gcPtrType).bits
              var found = -1
              var ui = 0
              while (ui < uniqCount && found < 0) {
                if (uniqLiveBuf(ui) == bits) found = ui
                ui += 1
              }
              if (found >= 0) {
                liveSlots(li) = found
              } else {
                liveSlots(li) = uniqCount
                uniqLiveBuf(uniqCount) = bits
                uniqCount += 1
              }
            }
          }
          li += 1
        }
        // Pass 2: register cross-BB / non-recomputable derived pointers paired
        // with their base slot. Local recomputable GEPs (spLocalDerivedElem)
        // stay out of gc-live for zero bloat.
        li = 0
        while (li < liveArr.length) {
          val r = liveArr(li)
          val derivedBaseOpt = spDerivedBase.get(r)
          if (derivedBaseOpt.isDefined && !spLocalDerivedElem.contains(r)) {
            val baseId = derivedBaseOpt.get
            val basePos = liveArr.indexOf(baseId)
            val baseSlot = if (basePos >= 0) liveSlots(basePos) else -1
            if (baseSlot >= 0) {
              val dvOpt = spLocalDerivedVal.get(r).orElse {
                val known = localIds.get(r)
                if (known >= 0) Some(ir.Value.local(ir.LocalId(known)))
                else None
              }
              dvOpt.foreach { dv =>
                if (!dv.isConst && !dv.isGlobal) {
                  val bits = castAddrSpaceIfNeeded(dv, gcPtrType).bits
                  var found = -1
                  var ui = 0
                  while (ui < uniqCount && found < 0) {
                    if (uniqLiveBuf(ui) == bits) found = ui
                    ui += 1
                  }
                  val slotIdx =
                    if (found >= 0) found
                    else {
                      val idx = uniqCount
                      uniqLiveBuf(idx) = bits
                      uniqCount += 1
                      idx
                    }
                  liveSlots(li) = slotIdx
                  liveBaseSlot(li) = baseSlot
                }
              }
            }
          }
          li += 1
        }
        val liveVals =
          if (uniqCount == uniqLiveBuf.length) uniqLiveBuf
          else java.util.Arrays.copyOf(uniqLiveBuf, uniqCount)
        val bundles =
          if (liveVals.isEmpty) Nil
          else Seq(ir.Inst.OperandBundle("gc-live", new ir.Values(liveVals)))

        val spToken = freshLocal(types.token)
        val spFnTy = moduleBuilder.global(gcStatepointDecl).valueType
        val spCallee = ir.Value.global(gcStatepointDecl)

        def emitResultAndRelocates(
            outRelocs: Array[ir.LocalId] = null,
            emitResult: Boolean = true,
            updateMaps: Boolean = true
        ): Unit = {
          val resId = result()
          if (emitResult && !isVoid(retty) && resId != ir.LocalId.None) {
            val retTy = llvmType(retty)
            val resDecl = gcResultDecl(retTy)
            functionBuilder.call(resDecl, ir.Values(ir.Value.local(spToken)), resId)
            if (isRefKindLocal(retty)) {
              spCurrentRef(letInst.id.id) = ir.Value.local(resId)
            }
          }
          val slotRelocs = if (uniqCount > 0) new Array[ir.LocalId](uniqCount) else Array.empty[ir.LocalId]
          // Map each gc-live slot to its paired base slot (self for base slots).
          val slotBase = new Array[Int](uniqCount)
          var s = 0
          while (s < uniqCount) {
            slotBase(s) = s
            s += 1
          }
          var bi = 0
          while (bi < liveArr.length) {
            val sl = liveSlots(bi)
            val bsl = liveBaseSlot(bi)
            if (sl >= 0 && bsl >= 0) slotBase(sl) = bsl
            bi += 1
          }
          val normalLiveArr =
            if (unwind ne nir.Next.None) spCallNormalLive.get(letInst)
            else null
          val normalSlotNeeded =
            if (normalLiveArr != null && uniqCount > 0) {
              val needed = new Array[Boolean](uniqCount)
              var ni = 0
              while (ni < liveArr.length) {
                val sl = liveSlots(ni)
                if (sl >= 0 && java.util.Arrays.binarySearch(normalLiveArr, liveArr(ni)) >= 0) {
                  needed(sl) = true
                }
                ni += 1
              }
              needed
            } else null
          s = 0
          while (s < uniqCount) {
            if (normalSlotNeeded == null || normalSlotNeeded(s)) {
              val rel = freshLocal(gcPtrType)
              functionBuilder.call(
                gcRelocateP1Decl,
                ir.Values(
                  ir.Value.local(spToken),
                  ir.Value.const(constants.int(types.i32, slotBase(s))),
                  ir.Value.const(constants.int(types.i32, s))
                ),
                rel
              )
              slotRelocs(s) = rel
              if (outRelocs != null) outRelocs(s) = rel
            }
            s += 1
          }
          if (!updateMaps) return
          spElemAs1.clear()
          var ri = 0
          while (ri < liveArr.length) {
            val slot = liveSlots(ri)
            if (slot >= 0 && (normalSlotNeeded == null || normalSlotNeeded(slot))) {
              val r = liveArr(ri)
              if (liveBaseSlot(ri) >= 0) {
                val relPtr = freshLocal(types.ptr)
                functionBuilder.cast(
                  ir.CastOp.AddrSpaceCast,
                  ir.Value.local(slotRelocs(slot)),
                  types.ptr,
                  relPtr
                )
                spLocalDerivedVal(r) = ir.Value.local(relPtr)
              } else {
                spCurrentRef(r) = ir.Value.local(slotRelocs(slot))
              }
            }
            ri += 1
          }
          if (spLocalDerivedElem.nonEmpty && liveArr.length > 0) {
            val activeLive = if (normalLiveArr != null) normalLiveArr else liveArr
            spLocalDerivedElem.foreach {
              case (derivedId, (baseId, elemTy, elemIdxs)) =>
                val baseReloc = spCurrentRef.get(baseId)
                if (
                  baseReloc.isDefined &&
                  java.util.Arrays.binarySearch(activeLive, baseId) >= 0 &&
                  java.util.Arrays.binarySearch(activeLive, derivedId) >= 0
                ) {
                  val relVal = baseReloc.get
                  val relTy = functionBuilder.typeOf(relVal)
                  if (relTy != types.ptr) {
                    val tmpGep = freshLocal(relTy)
                    val newPtr = freshLocal(types.ptr)
                    functionBuilder.gep(llvmType(elemTy), relVal, this.values(elemIdxs), tmpGep)
                    functionBuilder.cast(ir.CastOp.AddrSpaceCast, ir.Value.local(tmpGep), types.ptr, newPtr)
                    spLocalDerivedVal(derivedId) = ir.Value.local(newPtr)
                  }
                }
            }
          }
        }

        val isColdGCYieldPoll =
          pointee == Lower.GCYield &&
            !useGCYieldPointTraps &&
            platform.isMultithreadingEnabled &&
            unwind == nir.Next.None
        unwind match {
          case nir.Next.None if isColdGCYieldPoll =>
            ensureHelixSafepointPollDecls()
            val preBlock = blockOf(currentBlockName, currentBlockSplit)
            val flagId = freshLocal(types.i8)
            functionBuilder.load(
              types.i8,
              ir.Value.global(helixStopThreadsDecl),
              flagId,
              align = ir.Alignment(1),
              ordering = ir.AtomicOrdering.Monotonic
            )
            val armedId = freshLocal(types.i1)
            functionBuilder.icmp(
              ir.IntPredicate.Ne,
              ir.Value.local(flagId),
              ir.Value.const(constants.int(types.i8, 0L)),
              armedId
            )
            val coldSlowBlock = functionBuilder.newBlock(
              moduleBuilder.names.whole(s"gcyield_slow.$spId")
            )
            currentBlockSplit += 1
            val mergeBlock = blockOf(currentBlockName, currentBlockSplit)
            functionBuilder.condBr(ir.Value.local(armedId), coldSlowBlock, mergeBlock)
            functionBuilder.attach(ir.MetadataKind.Prof, safepointColdBranchWeightsNode)
            genDbgPosition()

            functionBuilder.startBlock(coldSlowBlock)
            val slowFnTy = moduleBuilder.global(helixSafepointSlowDecl).valueType
            val slowCallee = castAddrSpaceIfNeeded(ir.Value.global(helixSafepointSlowDecl), types.ptr)
            val slowArgs = new Array[Int](7)
            slowArgs(0) = ir.Value.const(constants.int(types.i64, spId)).bits
            slowArgs(1) = ir.Value.const(constants.int(types.i32, 0)).bits
            slowArgs(2) = slowCallee.bits
            slowArgs(3) = ir.Value.const(constants.int(types.i32, 0)).bits
            slowArgs(4) = ir.Value.const(constants.int(types.i32, 0)).bits
            slowArgs(5) = ir.Value.const(constants.int(types.i32, 0)).bits
            slowArgs(6) = ir.Value.const(constants.int(types.i32, 0)).bits
            val slowParamAttrs = new Array[Int](7)
            slowParamAttrs(2) = moduleBuilder.attributes.set(ir.Attribute.TypeAttr(ir.AttributeKind.ElementType, slowFnTy)).raw
            val slowAttrs = moduleBuilder.attributes.list(
              ir.AttributeSetId.Empty,
              ir.AttributeSetId.Empty,
              slowParamAttrs,
              7
            )
            functionBuilder.call(
              spFnTy,
              spCallee,
              new ir.Values(slowArgs),
              spToken,
              slowAttrs,
              callingConv = ir.CallingConv.C,
              bundles = bundles
            )
            val slowRelocs = if (uniqCount > 0) new Array[ir.LocalId](uniqCount) else null
            emitResultAndRelocates(outRelocs = slowRelocs, emitResult = false, updateMaps = false)
            functionBuilder.br(mergeBlock)

            functionBuilder.startBlock(mergeBlock)
            if (uniqCount > 0) {
              val mergedRelocs = new Array[ir.LocalId](uniqCount)
              var ms = 0
              while (ms < uniqCount) {
                val phiId = freshLocal(gcPtrType)
                functionBuilder.phi(
                  gcPtrType,
                  new ir.Values(Array(uniqLiveBuf(ms), ir.Value.local(slowRelocs(ms)).bits)),
                  new ir.BlockIds(Array(preBlock.raw, coldSlowBlock.raw)),
                  phiId
                )
                mergedRelocs(ms) = phiId
                ms += 1
              }
              var ri = 0
              while (ri < liveArr.length) {
                val slot = liveSlots(ri)
                if (slot >= 0) {
                  val r = liveArr(ri)
                  if (liveBaseSlot(ri) >= 0) {
                    val relPtr = freshLocal(types.ptr)
                    functionBuilder.cast(
                      ir.CastOp.AddrSpaceCast,
                      ir.Value.local(mergedRelocs(slot)),
                      types.ptr,
                      relPtr
                    )
                    spLocalDerivedVal(r) = ir.Value.local(relPtr)
                  } else {
                    spCurrentRef(r) = ir.Value.local(mergedRelocs(slot))
                  }
                }
                ri += 1
              }
              if (spLocalDerivedElem.nonEmpty && liveArr.length > 0) {
                val activeUnwindLive = liveArr
                spLocalDerivedElem.foreach {
                  case (derivedId, (baseId, elemTy, elemIdxs)) =>
                    val baseReloc = spCurrentRef.get(baseId)
                    if (
                      baseReloc.isDefined &&
                      java.util.Arrays.binarySearch(activeUnwindLive, baseId) >= 0 &&
                      java.util.Arrays.binarySearch(activeUnwindLive, derivedId) >= 0
                    ) {
                      val relVal = baseReloc.get
                      val relTy = functionBuilder.typeOf(relVal)
                      if (relTy != types.ptr) {
                        val tmpGep = freshLocal(relTy)
                        val newPtr = freshLocal(types.ptr)
                        functionBuilder.gep(llvmType(elemTy), relVal, this.values(elemIdxs), tmpGep)
                        functionBuilder.cast(ir.CastOp.AddrSpaceCast, ir.Value.local(tmpGep), types.ptr, newPtr)
                        spLocalDerivedVal(derivedId) = ir.Value.local(newPtr)
                      }
                    }
                }
              }
            }
          case nir.Next.None =>
            functionBuilder.call(
              spFnTy,
              spCallee,
              new ir.Values(spArgs),
              spToken,
              spAttrs,
              callingConv = callConv,
              bundles = bundles
            )
            genDbgPosition()
            emitResultAndRelocates()
          case nir.Next.Unwind(nir.Val.Local(excname, _), _) =>
            val entryRefsCopy = spCurrentRef.clone()
            val unwindLiveArr = spCallUnwindLive.get(letInst)
            if (unwindLiveArr != null) {
              var cnt = 0
              var ui = 0
              while (ui < liveArr.length) {
                if (liveSlots(ui) >= 0 && java.util.Arrays.binarySearch(unwindLiveArr, liveArr(ui)) >= 0) {
                  cnt += 1
                }
                ui += 1
              }
              val uIds = new Array[Long](cnt)
              val uSlots = new Array[Int](cnt)
              val uBaseSlots = new Array[Int](cnt)
              var wi = 0
              ui = 0
              while (ui < liveArr.length) {
                if (liveSlots(ui) >= 0 && java.util.Arrays.binarySearch(unwindLiveArr, liveArr(ui)) >= 0) {
                  uIds(wi) = liveArr(ui)
                  uSlots(wi) = liveSlots(ui)
                  uBaseSlots(wi) = liveBaseSlot(ui)
                  wi += 1
                }
                ui += 1
              }
              spInvokeLive(excname.id) = uIds
              spInvokeLiveSlots(excname.id) = uSlots
              spInvokeBaseSlots(excname.id) = uBaseSlots
            } else {
              spInvokeLive(excname.id) = liveArr
              spInvokeLiveSlots(excname.id) = liveSlots
              spInvokeBaseSlots(excname.id) = liveBaseSlot
            }
            spInvokeEntryRefs(excname.id) = entryRefsCopy
            currentBlockSplit += 1
            val normal = blockOf(currentBlockName, currentBlockSplit)
            functionBuilder.invoke(
              spFnTy,
              spCallee,
              new ir.Values(spArgs),
              normal,
              target(unwind),
              spToken,
              spAttrs,
              callingConv = callConv,
              bundles = bundles
            )
            genDbgPosition()
            functionBuilder.startBlock(normal)
            emitResultAndRelocates()
          case _ =>
            unsupported(unwind)
        }
      } else {
        val isPromotedSafepointFree =
          inDirectStatepointFn && (resolveCalleePtr(pointee) match {
            case nir.Val.Global(m: nir.Global.Member, _) =>
              AbstractCodeGen.helixPureLeafCallees.contains(m) ||
                ((unwind eq nir.Next.None) && AbstractCodeGen.helixThrowOnlyLeafCallees.contains(m))
            case _ => false
          })
        if (isPromotedSafepointFree) {
          AbstractCodeGen.helixSafepointFreeCallSites.incrementAndGet()
        }
        val fnAttrSet =
          if (isDeadThrow || isPromotedSafepointFree)
            moduleBuilder.attributes.set(ir.Attribute.Str("gc-leaf-function", ""))
          else ir.AttributeSetId.Empty
        val attrs = moduleBuilder.attributes.list(
          fnAttrSet,
          if (varargs) ir.AttributeSetId.Empty else returnAttrs(retty),
          paramAttrs,
          argCount
        )
        unwind match {
          case nir.Next.None =>
            val resId = result()
            functionBuilder.call(
              fnTy,
              callee,
              new ir.Values(values),
              resId,
              attrs,
              callingConv = callConv
            )
            if (inDirectStatepointFn && letInst != null && isRefKindLocal(retty) && resId != ir.LocalId.None) {
              spCurrentRef(letInst.id.id) = ir.Value.local(resId)
            }
            genDbgPosition()
          case _ =>
            currentBlockSplit += 1
            val normal = blockOf(currentBlockName, currentBlockSplit)
            val resId = result()
            functionBuilder.invoke(
              fnTy,
              callee,
              new ir.Values(values),
              normal,
              target(unwind),
              resId,
              attrs,
              callingConv = callConv
            )
            genDbgPosition()
            functionBuilder.startBlock(normal)
            if (inDirectStatepointFn && letInst != null && isRefKindLocal(retty) && resId != ir.LocalId.None) {
              spCurrentRef(letInst.id.id) = ir.Value.local(resId)
            }
        }
      }
    }

    pointee match {
      case Lower.GCYield if useGCYieldPointTraps =>
        // NIR has no volatile load: poll through the pointer that
        // genGCYieldTrapLoad loaded in the entry block.
        //
        // The aarch64 safepoint trampoline resumes through x16, which the poll
        // also loads into: LLDB takes a load into xzr for one into sp, and
        // then unwinds the rest of the function from a wrong frame.
        val pollClobbersX16 = meta.buildConfig.targetsAarch64 &&
          (meta.buildConfig.targetsLinux || meta.buildConfig.targetsApple)
        if (pollClobbersX16)
          functionBuilder.call(
            gcPollType,
            gcPollAsm,
            ir.Values(ir.Value.local(gcYieldTrap)),
            attrs = gcPollAttrs
          )
        else {
          functionBuilder.load(
            types.ptr,
            ir.Value.local(gcYieldTrap),
            freshLocal(types.ptr),
            volatile = true
          )
          helix.emitYieldPointCompilerFence(functionBuilder, inDirectStatepointFn)
        }

      case HelixBarriers.GCHelixPinRefReg =>
        require(
          args.size == 1,
          s"scalanative_GC_helix_pin_ref_reg expects 1 argument, got ${args.size}"
        )
        helix.emitPinRefReg(functionBuilder, value(args.head), result())

      case nir.Val.Global(pointee: nir.Global.Member, _)
          if lookup(pointee) == ty =>
        touch(pointee)
        genCallTo(ir.Value.global(globalRef(pointee)))

      case ptr =>
        genCallTo(value(ptr))
    }

  }

  private def genOp(op: nir.Op, result: ir.LocalId): Unit = op match {
    case nir.Op.Extract(aggr, indexes) =>
      functionBuilder.extractValue(value(aggr), indexes.toArray, result)
    case nir.Op.Insert(aggr, v, indexes) =>
      val a = value(aggr)
      functionBuilder.insertValue(a, value(v), indexes.toArray, result)
    case nir.Op.Bin(opcode, ty, l, r) =>
      val bin = opcode match {
        case nir.Bin.Iadd => ir.BinaryOp.Add
        case nir.Bin.Isub => ir.BinaryOp.Sub
        case nir.Bin.Imul => ir.BinaryOp.Mul
        case nir.Bin.Fadd => ir.BinaryOp.FAdd
        case nir.Bin.Fsub => ir.BinaryOp.FSub
        case nir.Bin.Fmul => ir.BinaryOp.FMul
        case nir.Bin.Fdiv => ir.BinaryOp.FDiv
        case nir.Bin.Frem => ir.BinaryOp.FRem
        case nir.Bin.Sdiv => ir.BinaryOp.SDiv
        case nir.Bin.Udiv => ir.BinaryOp.UDiv
        case nir.Bin.Srem => ir.BinaryOp.SRem
        case nir.Bin.Urem => ir.BinaryOp.URem
        case nir.Bin.Shl  => ir.BinaryOp.Shl
        case nir.Bin.Lshr => ir.BinaryOp.LShr
        case nir.Bin.Ashr => ir.BinaryOp.AShr
        case nir.Bin.And  => ir.BinaryOp.And
        case nir.Bin.Or   => ir.BinaryOp.Or
        case nir.Bin.Xor  => ir.BinaryOp.Xor
      }
      val lv = value(l)
      functionBuilder.bin(
        bin,
        lv,
        valueAs(r, functionBuilder.typeOf(lv)),
        result
      )
    case nir.Op.Comp(opcode, ty, l, r) =>
      val isNullPtrCmp =
        inDirectStatepointFn &&
          (opcode == nir.Comp.Ieq || opcode == nir.Comp.Ine) &&
          ty == nir.Type.Ptr &&
          (l == nir.Val.Null || r == nir.Val.Null)
      def resolveCmpVal(v: nir.Val): ir.Value = v match {
        case nir.Val.Local(vid, _) if isNullPtrCmp =>
          spDeferredCastAs1.getOrElse(vid.id, value(v))
        case _ => value(v)
      }
      val lv: ir.Value =
        if (isNullPtrCmp && l == nir.Val.Null) {
          val rvTmp = resolveCmpVal(r)
          valueAs(l, functionBuilder.typeOf(rvTmp))
        } else if (isNullPtrCmp) {
          resolveCmpVal(l)
        } else {
          value(l)
        }
      val lvt = functionBuilder.typeOf(lv)
      val rvRaw =
        if (isNullPtrCmp && l == nir.Val.Null) resolveCmpVal(r)
        else valueAs(r, lvt)
      val rv = if (llvmStatepointStackMapEnabled) castAddrSpaceIfNeeded(rvRaw, lvt) else rvRaw
      def icmp(pred: ir.IntPredicate) =
        functionBuilder.icmp(pred, lv, rv, result)
      def fcmp(pred: ir.FloatPredicate) =
        functionBuilder.fcmp(pred, lv, rv, result)
      opcode match {
        case nir.Comp.Ieq => icmp(ir.IntPredicate.Eq)
        case nir.Comp.Ine => icmp(ir.IntPredicate.Ne)
        case nir.Comp.Ult => icmp(ir.IntPredicate.Ult)
        case nir.Comp.Ule => icmp(ir.IntPredicate.Ule)
        case nir.Comp.Ugt => icmp(ir.IntPredicate.Ugt)
        case nir.Comp.Uge => icmp(ir.IntPredicate.Uge)
        case nir.Comp.Slt => icmp(ir.IntPredicate.Slt)
        case nir.Comp.Sle => icmp(ir.IntPredicate.Sle)
        case nir.Comp.Sgt => icmp(ir.IntPredicate.Sgt)
        case nir.Comp.Sge => icmp(ir.IntPredicate.Sge)
        case nir.Comp.Feq => fcmp(ir.FloatPredicate.Oeq)
        case nir.Comp.Fne => fcmp(ir.FloatPredicate.Une)
        case nir.Comp.Flt => fcmp(ir.FloatPredicate.Olt)
        case nir.Comp.Fle => fcmp(ir.FloatPredicate.Ole)
        case nir.Comp.Fgt => fcmp(ir.FloatPredicate.Ogt)
        case nir.Comp.Fge => fcmp(ir.FloatPredicate.Oge)
      }
    case nir.Op.Conv(conv, ty, v) =>
      val srcVal =
        if (conv == nir.Conv.Ptrtoint && inDirectStatepointFn)
          spElemAs1OrValue(v)
        else
          value(v)
      val dstTy = llvmType(ty)
      val rawOp = castOp(conv, v.ty, ty)
      val op =
        if (llvmStatepointStackMapEnabled) {
          val srcTy = functionBuilder.typeOf(srcVal)
          if (rawOp == ir.CastOp.AddrSpaceCast && srcTy == dstTy)
            ir.CastOp.BitCast
          else if (rawOp == ir.CastOp.BitCast && types.isPointer(srcTy) && types.isPointer(dstTy) && srcTy != dstTy)
            ir.CastOp.AddrSpaceCast
          else if (rawOp == ir.CastOp.BitCast && types.isPointer(srcTy) && types.isInteger(dstTy))
            ir.CastOp.PtrToInt
          else if (rawOp == ir.CastOp.BitCast && types.isInteger(srcTy) && types.isPointer(dstTy))
            ir.CastOp.IntToPtr
          else rawOp
        } else rawOp
      functionBuilder.cast(op, srcVal, dstTy, result)
    case nir.Op.Fence(memoryOrder) =>
      functionBuilder.fence(ordering(memoryOrder))
    case op =>
      unsupported(op)
  }

  /** The ordering of an access, not atomic without multithreading. */
  private def atomicOrdering(
      order: Option[nir.MemoryOrder]
  ): ir.AtomicOrdering = order match {
    case Some(order) if isMultithreadingEnabled => ordering(order)
    case _                                      => ir.AtomicOrdering.NotAtomic
  }

  private def ordering(value: nir.MemoryOrder): ir.AtomicOrdering =
    value match {
      case nir.MemoryOrder.Unordered => ir.AtomicOrdering.Unordered
      case nir.MemoryOrder.Monotonic => ir.AtomicOrdering.Monotonic
      case nir.MemoryOrder.Acquire   => ir.AtomicOrdering.Acquire
      case nir.MemoryOrder.Release   => ir.AtomicOrdering.Release
      case nir.MemoryOrder.AcqRel    => ir.AtomicOrdering.AcqRel
      case nir.MemoryOrder.SeqCst    => ir.AtomicOrdering.SeqCst
    }

  private def castOp(
      conv: nir.Conv,
      fromType: nir.Type,
      toType: nir.Type
  ): ir.CastOp = conv match {
    case nir.Conv.ZSizeCast | nir.Conv.SSizeCast =>
      def size(ty: nir.Type) = ty match {
        case nir.Type.Size          => platform.sizeOfPtrBits
        case i: nir.Type.FixedSizeI => i.width
        case o                      => unsupported(o)
      }
      val fromSize = size(fromType)
      val toSize = size(toType)
      if (fromSize == toSize) ir.CastOp.BitCast
      else if (fromSize > toSize) ir.CastOp.Trunc
      else if (conv == nir.Conv.ZSizeCast) ir.CastOp.ZExt
      else ir.CastOp.SExt
    case nir.Conv.Trunc    => ir.CastOp.Trunc
    case nir.Conv.Zext     => ir.CastOp.ZExt
    case nir.Conv.Sext     => ir.CastOp.SExt
    case nir.Conv.Fptrunc  => ir.CastOp.FPTrunc
    case nir.Conv.Fpext    => ir.CastOp.FPExt
    case nir.Conv.Fptoui   => ir.CastOp.FPToUI
    case nir.Conv.Fptosi   => ir.CastOp.FPToSI
    case nir.Conv.Uitofp   => ir.CastOp.UIToFP
    case nir.Conv.Sitofp   => ir.CastOp.SIToFP
    case nir.Conv.Ptrtoint => ir.CastOp.PtrToInt
    case nir.Conv.Inttoptr => ir.CastOp.IntToPtr
    case nir.Conv.Bitcast =>
      if (llvmStatepointStackMapEnabled &&
          (fromType.isInstanceOf[nir.Type.RefKind] != toType.isInstanceOf[nir.Type.RefKind]) &&
          (fromType == nir.Type.Ptr || toType == nir.Type.Ptr ||
            fromType.isInstanceOf[nir.Type.RefKind] || toType.isInstanceOf[nir.Type.RefKind]))
        ir.CastOp.AddrSpaceCast
      else ir.CastOp.BitCast
  }
}
